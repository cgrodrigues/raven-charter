-- SPDX-License-Identifier: Apache-2.0
import MandatePap.Canonical
import MandatePap.Expr
import MandatePap.Signature
import MandatePap.Version

/-! Mandate templates and their canonical JSON form. -/

namespace MandatePap
open Lean (Json)

/-- The tenant's upper limits. -/
structure Maximums where
  maxUses : Int
  maxValiditySeconds : Int
  maxItems : Int
  deriving Repr, BEq

def Maximums.decode (path : String) (j : Json) : Result Maximums := do
  let fs ← Decode.fields path ["max_uses", "max_validity_seconds", "max_items"] j
  let positive := fun key => do
    let n ← Decode.int64 s!"{path}.{key}" (← Decode.required path key fs)
    if n < 1 then Decode.malformed "expected at least 1" s!"{path}.{key}"
    return n
  return { maxUses := ← positive "max_uses"
           maxValiditySeconds := ← positive "max_validity_seconds"
           maxItems := ← positive "max_items" }

structure Condition where
  policy : String
  param : String
  /-- The condition applies only when the call supplies the parameter. -/
  optional : Bool
  expr : Expr
  /-- The other parameters that `expr` reads, for a policy with context. The
  call must supply `param` and each of them, and none may be an empty list. -/
  context : List String := []
  deriving Repr, DecidableEq

structure Template where
  tool : String
  reservedNames : List String
  conditions : List Condition
  maximums : Maximums
  /-- List parameters with at least one condition, whose length is bounded. -/
  boundedLists : List String
  effects : List Effect
  policySetHash : String
  signatureHash : String
  generatorVersion : String := MandatePap.generatorVersion
  fragmentVersion : String := MandatePap.fragmentVersion
  deriving Repr

def Condition.toJson (c : Condition) : Json :=
  Json.mkObj <| [("policy", Json.str c.policy), ("param", c.param), ("cel", c.expr.toCel),
    ("expr", c.expr.toJson)]
    ++ (if c.optional then [("optional", Json.bool true)] else [])
    ++ if c.context.isEmpty then [] else
      [("context", Json.arr (c.context.map Json.str).toArray)]

private def range (max : Int) : Json := Json.arr #[(1 : Int), max]

/-- Every field that `template_hash` covers. -/
def Template.hashedFields (t : Template) : List (String × Json) :=
  let ranges :=
    [("max_uses", range t.maximums.maxUses),
     ("validity_seconds", range t.maximums.maxValiditySeconds)]
    ++ if t.boundedLists.isEmpty then [] else
      [("max_items", Json.mkObj (t.boundedLists.map fun p => (p, range t.maximums.maxItems)))]
  [("tool", Json.str t.tool),
   ("reserved_names", Json.arr (t.reservedNames.map Json.str).toArray),
   ("generated_conditions", Json.arr (t.conditions.map Condition.toJson).toArray),
   ("ranges", Json.mkObj ranges),
   ("effects", Json.arr (t.effects.map Effect.toJson).toArray),
   ("provenance", Json.mkObj [
     ("policy_set_hash", t.policySetHash),
     ("signature_hash", t.signatureHash),
     ("generator_version", t.generatorVersion),
     ("fragment_version", t.fragmentVersion)])]
  ++ if t.conditions.isEmpty then [("unconstrained", Json.bool true)] else []

def Template.hash (t : Template) : String := Canonical.digest (Json.mkObj t.hashedFields)

def Template.toJson (t : Template) : Json :=
  Json.mkObj (("template_hash", Json.str t.hash) :: t.hashedFields)

/-! ### Decoding -/

def Condition.decode (path : String) (j : Json) : Result Condition := do
  let fs ← Decode.fields path ["policy", "param", "cel", "expr", "optional", "context"] j
  let _ ← Decode.string s!"{path}.cel" (← Decode.required path "cel" fs)
  return {
    policy := ← Decode.string s!"{path}.policy" (← Decode.required path "policy" fs)
    param := ← Decode.string s!"{path}.param" (← Decode.required path "param" fs)
    optional := ← match fs.lookup "optional" with
      | none => pure false
      | some b => Decode.bool s!"{path}.optional" b
    expr := ← Expr.decode s!"{path}.expr" (← Decode.required path "expr" fs)
    context := ← match fs.lookup "context" with
      | none => pure []
      | some l => Decode.list s!"{path}.context" Decode.string l }

private def decodeMax (path : String) (j : Json) : Result Int := do
  match ← Decode.list path Decode.int64 j with
  | [_, max] => pure max
  | _ => Decode.malformed "expected a range [min, max]" path

/-- Decode a template that `generate` produced. The result must be compared
with the input through `toJson`: that check, not this function, is what finds
fields that contradict each other. -/
def Template.decode (path : String) (j : Json) : Result Template := do
  let fs ← Decode.fields path ["tool", "reserved_names", "generated_conditions", "ranges",
    "effects", "provenance", "unconstrained", "template_hash"] j
  let field := fun key => Decode.required path key fs
  let provenancePath := s!"{path}.provenance"
  let provenance ← Decode.fields provenancePath
    ["policy_set_hash", "signature_hash", "generator_version", "fragment_version"]
    (← field "provenance")
  let origin := fun key => do
    Decode.string s!"{provenancePath}.{key}" (← Decode.required provenancePath key provenance)
  let version ← origin "fragment_version"
  if version != MandatePap.fragmentVersion then
    fail "unsupported_fragment" s!"fragment version '{version}' is not supported"
      s!"{provenancePath}.fragment_version"
  let rangesPath := s!"{path}.ranges"
  let ranges ← Decode.fields rangesPath ["max_uses", "validity_seconds", "max_items"]
    (← field "ranges")
  let maximum := fun key => do
    decodeMax s!"{rangesPath}.{key}" (← Decode.required rangesPath key ranges)
  let items ← match ranges.lookup "max_items" with
    | none => pure []
    | some (.obj o) => o.toList.mapM fun (k, v) => do
        return (k, ← decodeMax s!"{rangesPath}.max_items.{k}" v)
    | some _ => Decode.malformed "expected an object" s!"{rangesPath}.max_items"
  return {
    tool := ← Decode.string s!"{path}.tool" (← field "tool")
    reservedNames := ← Decode.list s!"{path}.reserved_names" Decode.string (← field "reserved_names")
    conditions := ← Decode.list s!"{path}.generated_conditions" Condition.decode
      (← field "generated_conditions")
    maximums := {
      maxUses := ← maximum "max_uses"
      maxValiditySeconds := ← maximum "validity_seconds"
      maxItems := ((items.head?).map (·.2)).getD 1 }
    boundedLists := items.map (·.1)
    effects := ← Decode.list s!"{path}.effects" Effect.decode (← field "effects")
    policySetHash := ← origin "policy_set_hash"
    signatureHash := ← origin "signature_hash"
    generatorVersion := ← origin "generator_version"
    fragmentVersion := version }

end MandatePap
