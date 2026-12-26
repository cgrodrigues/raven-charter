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
  deriving Repr, BEq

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
  deriving Repr, BEq

def Condition.toJson (c : Condition) : Json :=
  Json.mkObj <| [("policy", Json.str c.policy), ("param", c.param), ("cel", c.expr.toCel)]
    ++ if c.optional then [("optional", Json.bool true)] else []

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
     ("generator_version", generatorVersion),
     ("fragment_version", fragmentVersion)])]
  ++ if t.conditions.isEmpty then [("unconstrained", Json.bool true)] else []

def Template.toJson (t : Template) : Json :=
  let hash := Canonical.digest (Json.mkObj t.hashedFields)
  Json.mkObj (("template_hash", Json.str hash) :: t.hashedFields)

end MandatePap
