-- SPDX-License-Identifier: Apache-2.0
import MandatePap.Template

/-! Mandates: a template with its values filled in, and possibly narrowed. -/

namespace MandatePap
open Lean (Json)

structure Mandate where
  tool : String
  templateHash : String
  /-- Copied from the template. -/
  conditions : List Condition
  /-- New names, each defined from the call and the names before it. -/
  extraBindings : List (String × Expr) := []
  extraConditions : List Expr := []
  maxUses : Int
  validitySeconds : Int
  maxItems : List (String × Int) := []
  /-- The highest value allowed for an integer argument. -/
  ceilings : List (String × Int) := []
  effects : List Effect := []
  deriving Repr

/-- One reason why a mandate does not conform to a template. -/
structure Violation where
  code : String
  message : String
  path : String
  deriving Repr, DecidableEq

def Violation.toJson (v : Violation) : Json :=
  Json.mkObj [("code", v.code), ("message", v.message), ("path", v.path)]

private def decodeInts (path : String) : Option Json → Result (List (String × Int))
  | none => pure []
  | some (.obj o) => o.toList.mapM fun (k, v) => do return (k, ← Decode.int64 s!"{path}.{k}" v)
  | some _ => Decode.malformed "expected an object" path

/-- Decode an expression that somebody added to a mandate. One outside the
fragment is a violation, not malformed input. -/
private def decodeExtra (path : String) (j : Json) : Except Violation Expr :=
  (Expr.decode path j).mapError fun e =>
    { code := "extra_expression_unsupported", message := s!"{e.message} ({e.code})", path := e.path }

private def partition (xs : List (Except Violation α)) : List Violation × List α :=
  (xs.filterMap fun | .error v => some v | .ok _ => none,
   xs.filterMap fun | .error _ => none | .ok a => some a)

/-- Decode a mandate. The violations are those that can only be seen in the
JSON; if there are any, the mandate is not the one that was sent. -/
def Mandate.decode (path : String) (j : Json) : Result (Mandate × List Violation) := do
  let fs ← Decode.fields path ["tool", "template_hash", "generated_conditions", "extra_bindings",
    "extra_conditions", "values", "ceilings", "effects"] j
  let field := fun key => Decode.required path key fs
  let optionalList := fun key => match fs.lookup key with
    | none => pure []
    | some l => Decode.array s!"{path}.{key}" l
  let conditionsPath := s!"{path}.generated_conditions"
  let conditionsJson ← field "generated_conditions"
  let conditions ← Decode.list conditionsPath Condition.decode conditionsJson
  let altered := ((← Decode.array conditionsPath conditionsJson).zip conditions).zipIdx.filterMap
    fun ((sent, c), i) =>
      if Canonical.render sent == Canonical.render c.toJson then none
      else some { code := "condition_changed", path := s!"{conditionsPath}[{i}]"
                  message := "the CEL text does not match the expression" }
  let bindings ← (← optionalList "extra_bindings").zipIdx.mapM fun (b, i) => do
    let path := s!"{path}.extra_bindings[{i}]"
    let fs ← Decode.fields path ["name", "expr"] b
    let name ← Decode.identifier s!"{path}.name" (← Decode.required path "name" fs)
    let expr := decodeExtra s!"{path}.expr" (← Decode.required path "expr" fs)
    return expr.map fun e => (name, e)
  let extra := (← optionalList "extra_conditions").zipIdx.map fun (e, i) =>
    decodeExtra s!"{path}.extra_conditions[{i}]" e
  let (badBindings, extraBindings) := partition bindings
  let (badConditions, extraConditions) := partition extra
  let valuesPath := s!"{path}.values"
  let values ← Decode.fields valuesPath ["max_uses", "validity_seconds", "max_items"]
    (← field "values")
  let value := fun key => do
    Decode.int64 s!"{valuesPath}.{key}" (← Decode.required valuesPath key values)
  let mandate : Mandate := {
    tool := ← Decode.string s!"{path}.tool" (← field "tool")
    templateHash := ← Decode.string s!"{path}.template_hash" (← field "template_hash")
    conditions, extraBindings, extraConditions
    maxUses := ← value "max_uses"
    validitySeconds := ← value "validity_seconds"
    maxItems := ← decodeInts s!"{valuesPath}.max_items" (values.lookup "max_items")
    ceilings := ← decodeInts s!"{path}.ceilings" (fs.lookup "ceilings")
    effects := ← Decode.list s!"{path}.effects" Effect.decode (← field "effects") }
  return (mandate, altered ++ badBindings ++ badConditions)

end MandatePap
