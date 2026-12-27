-- SPDX-License-Identifier: Apache-2.0
import MandatePap.Expr

/-! Company policies. A policy is always written for a single value. -/

namespace MandatePap
open Lean (Json)

/-- The label of a parameter that no policy applies to. -/
def neutralLabel : String := "neutral"

structure Policy where
  id : String
  appliesTo : String
  /-- The name of the value inside `require`. -/
  var : String
  require : Expr
  deriving Repr, BEq

def Policy.toJson (p : Policy) : Json :=
  Json.mkObj [("id", p.id), ("applies_to", p.appliesTo), ("var", p.var),
    ("require", p.require.toJson)]

def Policy.decode (path : String) (j : Json) : Result Policy := do
  let fs ← Decode.fields path ["id", "applies_to", "var", "require", "scope"] j
  match fs.lookup "scope" with
  | none | some (.str "element") => pure ()
  | some (.str "aggregate") =>
    fail "aggregate_policy" "policies over a whole list are not supported" s!"{path}.scope"
  | some _ => Decode.malformed "expected 'element' or 'aggregate'" s!"{path}.scope"
  let id ← Decode.string s!"{path}.id" (← Decode.required path "id" fs)
  if id.isEmpty then Decode.malformed "empty policy id" s!"{path}.id"
  let appliesTo ← Decode.string s!"{path}.applies_to" (← Decode.required path "applies_to" fs)
  if appliesTo.isEmpty || appliesTo == neutralLabel then
    fail "invalid_label" "a policy must apply to a label other than 'neutral'" s!"{path}.applies_to"
  let var ← Decode.identifier s!"{path}.var" (← Decode.required path "var" fs)
  let require ← Expr.decode s!"{path}.require" (← Decode.required path "require" fs)
  if let some x := require.methodCall? [var] then
    fail "unknown_node" s!"'{x}' is a value, and calling a function on a value is not supported"
      s!"{path}.require"
  return { id, appliesTo, var, require }

def decodePolicies (path : String) (j : Json) : Result (List Policy) := do
  let policies ← Decode.list path Policy.decode j
  if let some id := Decode.firstDuplicate (policies.map (·.id)) then
    fail "duplicate_policy_id" s!"policy id '{id}' occurs more than once" path
  return policies

def sortPolicies (ps : List Policy) : List Policy :=
  ps.mergeSort fun a b => !decide (b.id < a.id)

end MandatePap
