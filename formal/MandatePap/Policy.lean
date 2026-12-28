-- SPDX-License-Identifier: Apache-2.0
import MandatePap.Expr

/-! Company policies. A policy is written for a single value, and may need the
values of other parameters of the same call as context. -/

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

def sortPolicies (ps : List Policy) : List Policy :=
  ps.mergeSort fun a b => !decide (b.id < a.id)

/-! ### Policies with context -/

/-- A policy that is activated by the label it applies to, and may need the
values of other parameters as context:

    applies_to: credit_amount
    var: a
    with: {k: complaint}
    require: a == crm.claimed_amount(k)
-/
structure RelationalPolicy extends Policy where
  /-- The other variables of `require`, each with the label it needs. -/
  context : List (String × String) := []
  deriving Repr, BEq

namespace RelationalPolicy

/-- Every variable of the policy with its label, the activating one first. -/
def slots (q : RelationalPolicy) : List (String × String) :=
  (q.var, q.appliesTo) :: q.context

/-- Without context, this is the JSON of the policy, so the hash of a set of
policies that do not use `with` is what it was. -/
def toJson (q : RelationalPolicy) : Json :=
  Json.mkObj <| [("id", Json.str q.id), ("applies_to", q.appliesTo), ("var", q.var),
    ("require", q.require.toJson)]
    ++ if q.context.isEmpty then [] else
      [("with", Json.mkObj (q.context.map fun (x, label) => (x, Json.str label)))]

/-- Decode a policy. The names of its variables must differ, and so must their
labels: a name with two labels fits no parameter, and two names with one label
could both stand for the same parameter. -/
def decode (path : String) (j : Json) : Result RelationalPolicy := do
  let fs ← Decode.fields path ["id", "applies_to", "var", "require", "scope", "with"] j
  let policy ← Policy.decode path (Json.mkObj (fs.filter (·.1 != "with")))
  let withPath := s!"{path}.with"
  let context ← match fs.lookup "with" with
    | none => pure []
    | some (.obj o) => o.toList.mapM fun (x, label) => do
        unless Decode.isIdentifier x do
          fail "invalid_name" s!"'{x}' is not a CEL identifier" withPath
        let label ← Decode.string s!"{withPath}.{x}" label
        if label.isEmpty || label == neutralLabel then
          fail "invalid_label" "a variable must have a label other than 'neutral'"
            s!"{withPath}.{x}"
        return (x, label)
    | some _ => Decode.malformed "expected an object of names and labels" withPath
  let q : RelationalPolicy := { policy with context }
  if let some x := Decode.firstDuplicate (q.slots.map (·.1)) then
    fail "duplicate_variable" s!"policy '{q.id}' uses the name '{x}' for two values" withPath
  if let some label := Decode.firstDuplicate (q.slots.map (·.2)) then
    fail "duplicate_label" s!"policy '{q.id}' has two variables with the label '{label}'" withPath
  if let some x := q.require.methodCall? (q.slots.map (·.1)) then
    fail "unknown_node" s!"'{x}' is a value, and calling a function on a value is not supported"
      s!"{path}.require"
  return q

def sort (qs : List RelationalPolicy) : List RelationalPolicy :=
  qs.mergeSort fun a b => !decide (b.id < a.id)

end RelationalPolicy

def decodePolicies (path : String) (j : Json) : Result (List RelationalPolicy) := do
  let policies ← Decode.list path RelationalPolicy.decode j
  if let some id := Decode.firstDuplicate (policies.map (·.id)) then
    fail "duplicate_policy_id" s!"policy id '{id}' occurs more than once" path
  return policies

end MandatePap
