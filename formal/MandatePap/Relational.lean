-- SPDX-License-Identifier: Apache-2.0
import MandatePap.Theorems

/-!
What it means for a policy over several arguments to hold. This is a
specification for review: the generator does not accept these policies yet,
and no theorem about them is claimed here.

A policy is activated by the label it applies to, and may need the values of
other parameters as context:

    applies_to: credit_amount
    var: a
    with: {k: complaint}
    require: a == crm.claimed_amount(k)

The definition must not mention how a generator finds the parameters. It
speaks of every choice of parameters with the right labels, so a generator
that forgets one cannot satisfy it.
-/

namespace MandatePap

structure RelationalPolicy extends Policy where
  /-- The other variables of `require`, each with the label it needs. -/
  context : List (String × String) := []
  deriving Repr, BEq

namespace RelationalPolicy

/-- Every variable of the policy with its label, the activating one first. -/
def slots (q : RelationalPolicy) : List (String × String) :=
  (q.var, q.appliesTo) :: q.context

/-- The choice gives each variable a parameter of the tool with its label. -/
def fits (q : RelationalPolicy) (sig : Signature) (choice : String → Param) : Prop :=
  ∀ slot ∈ q.slots, choice slot.1 ∈ sig.params ∧ (choice slot.1).label = slot.2

/-- The values the policy sees: for each of its variables, the argument of the
chosen parameter. Any other name has no value. -/
def env (q : RelationalPolicy) (choice : String → Param) (c : Call) : Env := fun x =>
  if x ∈ q.slots.map (·.1) then c (choice x).name else none

/-- The policy holds for a call of the tool.

Without context, it is `Policy.holds` for every parameter with the label.

With context, for every fitting choice of parameters, all the chosen arguments
are supplied and `require` is true of them. A missing argument is stated apart
because evaluation does not catch it: `a <= 10 || k == 1` is true for a small
`a` when `k` is missing. An error is not true.

If no parameter has a label that the context needs, no choice fits and the
policy holds of every call. `covers` rules that out. -/
def holds (q : RelationalPolicy) (sig : Signature) (s : State) (c : Call) : Prop :=
  if q.context = [] then
    ∀ p ∈ sig.params, p.label = q.appliesTo → q.toPolicy.holds p s c
  else
    ∀ choice, q.fits sig choice →
      (∀ slot ∈ q.slots, (c (choice slot.1).name).isSome) ∧
      isTrue (eval s (q.env choice c) q.require)

/-- If the tool activates the policy, it has a parameter for every label of the
context. Generation must fail otherwise, with `incomplete_policy`. The main
theorem is to conclude both `covers` and `holds`. -/
def covers (q : RelationalPolicy) (sig : Signature) : Prop :=
  (∃ p ∈ sig.params, p.label = q.appliesTo) →
    ∀ slot ∈ q.context, ∃ p ∈ sig.params, p.label = slot.2

/-- A policy without context means what it means today. -/
theorem holds_without_context {q : RelationalPolicy} (h : q.context = []) (sig : Signature)
    (s : State) (c : Call) :
    q.holds sig s c ↔ ∀ p ∈ sig.params, p.label = q.appliesTo → q.toPolicy.holds p s c := by
  simp [holds, h]

end RelationalPolicy

end MandatePap
