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

If no choice fits, the policy holds of every call. `covers` rules that out. -/
def holds (q : RelationalPolicy) (sig : Signature) (s : State) (c : Call) : Prop :=
  if q.context = [] then
    ∀ p ∈ sig.params, p.label = q.appliesTo → q.toPolicy.holds p s c
  else
    ∀ choice, q.fits sig choice →
      (∀ slot ∈ q.slots, (c (choice slot.1).name).isSome) ∧
      isTrue (eval s (q.env choice c) q.require)

/-- If the tool activates the policy, some choice of parameters fits, so
`holds` checks at least one. Generation must fail otherwise. The main theorem
is to conclude both `covers` and `holds`. -/
def covers (q : RelationalPolicy) (sig : Signature) : Prop :=
  (∃ p ∈ sig.params, p.label = q.appliesTo) → ∃ choice, q.fits sig choice

/-- The variables have different names, and different labels. A name with two
labels fits no parameter. Two names with one label could both stand for the
same parameter. The generator is to refuse a policy that is not well formed. -/
def wellFormed (q : RelationalPolicy) : Prop :=
  (q.slots.map (·.1)).Nodup ∧ (q.slots.map (·.2)).Nodup

private theorem slot_unique {l : List (String × String)} (h : (l.map (·.1)).Nodup) :
    ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1 → a = b := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    intro a ha b hb e
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd e.symm (h.1 b hb')
    · exact absurd e (h.1 a ha')
    · exact ih h.2 a ha' b hb' e

/-- For a well-formed policy, `covers` is what a generator can check: the tool
has a parameter for every label of the context. -/
theorem covers_iff {q : RelationalPolicy} (hq : q.wellFormed) (sig : Signature) :
    q.covers sig ↔ ((∃ p ∈ sig.params, p.label = q.appliesTo) →
      ∀ slot ∈ q.context, ∃ p ∈ sig.params, p.label = slot.2) := by
  constructor
  · intro h ha slot hs
    obtain ⟨choice, hc⟩ := h ha
    exact ⟨choice slot.1, hc slot (List.mem_cons_of_mem _ hs)⟩
  · intro h ha
    have all : ∀ slot ∈ q.slots, ∃ p ∈ sig.params, p.label = slot.2 := by
      intro slot hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact ha
      · exact h ha slot hs
    have pick : ∀ x, ∃ p : Param, ∀ slot ∈ q.slots, slot.1 = x →
        p ∈ sig.params ∧ p.label = slot.2 := by
      intro x
      by_cases hx : ∃ slot ∈ q.slots, slot.1 = x
      · obtain ⟨slot, hs, rfl⟩ := hx
        obtain ⟨p, hp⟩ := all slot hs
        exact ⟨p, fun other ho e => slot_unique hq.1 other ho slot hs e ▸ hp⟩
      · obtain ⟨p, _⟩ := ha
        exact ⟨p, fun slot hs e => absurd ⟨slot, hs, e⟩ hx⟩
    exact ⟨fun x => (pick x).choose, fun slot hs => (pick slot.1).choose_spec slot hs rfl⟩

/-- A policy without context means what it means today. -/
theorem holds_without_context {q : RelationalPolicy} (h : q.context = []) (sig : Signature)
    (s : State) (c : Call) :
    q.holds sig s c ↔ ∀ p ∈ sig.params, p.label = q.appliesTo → q.toPolicy.holds p s c := by
  simp [holds, h]

end RelationalPolicy

end MandatePap
