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

/-- The values an argument stands for: itself, or each element of a list. A
list parameter with an argument that is not a list has none. -/
def Param.elements (p : Param) : Value → Option (List Value)
  | .list vs => if p.type.isList then some (vs.map .scalar) else some [.list vs]
  | .scalar v => if p.type.isList then none else some [.scalar v]

/-- No parameter is optional or a list. -/
def Signature.plain (sig : Signature) : Prop :=
  ∀ p ∈ sig.params, p.optional = false ∧ p.type.isList = false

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

/-- The values the policy sees when each argument is taken whole: for each of
its variables, the argument of the chosen parameter. Any other name has no
value. This is enough when no chosen parameter is a list. -/
def env (q : RelationalPolicy) (choice : String → Param) (c : Call) : Env := fun x =>
  if x ∈ q.slots.map (·.1) then c (choice x).name else none

/-- The values that a variable ranges over in a call: the argument of its
parameter, or each element if the parameter is a list. There are none if the
argument is missing or is not a list when it should be. -/
def values (choice : String → Param) (c : Call) (x : String) : Option (List Value) :=
  (c (choice x).name).bind (choice x).elements

/-- The values the policy sees when one value is picked for each variable. -/
def pickEnv (q : RelationalPolicy) (pick : String → Value) : Env := fun x =>
  if x ∈ q.slots.map (·.1) then some (pick x) else none

/-- The policy holds for one choice of parameters.

If the activating argument is missing, its parameter must be optional, and
nothing else is asked: there is nothing to constrain.

If it is supplied, every argument of the context must be supplied too, even
one that is optional, and a list in the context must not be empty. Then
`require` must be true however one value is picked for each variable: the
argument itself, or any element of a list.

An empty list in the activating argument has no value to pick, so `require` is
asked of nothing, as for a policy without context. The context is still
required, because the argument was supplied.

A missing or empty context is stated apart because evaluation does not catch
it: `a <= 10 || k == 1` is true for a small `a` when `k` is missing, and a
rule over every element of an empty list is true. An error is not true. -/
def holdsFor (q : RelationalPolicy) (choice : String → Param) (s : State) (c : Call) : Prop :=
  (c (choice q.var).name = none → (choice q.var).optional = true) ∧
  ((c (choice q.var).name).isSome →
    (∀ slot ∈ q.slots, ∃ vs, values choice c slot.1 = some vs ∧ (slot ∈ q.context → vs ≠ [])) ∧
    ∀ pick : String → Value,
      (∀ slot ∈ q.slots, ∃ vs, values choice c slot.1 = some vs ∧ pick slot.1 ∈ vs) →
      isTrue (eval s (q.pickEnv pick) q.require))

/-- The policy holds for a call of the tool.

Without context, it is `Policy.holds` for every parameter with the label.

With context, it holds for every fitting choice of parameters.

If no choice fits, the policy holds of every call. `covers` rules that out. -/
def holds (q : RelationalPolicy) (sig : Signature) (s : State) (c : Call) : Prop :=
  if q.context = [] then
    ∀ p ∈ sig.params, p.label = q.appliesTo → q.toPolicy.holds p s c
  else
    ∀ choice, q.fits sig choice → q.holdsFor choice s c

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

/-- In a tool without optional parameters or lists, a policy with context
comes down to this: for every fitting choice, all the chosen arguments are
supplied and `require` is true of them. -/
theorem holds_plain {q : RelationalPolicy} (hc : q.context ≠ []) {sig : Signature}
    (hsig : sig.plain) (s : State) (c : Call) :
    q.holds sig s c ↔ ∀ choice, q.fits sig choice →
      (∀ slot ∈ q.slots, (c (choice slot.1).name).isSome) ∧
      isTrue (eval s (q.env choice c) q.require) := by
  simp only [holds, hc, ite_false]
  refine forall_congr' fun choice => imp_congr_right fun hf => ?_
  have hv : ∀ slot ∈ q.slots, values choice c slot.1 = (c (choice slot.1).name).map ([·]) := by
    intro slot hs
    have hl := (hsig _ (hf slot hs).1).2
    unfold values
    cases c (choice slot.1).name with
    | none => rfl
    | some v => cases v <;> simp [Param.elements, hl]
  have hmain : (q.var, q.appliesTo) ∈ q.slots := List.mem_cons_self
  have henv : (∀ slot ∈ q.slots, (c (choice slot.1).name).isSome) →
      ∀ pick : String → Value,
        (∀ slot ∈ q.slots, ∃ vs, values choice c slot.1 = some vs ∧ pick slot.1 ∈ vs) →
        q.pickEnv pick = q.env choice c := by
    intro hall pick hp
    funext x
    unfold pickEnv env
    split
    · next hx =>
      obtain ⟨slot, hs, rfl⟩ := List.mem_map.mp hx
      obtain ⟨vs, e, hm⟩ := hp slot hs
      obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp (hall slot hs)
      rw [hv slot hs, hv'] at e
      simp only [Option.map_some, Option.some.injEq] at e
      subst e
      simp only [List.mem_singleton] at hm
      rw [hm, hv']
    · rfl
  constructor
  · intro ⟨hnone, hsome⟩
    have hx : (c (choice q.var).name).isSome := by
      cases h : c (choice q.var).name with
      | some _ => rfl
      | none => simp [(hsig _ (hf _ hmain).1).1] at hnone; exact absurd h hnone
    obtain ⟨hsup, hpick⟩ := hsome hx
    have hall : ∀ slot ∈ q.slots, (c (choice slot.1).name).isSome := by
      intro slot hs
      obtain ⟨vs, e, _⟩ := hsup slot hs
      rw [hv slot hs] at e
      cases h : c (choice slot.1).name with
      | some _ => rfl
      | none => simp [h] at e
    refine ⟨hall, ?_⟩
    let pick : String → Value := fun x => (c (choice x).name).getD (.scalar (.bool false))
    have hp : ∀ slot ∈ q.slots, ∃ vs, values choice c slot.1 = some vs ∧ pick slot.1 ∈ vs := by
      intro slot hs
      obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp (hall slot hs)
      exact ⟨[v], by rw [hv slot hs, hv']; rfl, by simp [pick, hv']⟩
    exact henv hall pick hp ▸ hpick pick hp
  · intro ⟨hall, htrue⟩
    refine ⟨fun h => ?_, fun _ => ⟨fun slot hs => ?_, fun pick hp => henv hall pick hp ▸ htrue⟩⟩
    · have := hall _ hmain
      simp [h] at this
    · obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp (hall slot hs)
      exact ⟨[v], by rw [hv slot hs, hv']; rfl, fun _ => by simp⟩

end RelationalPolicy

end MandatePap
