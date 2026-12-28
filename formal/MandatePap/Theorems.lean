-- SPDX-License-Identifier: Apache-2.0
import MandatePap.Closed
import MandatePap.Rename

/-!
The theorems. `policies_enforced` is the guarantee, and the others lead to it.

`generator_sound` is the statement that the guarantee needs: if the conditions
of a generated template hold for a call, so does every applicable policy.
`generator_complete` is the converse. It shows that soundness does not hold for
the wrong reason, such as conditions that refuse every call. `conform_sound`
carries the conditions from the template to a mandate and the gate model.
-/

namespace MandatePap


def isTrue (o : Outcome) : Prop := o = .bool true

/-- A policy holds for the argument of a parameter: for the value itself, or
for every element if the parameter is a list. If the argument is missing, the
parameter must be optional or the policy must hold without a value. -/
def Policy.holds (q : Policy) (p : Param) (s : State) (c : Call) : Prop :=
  match c p.name with
  | none => p.optional = true ∨ isTrue (eval s Env.empty q.require)
  | some v =>
    match p.type, v with
    | .scalar _, v => isTrue (eval s (Env.empty.set q.var v) q.require)
    | .list _, .list vs =>
      ∀ x ∈ vs, isTrue (eval s (Env.empty.set q.var (.scalar x)) q.require)
    | .list _, .scalar _ => False

def Condition.holds (k : Condition) (s : State) (c : Call) : Prop :=
  (k.optional = true ∧ c k.param = none) ∨ (k.ready c = true ∧ isTrue (eval s c k.expr))

/-- A condition without context asks nothing before its expression. -/
theorem Condition.holds_plain {k : Condition} (h : k.context = []) (s : State) (c : Call) :
    k.holds s c ↔ (k.optional = true ∧ c k.param = none) ∨ isTrue (eval s c k.expr) := by
  simp [Condition.holds, Condition.ready, h]

def Template.conditionsHold (t : Template) (s : State) (c : Call) : Prop :=
  ∀ k ∈ t.conditions, k.holds s c

/-- The call supplies every parameter that is not optional. -/
def Signature.completeCall (sig : Signature) (c : Call) : Prop :=
  ∀ p ∈ sig.params, p.optional = false → (c p.name).isSome

/-! ### Outcomes -/

theorem Outcome.and_true (a b : Outcome) : isTrue (a.and b) ↔ isTrue a ∧ isTrue b := by
  unfold isTrue Outcome.and Outcome.bool
  split <;> simp_all

theorem Outcome.all_true (os : List Outcome) : isTrue (Outcome.all os) ↔ ∀ o ∈ os, isTrue o := by
  induction os with
  | nil => simp [Outcome.all, isTrue]
  | cons o os ih =>
    have : Outcome.all (o :: os) = o.and (Outcome.all os) := rfl
    rw [this, Outcome.and_true, ih]
    simp

theorem error_not_true : ¬ isTrue .error := by
  simp [isTrue, Outcome.bool]

/-! ### One policy on one parameter -/

private theorem agree_single {x y : String} (k : Kind) {avoid : List String} {env₁ env₂ : Env}
    (he : env₁ x = env₂ y) (hm : y ∈ avoid) : Agree [(x, k)] avoid [(x, y)] env₁ env₂ := by
  intro z hz
  by_cases h : z = x
  · subst h
    simp [renamed, List.lookup, he, hm]
  · have : (z == x) = false := by simp [h]
    simp [List.lookup, this] at hz

/-- For an argument that is supplied, the condition and the policy agree. -/
theorem instantiate_exact {reserved : List String} {p : Param} {q : Policy} {path : String}
    {t : ScalarType} {k : Kind} (hp : p.name ∈ reserved)
    (hk : inferKind path [(q.var, .scalar t)] q.require = .ok k) (s : State) (c : Call)
    {v : Value} (hc : c p.name = some v) :
    (instantiate reserved p q).holds s c ↔ q.holds p s c := by
  have hp' : p.name ∈ reserved ++ q.require.namespaces := List.mem_append_left _ hp
  rw [Condition.holds_plain rfl]
  unfold Policy.holds instantiate
  cases ht : p.type with
  | scalar _ =>
    simp only [hc, reduceCtorEq, and_false, false_or]
    rw [eval_rename s path
      (agree_single (env₁ := Env.empty.set q.var v) _ (by simp [Env.set, hc]) hp') q.require hk]
  | list _ =>
    cases v with
    | scalar _ => simp [hc, eval, error_not_true]
    | list vs =>
      simp only [hc, reduceCtorEq, and_false, false_or, eval, Outcome.all_true, List.mem_map,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      refine forall_congr' fun x => imp_congr_right fun _ => ?_
      rw [eval_rename s path (agree_single (env₁ := Env.empty.set q.var (.scalar x)) _
        (by simp [Env.set]) List.mem_cons_self) q.require hk]

theorem instantiate_sound {reserved : List String} {p : Param} {q : Policy} {path : String}
    {t : ScalarType} {k : Kind} (hp : p.name ∈ reserved)
    (hk : inferKind path [(q.var, .scalar t)] q.require = .ok k) (s : State) (c : Call)
    (h : (instantiate reserved p q).holds s c) : q.holds p s c := by
  cases hc : c p.name with
  | some v => exact (instantiate_exact hp hk s c hc).mp h
  | none =>
    have hp' : p.name ∈ reserved ++ q.require.namespaces := List.mem_append_left _ hp
    rw [Condition.holds_plain rfl] at h
    unfold instantiate at h
    simp only [Policy.holds, hc]
    cases h with
    | inl h => exact .inl h.1
    | inr h =>
      cases ht : p.type with
      | scalar _ =>
        simp only [ht] at h
        rw [eval_rename s path
          (agree_single (env₁ := Env.empty) _ (by simp [Env.empty, hc]) hp') q.require hk] at h
        exact .inr h
      | list _ => simp [ht, hc, eval, error_not_true] at h

/-! ### What a successful generation checked -/

theorem checkPolicy_typed {path : String} {reserved : List String} {p : Param} {q : Policy}
    (h : checkPolicy path reserved p q = .ok ()) :
    ∃ t k, inferKind path [(q.var, .scalar t)] q.require = .ok k := by
  unfold checkPolicy at h
  dsimp only at h
  split at h
  · obtain ⟨_, h, _⟩ := bind_ok h
    cases h
  split at h
  · rename_i hcheck
    unfold checkCondition at hcheck
    obtain ⟨k, hk, _⟩ := bind_ok hcheck
    exact ⟨_, k, hk⟩
  · cases h

theorem generate_ok {policies : List Policy} {sig : Signature} {m : Maximums} {t : Template}
    (h : generate policies sig m = .ok t) :
    (t.conditions = sig.params.flatMap fun p =>
      (applicable policies p).map (instantiate (sig.params.map (·.name)) p)) ∧
    ∀ p ∈ sig.params, ∀ q ∈ applicable policies p,
      ∃ path t k, inferKind path [(q.var, .scalar t)] q.require = .ok k := by
  unfold generate at h
  obtain ⟨_, hchecks, h⟩ := bind_ok h
  refine ⟨by cases h; rfl, fun p hp q hq => ?_⟩
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hp
  have hmem : (p, i) ∈ sig.params.zipIdx := by
    rw [List.mk_mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hi, hget]
  have hparam := forM_ok hchecks _ hmem
  unfold checkParam at hparam
  obtain ⟨_, hpolicies, _⟩ := bind_ok hparam
  obtain ⟨t, k, hk⟩ := checkPolicy_typed (forM_ok hpolicies q hq)
  exact ⟨_, t, k, hk⟩

/-! ### Headline theorems -/

/-- If the conditions of a generated template hold for a call, every policy
that applies to a parameter of the tool holds for that call. -/
theorem generator_sound {policies : List Policy} {sig : Signature} {m : Maximums} {t : Template}
    (h : generate policies sig m = .ok t) (s : State) (c : Call)
    (hc : t.conditionsHold s c) :
    ∀ p ∈ sig.params, ∀ q ∈ applicable policies p, q.holds p s c := by
  intro p hp q hq
  obtain ⟨hconds, htyped⟩ := generate_ok h
  obtain ⟨_, _, _, hk⟩ := htyped p hp q hq
  refine instantiate_sound (List.mem_map_of_mem hp) hk s c (hc _ ?_)
  rw [hconds]
  exact List.mem_flatMap.mpr ⟨p, hp, List.mem_map_of_mem hq⟩

/-- If a call supplies the required arguments and satisfies every applicable
policy, the conditions of the generated template hold for it. -/
theorem generator_complete {policies : List Policy} {sig : Signature} {m : Maximums}
    {t : Template} (h : generate policies sig m = .ok t) (s : State) (c : Call)
    (hcall : sig.completeCall c)
    (hq : ∀ p ∈ sig.params, ∀ q ∈ applicable policies p, q.holds p s c) :
    t.conditionsHold s c := by
  intro k hk
  obtain ⟨hconds, htyped⟩ := generate_ok h
  rw [hconds] at hk
  obtain ⟨p, hp, hk⟩ := List.mem_flatMap.mp hk
  obtain ⟨q, hqa, rfl⟩ := List.mem_map.mp hk
  obtain ⟨_, _, _, hkind⟩ := htyped p hp q hqa
  cases hc : c p.name with
  | some v => exact (instantiate_exact (List.mem_map_of_mem hp) hkind s c hc).mpr (hq p hp q hqa)
  | none =>
    refine .inl ⟨?_, hc⟩
    cases ho : p.optional with
    | true => exact ho
    | false => simpa [hc] using hcall p hp ho

/-- A policy that mentions the label of a parameter is one that applies to it. -/
theorem mem_applicable {policies : List Policy} {p : Param} {q : Policy} :
    q ∈ applicable policies p ↔ q ∈ policies ∧ q.appliesTo = p.label := by
  simp [applicable, sortPolicies, List.mem_mergeSort]

/-- Extra conditions are combined with the generated ones by conjunction. -/
def Template.holdsWithExtra (t : Template) (extra : List Expr) (s : State) (c : Call) : Prop :=
  t.conditionsHold s c ∧ ∀ e ∈ extra, isTrue (eval s c e)

/-- Extra conditions never make a template more permissive. -/
theorem add_preserves (t : Template) (extra : List Expr) (s : State) (c : Call)
    (h : t.holdsWithExtra extra s c) : t.conditionsHold s c :=
  h.1

/-! ### Mandates -/

theorem require_nil {ok : Bool} {code message path : String} :
    require ok code message path = [] ↔ ok = true := by
  cases ok <;> simp [require]

theorem mem_of_lookup {l : List (String × Int)} {x : String} {n : Int}
    (h : l.lookup x = some n) : (x, n) ∈ l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    obtain ⟨y, k⟩ := a
    by_cases hxy : x = y
    · subst hxy
      simp at h
      simp [h]
    · have : (x == y) = false := by simp [hxy]
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- What the gate model checked before it approved a call. -/
theorem gate_approved {m : Mandate} {u : Usage} {s : State} {c : Call}
    (h : gate m u s c = .approve) :
    0 ≤ u.age ∧ u.age < m.validitySeconds ∧ u.used < m.maxUses ∧
    (∀ x ∈ m.maxItems, withinItems c x = true) ∧ (∀ x ∈ m.ceilings, withinCeiling c x = true) ∧
    ∃ env, bindAll s c m.extraBindings = some env ∧
      (∀ k ∈ m.conditions, k.passes s c env = true) ∧
      ∀ e ∈ m.extraConditions, evalsToTrue s env e = true := by
  unfold gate at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i h₁ h₂ h₃ h₄ _ env henv h₅ h₆
  simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨h₁.1, h₁.2, h₂, h₃, h₄, env, henv, h₅, h₆⟩

/-- If a mandate conforms to a template and the gate approves a call under it,
the conditions of the template hold for the call. -/
theorem conform_sound {m : Mandate} {t : Template} (h : conform m t = []) {u : Usage}
    {s : State} {c : Call} (hg : gate m u s c = .approve) : t.conditionsHold s c := by
  obtain ⟨_, _, _, _, _, env, henv, hconds, _⟩ := gate_approved hg
  simp only [conform, List.append_eq_nil_iff] at h
  obtain ⟨⟨⟨⟨⟨_, htemplate⟩, hsame⟩, hnames⟩, _⟩, _⟩ := h
  intro k hk
  have hclosed : k.expr.closed t.reservedNames = true :=
    require_nil.mp (List.flatMap_eq_nil_iff.mp htemplate k hk)
  have hmem : k ∈ m.conditions := by
    simp only [checkConditions, List.append_eq_nil_iff] at hsame
    simpa using require_nil.mp (List.flatMap_eq_nil_iff.mp hsame.1 k hk)
  have hagree : ∀ x ∈ t.reservedNames, env x = c x := by
    intro x hx
    refine bindAll_other henv fun hb => ?_
    simp only [checkNames, List.append_eq_nil_iff] at hnames
    have := List.flatMap_eq_nil_iff.mp hnames.1.1 x hb
    simp only [List.append_eq_nil_iff, require_nil] at this
    simp [hx] at this
  have hpass := hconds k hmem
  simp only [Condition.passes, evalsToTrue, Bool.or_eq_true, Bool.and_eq_true,
    Option.isNone_iff_eq_none, decide_eq_true_eq] at hpass
  rw [eval_closed s hagree k.expr hclosed] at hpass
  exact hpass

/-- An approved call is within the tenant's maximums. -/
theorem conform_limits {m : Mandate} {t : Template} (h : conform m t = []) {u : Usage}
    {s : State} {c : Call} (hg : gate m u s c = .approve) :
    u.used < t.maximums.maxUses ∧ u.age < t.maximums.maxValiditySeconds ∧
    ∀ p ∈ t.boundedLists, ∀ vs, c p = some (.list vs) → vs.length ≤ t.maximums.maxItems := by
  obtain ⟨_, hage, hused, hitems, _, _⟩ := gate_approved hg
  simp only [conform, List.append_eq_nil_iff] at h
  obtain ⟨⟨_, hvalues⟩, _⟩ := h
  simp only [checkValues, List.append_eq_nil_iff, require_nil, inRange, Bool.and_eq_true,
    decide_eq_true_eq] at hvalues
  obtain ⟨⟨⟨⟨huses, hvalidity⟩, hlists⟩, _⟩, _⟩ := hvalues
  refine ⟨by omega, by omega, fun p hp vs hvs => ?_⟩
  have hl := List.flatMap_eq_nil_iff.mp hlists p hp
  split at hl
  · rename_i n hn
    have hw := hitems (p, n) (mem_of_lookup hn)
    simp only [require_nil, Bool.and_eq_true, decide_eq_true_eq] at hl
    simp only [withinItems, hvs, decide_eq_true_eq] at hw
    omega
  · simp [require] at hl

/-- The guarantee. Any call that the gate approves, under a mandate that
conforms to the template generated for the tool, satisfies every policy that
applies to a parameter of the tool. -/
theorem policies_enforced {policies : List Policy} {sig : Signature} {max : Maximums}
    {t : Template} {m : Mandate} (hgen : generate policies sig max = .ok t)
    (hconf : conform m t = []) {u : Usage} {s : State} {c : Call}
    (hgate : gate m u s c = .approve) :
    ∀ p ∈ sig.params, ∀ q ∈ policies, q.appliesTo = p.label → q.holds p s c :=
  fun p hp q hq hl =>
    generator_sound hgen s c (conform_sound hconf hgate) p hp q (mem_applicable.mpr ⟨hq, hl⟩)

end MandatePap
