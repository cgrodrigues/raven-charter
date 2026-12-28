-- SPDX-License-Identifier: Apache-2.0
import MandatePap.Relational

/-!
The theorems about policies with context. They say of `generateWith` what
`Theorems` says of `generate`, against the definition in `Relational`.
-/

namespace MandatePap

/-! ### Values and names -/

theorem Param.elements_scalar {p : Param} (h : p.type.isList = false) (v : Value) :
    p.elements v = some [v] := by
  cases v <;> simp [Param.elements, h]

theorem Param.elements_list {p : Param} (h : p.type.isList = true) {v : Value}
    {vs : List Value} (he : p.elements v = some vs) :
    ∃ ws, v = .list ws ∧ vs = ws.map .scalar := by
  cases v with
  | scalar _ => simp [Param.elements, h] at he
  | list ws => exact ⟨ws, rfl, by simpa [Param.elements, h, eq_comm] using he⟩

theorem supplied_iff {c : Call} {x : String} :
    supplied c x = true ↔ ∃ v, c x = some v ∧ v ≠ .list [] := by
  unfold supplied
  split <;> simp_all

theorem renamed_cons_self (x y : String) (ren : List (String × String)) :
    renamed ((x, y) :: ren) x = y := by
  simp [renamed, List.lookup]

theorem renamed_cons_ne {x y z : String} (ren : List (String × String)) (h : z ≠ x) :
    renamed ((x, y) :: ren) z = renamed ren z := by
  have : (z == x) = false := by simp [h]
  simp [renamed, List.lookup, this]

private theorem ne_of_nodup {x : String} {rest : List (String × Param)}
    (h : ((x :: rest.map (·.1))).Nodup) : ∀ a ∈ rest, a.1 ≠ x := by
  intro a ha e
  exact (List.nodup_cons.mp h).1 (e ▸ List.mem_map_of_mem ha)

/-! ### Nested lists -/

/-- What the nested `all` of a condition asks of an environment: each list
parameter has a list, and `K` is true however one element is taken from each. -/
def nested (K : Env → Prop) : List (String × Param) → List String → Env → Prop
  | [], _, env => K env
  | (_, p) :: rest, avoid, env =>
    if p.type.isList then
      ∃ vs, env p.name = some (.list vs) ∧ ∀ v ∈ vs,
        nested K rest (fresh avoid "r" :: avoid) (env.set (fresh avoid "r") (.scalar v))
    else nested K rest avoid env

theorem all_true (s : State) (env : Env) (list r : String) (e : Expr) :
    isTrue (eval s env (.all (.var list) r e)) ↔
      ∃ vs, env list = some (.list vs) ∧
        ∀ v ∈ vs, isTrue (eval s (env.set r (.scalar v)) e) := by
  cases h : env list with
  | none => simp [eval, h, error_not_true]
  | some v =>
    cases v with
    | scalar _ => simp [eval, h, error_not_true]
    | list vs => simp [eval, h, Outcome.all_true]

theorem nest_true (s : State) (e : Expr) (chosen : List (String × Param)) :
    ∀ (avoid : List String) (env : Env),
      isTrue (eval s env (nest (bindLists avoid chosen).2.2 e)) ↔
        nested (fun env => isTrue (eval s env e)) chosen avoid env := by
  induction chosen with
  | nil => intro avoid env; simp [bindLists, nest, nested]
  | cons a rest ih =>
    obtain ⟨x, p⟩ := a
    intro avoid env
    by_cases hl : p.type.isList = true
    · simp only [bindLists, hl, ↓reduceIte, nested]
      have : nest ((p.name, fresh avoid "r") :: (bindLists (fresh avoid "r" :: avoid) rest).2.2) e
          = .all (.var p.name) (fresh avoid "r")
              (nest (bindLists (fresh avoid "r" :: avoid) rest).2.2 e) := rfl
      rw [this, all_true]
      simp only [ih]
    · have hl' : p.type.isList = false := by simpa using hl
      simp only [bindLists, hl', nested, Bool.false_eq_true, ↓reduceIte]
      exact ih avoid env

/-- The values that a call gives to the variables of a choice. -/
def admissible (env : Env) (chosen : List (String × Param)) (pick : String → Value) : Prop :=
  ∀ a ∈ chosen, ∃ vs, (env a.2.name).bind a.2.elements = some vs ∧ pick a.1 ∈ vs

/-- The environment in which the body is evaluated gives each variable, under
its new name, the value picked for it. -/
def reaches (avoid : List String) (chosen : List (String × Param)) (pick : String → Value)
    (env env' : Env) : Prop :=
  (∀ n ∈ avoid, env' n = env n) ∧
  ∀ a ∈ chosen, env' (renamed (bindLists avoid chosen).2.1 a.1) = some (pick a.1) ∧
    renamed (bindLists avoid chosen).2.1 a.1 ∈ (bindLists avoid chosen).1 ++ avoid

private theorem set_fresh {avoid : List String} {env : Env} {n : String} (v : Value)
    (h : n ∈ avoid) : env.set (fresh avoid "r") v n = env n := by
  have : n ≠ fresh avoid "r" := fun e => fresh_not_mem avoid "r" (e ▸ h)
  simp [Env.set, this]

/-- If the nested condition is true, the body is true for every pick. -/
theorem nested_pick {K : Env → Prop} (chosen : List (String × Param)) :
    ∀ (avoid : List String) (env : Env) (pick : String → Value),
      (chosen.map (·.1)).Nodup → (∀ a ∈ chosen, a.2.name ∈ avoid) →
      nested K chosen avoid env → admissible env chosen pick →
      ∃ env', K env' ∧ reaches avoid chosen pick env env' := by
  induction chosen with
  | nil =>
    intro avoid env pick _ _ h _
    exact ⟨env, h, fun _ _ => rfl, by simp⟩
  | cons a rest ih =>
    obtain ⟨x, p⟩ := a
    intro avoid env pick hnd hav h hadm
    have hne := ne_of_nodup (x := x) hnd
    have hnd' : (rest.map (·.1)).Nodup := (List.nodup_cons.mp hnd).2
    have hp : p.name ∈ avoid := hav (x, p) List.mem_cons_self
    obtain ⟨vs₀, hvs₀, hpick⟩ := hadm (x, p) List.mem_cons_self
    by_cases hl : p.type.isList = true
    · simp only [nested, hl, ↓reduceIte] at h
      obtain ⟨vs, hvs, hall⟩ := h
      simp only [hvs, Option.bind_some] at hvs₀
      obtain ⟨ws, hws, rfl⟩ := Param.elements_list hl hvs₀
      cases hws
      obtain ⟨v, hv, hpv⟩ := List.mem_map.mp hpick
      have hadm' : admissible (env.set (fresh avoid "r") (.scalar v)) rest pick := by
        intro a ha
        rw [set_fresh _ (hav a (List.mem_cons_of_mem _ ha))]
        exact hadm a (List.mem_cons_of_mem _ ha)
      obtain ⟨env', hK, hsame, hren⟩ := ih (fresh avoid "r" :: avoid) _ pick hnd'
        (fun a ha => List.mem_cons_of_mem _ (hav a (List.mem_cons_of_mem _ ha))) (hall v hv) hadm'
      refine ⟨env', hK, fun n hn => ?_, fun a ha => ?_⟩
      · rw [hsame n (List.mem_cons_of_mem _ hn), set_fresh _ hn]
      · simp only [bindLists, hl, ↓reduceIte]
        rcases List.mem_cons.mp ha with rfl | ha
        · rw [renamed_cons_self]
          refine ⟨?_, by simp⟩
          rw [hsame _ List.mem_cons_self, ← hpv]
          simp [Env.set]
        · rw [renamed_cons_ne _ (hne a ha)]
          obtain ⟨h₁, h₂⟩ := hren a ha
          refine ⟨h₁, ?_⟩
          simp only [List.mem_append, List.mem_cons] at h₂ ⊢
          rcases h₂ with h₂ | h₂ | h₂
          · exact .inl (.inr h₂)
          · exact .inl (.inl h₂)
          · exact .inr h₂
    · have hl' : p.type.isList = false := by simpa using hl
      simp only [nested, hl', Bool.false_eq_true, ↓reduceIte] at h
      cases hv : env p.name with
      | none => simp [hv] at hvs₀
      | some v =>
        simp only [hv, Option.bind_some, Param.elements_scalar hl', Option.some.injEq] at hvs₀
        subst hvs₀
        simp only [List.mem_singleton] at hpick
        obtain ⟨env', hK, hsame, hren⟩ := ih avoid env pick hnd'
          (fun a ha => hav a (List.mem_cons_of_mem _ ha)) h
          (fun a ha => hadm a (List.mem_cons_of_mem _ ha))
        refine ⟨env', hK, hsame, fun a ha => ?_⟩
        simp only [bindLists, hl', Bool.false_eq_true, ↓reduceIte]
        rcases List.mem_cons.mp ha with rfl | ha
        · rw [renamed_cons_self]
          exact ⟨by rw [hsame _ hp, hv, hpick], List.mem_append_right _ hp⟩
        · rw [renamed_cons_ne _ (hne a ha)]
          exact hren a ha

/-- If every variable has values and the body is true for every pick, the
nested condition is true. -/
theorem nested_of_picks {K : Env → Prop} (chosen : List (String × Param)) :
    ∀ (avoid : List String) (env : Env),
      (chosen.map (·.1)).Nodup → (∀ a ∈ chosen, a.2.name ∈ avoid) →
      (∀ a ∈ chosen, ∃ vs, (env a.2.name).bind a.2.elements = some vs) →
      (∀ pick env', admissible env chosen pick → reaches avoid chosen pick env env' → K env') →
      nested K chosen avoid env := by
  induction chosen with
  | nil =>
    intro avoid env _ _ _ h
    exact h (fun _ => .scalar (.bool false)) env (by simp [admissible]) ⟨fun _ _ => rfl, by simp⟩
  | cons a rest ih =>
    obtain ⟨x, p⟩ := a
    intro avoid env hnd hav hvals h
    have hne := ne_of_nodup (x := x) hnd
    have hnd' : (rest.map (·.1)).Nodup := (List.nodup_cons.mp hnd).2
    have hp : p.name ∈ avoid := hav (x, p) List.mem_cons_self
    obtain ⟨vs₀, hvs₀⟩ := hvals (x, p) List.mem_cons_self
    cases hv : env p.name with
    | none => simp [hv] at hvs₀
    | some v₀ =>
      simp only [hv, Option.bind_some] at hvs₀
      by_cases hl : p.type.isList = true
      · obtain ⟨ws, rfl, rfl⟩ := Param.elements_list hl hvs₀
        simp only [nested, hl, ↓reduceIte]
        refine ⟨ws, hv, fun v hvm => ?_⟩
        refine ih (fresh avoid "r" :: avoid) _ hnd'
          (fun a ha => List.mem_cons_of_mem _ (hav a (List.mem_cons_of_mem _ ha)))
          (fun a ha => by
            rw [set_fresh _ (hav a (List.mem_cons_of_mem _ ha))]
            exact hvals a (List.mem_cons_of_mem _ ha))
          (fun pick env' hadm hreach => ?_)
        refine h (fun z => if z = x then .scalar v else pick z) env' (fun a ha => ?_)
          ⟨fun n hn => ?_, fun a ha => ?_⟩
        · rcases List.mem_cons.mp ha with rfl | ha
          · exact ⟨ws.map .scalar, by simp [hv, Param.elements, hl],
              by simpa using hvm⟩
          · obtain ⟨vs, e, hm⟩ := hadm a ha
            rw [set_fresh _ (hav a (List.mem_cons_of_mem _ ha))] at e
            exact ⟨vs, e, by simpa [hne a ha] using hm⟩
        · rw [hreach.1 n (List.mem_cons_of_mem _ hn), set_fresh _ hn]
        · simp only [bindLists, hl, ↓reduceIte]
          rcases List.mem_cons.mp ha with rfl | ha
          · rw [renamed_cons_self]
            refine ⟨?_, by simp⟩
            rw [hreach.1 _ List.mem_cons_self]
            simp [Env.set]
          · rw [renamed_cons_ne _ (hne a ha)]
            obtain ⟨h₁, h₂⟩ := hreach.2 a ha
            refine ⟨by simpa [hne a ha] using h₁, ?_⟩
            simp only [List.mem_append, List.mem_cons] at h₂ ⊢
            rcases h₂ with h₂ | h₂ | h₂
            · exact .inl (.inr h₂)
            · exact .inl (.inl h₂)
            · exact .inr h₂
      · have hl' : p.type.isList = false := by simpa using hl
        simp only [nested, hl', Bool.false_eq_true, ↓reduceIte]
        refine ih avoid env hnd' (fun a ha => hav a (List.mem_cons_of_mem _ ha))
          (fun a ha => hvals a (List.mem_cons_of_mem _ ha)) (fun pick env' hadm hreach => ?_)
        refine h (fun z => if z = x then v₀ else pick z) env' (fun a ha => ?_)
          ⟨hreach.1, fun a ha => ?_⟩
        · rcases List.mem_cons.mp ha with rfl | ha
          · exact ⟨[v₀], by simp [hv, Param.elements_scalar hl'], by simp⟩
          · obtain ⟨vs, e, hm⟩ := hadm a ha
            exact ⟨vs, e, by simpa [hne a ha] using hm⟩
        · simp only [bindLists, hl', Bool.false_eq_true, ↓reduceIte]
          rcases List.mem_cons.mp ha with rfl | ha
          · rw [renamed_cons_self]
            exact ⟨by simp [hreach.1 _ hp, hv], List.mem_append_right _ hp⟩
          · rw [renamed_cons_ne _ (hne a ha)]
            obtain ⟨h₁, h₂⟩ := hreach.2 a ha
            exact ⟨by simpa [hne a ha] using h₁, h₂⟩

/-- If the nested condition is true, a list parameter has a list, provided no
list before it is empty. -/
theorem nested_values {K : Env → Prop} (pre : List (String × Param)) :
    ∀ (a : String × Param) (post : List (String × Param)) (avoid : List String) (env : Env),
      (∀ b ∈ pre ++ a :: post, b.2.name ∈ avoid) → nested K (pre ++ a :: post) avoid env →
      (∀ b ∈ pre, env b.2.name ≠ some (.list [])) → a.2.type.isList = true →
      ∃ vs, env a.2.name = some (.list vs) := by
  induction pre with
  | nil =>
    intro a post avoid env _ h _ hl
    obtain ⟨x, p⟩ := a
    simp only [List.nil_append, nested, show p.type.isList = true from hl, ↓reduceIte] at h
    obtain ⟨vs, hvs, _⟩ := h
    exact ⟨vs, hvs⟩
  | cons b pre ih =>
    obtain ⟨y, p'⟩ := b
    intro a post avoid env hav h hne hl
    have hav' : ∀ b ∈ pre ++ a :: post, b.2.name ∈ avoid :=
      fun b hb => hav b (List.mem_cons_of_mem _ hb)
    have ha : a.2.name ∈ avoid := hav' a (by simp)
    by_cases hl' : p'.type.isList = true
    · simp only [List.cons_append, nested, hl', ↓reduceIte] at h
      obtain ⟨vs, hvs, hall⟩ := h
      cases vs with
      | nil => exact absurd hvs (hne (y, p') List.mem_cons_self)
      | cons v vs =>
        obtain ⟨ws, hws⟩ := ih a post (fresh avoid "r" :: avoid) _
          (fun b hb => List.mem_cons_of_mem _ (hav' b hb)) (hall v List.mem_cons_self)
          (fun b hb => by
            rw [set_fresh _ (hav' b (List.mem_append_left _ hb))]
            exact hne b (List.mem_cons_of_mem _ hb)) hl
        exact ⟨ws, by rwa [set_fresh _ ha] at hws⟩
    · have hl'' : p'.type.isList = false := by simpa using hl'
      simp only [List.cons_append, nested, hl'', Bool.false_eq_true, ↓reduceIte] at h
      exact ih a post avoid env hav' h (fun b hb => hne b (List.mem_cons_of_mem _ hb)) hl

/-! ### One policy for one choice of parameters -/

theorem kindsOf_lookup {chosen : List (String × Param)} {x : String}
    (h : ((kindsOf chosen).lookup x).isSome) : x ∈ chosen.map (·.1) := by
  induction chosen with
  | nil => simp [kindsOf] at h
  | cons a rest ih =>
    obtain ⟨y, p⟩ := a
    by_cases hxy : x = y
    · simp [hxy]
    · have hb : (x == y) = false := by simp [hxy]
      have : (kindsOf ((y, p) :: rest)).lookup x = (kindsOf rest).lookup x := by
        cases ht : p.type <;> simp [kindsOf, ht, List.lookup, hb]
      rw [this] at h
      exact List.mem_cons_of_mem _ (ih h)

namespace RelationalPolicy

/-- The parameters that a choice gives to the context. -/
def chosen (q : RelationalPolicy) (choice : String → Param) : List (String × Param) :=
  q.context.map fun slot => (slot.1, choice slot.1)

/-- The variables in the order of the nested lists: the context, then the one
that activates the policy. -/
def bound (q : RelationalPolicy) (choice : String → Param) : List (String × Param) :=
  q.chosen choice ++ [(q.var, choice q.var)]

theorem mem_bound {q : RelationalPolicy} {choice : String → Param} {a : String × Param} :
    a ∈ q.bound choice ↔ ∃ slot ∈ q.slots, a = (slot.1, choice slot.1) := by
  constructor
  · intro h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨slot, hs, rfl⟩ := List.mem_map.mp h
      exact ⟨slot, List.mem_cons_of_mem _ hs, rfl⟩
    · exact ⟨_, List.mem_cons_self, List.mem_singleton.mp h⟩
  · rintro ⟨slot, hs, rfl⟩
    rcases List.mem_cons.mp hs with rfl | hs
    · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    · exact List.mem_append_left _ (List.mem_map_of_mem hs)

theorem bound_nodup {q : RelationalPolicy} (hq : q.wellFormed) (choice : String → Param) :
    ((q.bound choice).map (·.1)).Nodup := by
  have h := hq.1
  simp only [slots, List.map_cons, List.nodup_cons] at h
  simp only [bound, chosen, List.map_append, List.map_map, List.map_cons, List.map_nil]
  have : (fun slot : String × String => (slot.1, choice slot.1).1) = (·.1) := rfl
  rw [List.nodup_append]
  refine ⟨by simpa [Function.comp_def] using h.2, by simp, fun a ha b hb e => ?_⟩
  simp only [List.mem_singleton] at hb
  subst hb e
  exact h.1 (by simpa [Function.comp_def] using ha)

theorem bound_reserved {q : RelationalPolicy} {sig : Signature} {choice : String → Param}
    (hf : q.fits sig choice) :
    ∀ a ∈ q.bound choice, a.2.name ∈ sig.params.map (·.name) ++ q.require.namespaces := by
  intro a ha
  obtain ⟨slot, hs, rfl⟩ := mem_bound.mp ha
  exact List.mem_append_left _ (List.mem_map_of_mem (hf slot hs).1)

private theorem agree_of_reaches {q : RelationalPolicy} {choice : String → Param}
    {avoid : List String} {pick : String → Value} {env env' : Env}
    (h : reaches avoid (q.bound choice) pick env env') :
    Agree (kindsOf ((q.var, choice q.var) :: q.chosen choice))
      ((bindLists avoid (q.bound choice)).1 ++ avoid) (bindLists avoid (q.bound choice)).2.1
      (q.pickEnv pick) env' := by
  intro x hx
  have hx' : x ∈ q.slots.map (·.1) := by
    have := kindsOf_lookup hx
    simpa [chosen, slots, Function.comp_def] using this
  obtain ⟨slot, hs, rfl⟩ := List.mem_map.mp hx'
  obtain ⟨h₁, h₂⟩ := h.2 (slot.1, choice slot.1) (mem_bound.mpr ⟨slot, hs, rfl⟩)
  exact ⟨by simp only [pickEnv, hx', ↓reduceIte]; exact h₁.symm, h₂⟩

private theorem admissible_iff {q : RelationalPolicy} {choice : String → Param} {c : Call}
    {pick : String → Value} :
    admissible c (q.bound choice) pick ↔
      ∀ slot ∈ q.slots, ∃ vs, values choice c slot.1 = some vs ∧ pick slot.1 ∈ vs := by
  constructor
  · intro h slot hs
    exact h (slot.1, choice slot.1) (mem_bound.mpr ⟨slot, hs, rfl⟩)
  · intro h a ha
    obtain ⟨slot, hs, rfl⟩ := mem_bound.mp ha
    exact h slot hs

/-- If the condition for a choice of parameters holds for a call, so does the
policy for that choice. No assumption is made about the call. -/
theorem instantiateWith_sound {q : RelationalPolicy} {sig : Signature} {choice : String → Param}
    {path : String} {k : Kind} (hq : q.wellFormed) (hctx : q.context ≠ [])
    (hf : q.fits sig choice)
    (hk : inferKind path (kindsOf ((q.var, choice q.var) :: q.chosen choice)) q.require = .ok k)
    (s : State) (c : Call)
    (h : (instantiateWith (sig.params.map (·.name)) q (choice q.var) (q.chosen choice)).holds s c) :
    q.holdsFor choice s c := by
  have hempty : ((q.chosen choice).map (·.2.name)).isEmpty = false := by
    cases hc : q.context with
    | nil => exact absurd hc hctx
    | cons _ _ => simp [chosen, hc]
  constructor
  · intro hnone
    rcases h with h | h
    · exact h.1
    · have := h.1
      simp [Condition.ready, instantiateWith, hempty, hnone] at this
  · intro hsome
    rcases h with h | h
    · have := h.2
      simp only [instantiateWith] at this
      simp [this] at hsome
    · obtain ⟨hready, htrue⟩ := h
      have hsup : ∀ slot ∈ q.context, supplied c (choice slot.1).name = true := by
        simp only [Condition.ready, instantiateWith, hempty, Bool.false_or, Bool.and_eq_true,
          List.all_eq_true] at hready
        intro slot hs
        exact hready.2 _ (List.mem_map_of_mem (f := fun a : String × Param => a.2.name)
          (List.mem_map_of_mem (f := fun slot : String × String => (slot.1, choice slot.1)) hs))
      have hnest := (nest_true s _ (q.bound choice) _ c).mp htrue
      refine ⟨fun slot hs => ?_, fun pick hp => ?_⟩
      · have hval : ∃ v, c (choice slot.1).name = some v ∧ (slot ∈ q.context → v ≠ .list []) := by
          rcases List.mem_cons.mp hs with rfl | hin
          · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
            exact ⟨v, hv, fun hin => by
              obtain ⟨w, hw, hne⟩ := supplied_iff.mp (hsup _ hin)
              rw [hv] at hw; cases hw; exact hne⟩
          · obtain ⟨v, hv, hne⟩ := supplied_iff.mp (hsup _ hin)
            exact ⟨v, hv, fun _ => hne⟩
        obtain ⟨v, hv, hne⟩ := hval
        by_cases hl : (choice slot.1).type.isList = true
        · have hsplit : ∃ pre post, q.bound choice = pre ++ (slot.1, choice slot.1) :: post ∧
              ∀ b ∈ pre, b ∈ q.chosen choice := by
            rcases List.mem_cons.mp hs with rfl | hin
            · exact ⟨q.chosen choice, [], rfl, fun _ hb => hb⟩
            · obtain ⟨pre, post, e⟩ := List.append_of_mem
                (List.mem_map_of_mem (f := fun slot : String × String => (slot.1, choice slot.1)) hin)
              refine ⟨pre, post ++ [(q.var, choice q.var)], ?_, fun b hb => ?_⟩
              · show q.chosen choice ++ _ = _
                rw [show q.chosen choice = pre ++ (slot.1, choice slot.1) :: post from e]
                simp
              · rw [show q.chosen choice = pre ++ (slot.1, choice slot.1) :: post from e]
                exact List.mem_append_left _ hb
          obtain ⟨pre, post, e, hpre⟩ := hsplit
          have hav := bound_reserved hf
          rw [e] at hav hnest
          obtain ⟨ws, hws⟩ := nested_values pre _ post _ c hav hnest (fun b hb => by
            obtain ⟨slot', hs', rfl⟩ := List.mem_map.mp (hpre b hb)
            obtain ⟨w, hw, hne'⟩ := supplied_iff.mp (hsup _ hs')
            intro e'
            rw [hw] at e'
            cases e'
            exact hne' rfl) hl
          rw [hv] at hws
          cases hws
          refine ⟨ws.map .scalar, by simp [values, hv, Param.elements, hl], fun hin => ?_⟩
          intro e'
          exact hne hin (by simpa using e')
        · have hl' : (choice slot.1).type.isList = false := by simpa using hl
          exact ⟨[v], by simp [values, hv, Param.elements_scalar hl'], fun _ => by simp⟩
      · obtain ⟨env', hK, hreach⟩ := nested_pick (q.bound choice) _ c pick (bound_nodup hq choice)
          (bound_reserved hf) hnest (admissible_iff.mpr hp)
        rw [← eval_rename s path (agree_of_reaches hreach) q.require hk]
        exact hK

/-- The converse, for a call that gives no empty list to a context parameter
that is not a list. The gate takes an empty list for a missing argument without
looking at the type of the parameter. -/
theorem instantiateWith_complete {q : RelationalPolicy} {sig : Signature}
    {choice : String → Param} {path : String} {k : Kind} (hq : q.wellFormed)
    (hf : q.fits sig choice)
    (hk : inferKind path (kindsOf ((q.var, choice q.var) :: q.chosen choice)) q.require = .ok k)
    (s : State) (c : Call)
    (hne : ∀ slot ∈ q.context, (choice slot.1).type.isList = false →
      c (choice slot.1).name ≠ some (.list []))
    (h : q.holdsFor choice s c) :
    (instantiateWith (sig.params.map (·.name)) q (choice q.var) (q.chosen choice)).holds s c := by
  cases hc : c (choice q.var).name with
  | none => exact .inl ⟨h.1 hc, hc⟩
  | some v₀ =>
    obtain ⟨hvals, hpicks⟩ := h.2 (by simp [hc])
    refine .inr ⟨?_, ?_⟩
    · simp only [Condition.ready, instantiateWith, Bool.or_eq_true, Bool.and_eq_true,
        List.all_eq_true]
      refine .inr ⟨by simp [hc], fun n hn => ?_⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hn
      obtain ⟨slot, hs, rfl⟩ := List.mem_map.mp ha
      obtain ⟨vs, hvs, hnonempty⟩ := hvals slot (List.mem_cons_of_mem _ hs)
      cases hv : c (choice slot.1).name with
      | none => simp [values, hv] at hvs
      | some v =>
        refine supplied_iff.mpr ⟨v, hv, fun e => ?_⟩
        subst e
        by_cases hl : (choice slot.1).type.isList = true
        · simp [values, hv, Param.elements, hl] at hvs
          exact hnonempty hs hvs
        · exact hne slot hs (by simpa using hl) hv
    · refine (nest_true s _ (q.bound choice) _ c).mpr ?_
      refine nested_of_picks (q.bound choice) _ c (bound_nodup hq choice) (bound_reserved hf)
        (fun a ha => ?_) (fun pick env' hadm hreach => ?_)
      · obtain ⟨slot, hs, rfl⟩ := mem_bound.mp ha
        obtain ⟨vs, hvs, _⟩ := hvals slot hs
        exact ⟨vs, hvs⟩
      · exact (congrArg isTrue (eval_rename s path (agree_of_reaches hreach) q.require hk)).mpr
          (hpicks pick (admissible_iff.mp hadm))

end RelationalPolicy

/-! ### What a successful generation checked -/

theorem mem_labelled {sig : Signature} {label : String} {p : Param} :
    p ∈ labelled sig label ↔ p ∈ sig.params ∧ p.label = label := by
  simp [labelled]

theorem labelled_isEmpty {sig : Signature} {label : String} :
    (labelled sig label).isEmpty = false ↔ ∃ p ∈ sig.params, p.label = label := by
  cases h : labelled sig label with
  | nil =>
    simp only [List.isEmpty_nil, Bool.true_eq_false, false_iff, not_exists, not_and]
    intro p hp hl
    have : p ∈ labelled sig label := mem_labelled.mpr ⟨hp, hl⟩
    simp [h] at this
  | cons p rest =>
    have : p ∈ labelled sig label := by simp [h]
    simpa using ⟨p, mem_labelled.mp this⟩

/-- The parameters of a fitting choice are one of the assignments. -/
theorem mem_assignments {sig : Signature} {choice : String → Param}
    (context : List (String × String))
    (h : ∀ slot ∈ context, choice slot.1 ∈ sig.params ∧ (choice slot.1).label = slot.2) :
    context.map (fun slot => (slot.1, choice slot.1)) ∈ assignments sig context := by
  induction context with
  | nil => simp [assignments]
  | cons slot rest ih =>
    obtain ⟨x, label⟩ := slot
    simp only [assignments, List.map_cons, List.mem_flatMap, List.mem_map]
    exact ⟨choice x, mem_labelled.mpr (h (x, label) List.mem_cons_self), _,
      ih fun slot hs => h slot (List.mem_cons_of_mem _ hs), rfl⟩

/-- Every assignment is the parameters of a choice, which can be taken to
agree with `base` on the other names. -/
theorem assignments_choice {sig : Signature} (base : String → Param)
    (context : List (String × String)) :
    ∀ chosen ∈ assignments sig context, (context.map (·.1)).Nodup →
      ∃ choice : String → Param, chosen = context.map (fun slot => (slot.1, choice slot.1)) ∧
        (∀ slot ∈ context, choice slot.1 ∈ sig.params ∧ (choice slot.1).label = slot.2) ∧
        ∀ z, z ∉ context.map (·.1) → choice z = base z := by
  induction context with
  | nil =>
    intro chosen h _
    simp only [assignments, List.mem_singleton] at h
    exact ⟨base, by simp [h], by simp, fun _ _ => rfl⟩
  | cons slot rest ih =>
    obtain ⟨x, label⟩ := slot
    intro chosen h hnd
    simp only [assignments, List.mem_flatMap, List.mem_map] at h
    obtain ⟨p, hp, chosen', hc, rfl⟩ := h
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨choice, rfl, hfits, hbase⟩ := ih chosen' hc hnd.2
    have hx : ∀ slot ∈ rest, slot.1 ≠ x := fun slot hs e =>
      hnd.1 (e ▸ List.mem_map_of_mem hs)
    refine ⟨fun z => if z = x then p else choice z, ?_, ?_, ?_⟩
    · simp only [List.map_cons, ↓reduceIte, List.cons.injEq, true_and]
      exact List.map_congr_left fun slot hs => by simp [hx slot hs]
    · intro slot hs
      rcases List.mem_cons.mp hs with rfl | hs
      · simpa using mem_labelled.mp hp
      · simpa [hx slot hs] using hfits slot hs
    · intro z hz
      simp only [List.map_cons, List.mem_cons, not_or] at hz
      simp [hz.1, hbase z hz.2]

theorem checkChoice_typed {path : String} {q : RelationalPolicy} {chosen : List (String × Param)}
    (h : checkChoice path q chosen = .ok ()) :
    ∃ k, inferKind path (kindsOf chosen) q.require = .ok k := by
  unfold checkChoice at h
  dsimp only at h
  split at h
  · rename_i hcheck
    obtain ⟨k, hk, _⟩ := bind_ok hcheck
    exact ⟨k, hk⟩
  · cases h

/-- What the check of a policy with context found, for a tool that activates it:
a parameter for every label, and a well-typed policy for every choice. -/
theorem checkWith_ok {reserved : List String} {sig : Signature} {q : RelationalPolicy}
    (h : checkWith reserved sig q = .ok ()) (ha : ∃ p ∈ sig.params, p.label = q.appliesTo) :
    (∀ slot ∈ q.context, ∃ p ∈ sig.params, p.label = slot.2) ∧
    ∀ p ∈ sig.params, p.label = q.appliesTo → ∀ chosen ∈ assignments sig q.context,
      ∃ path k, inferKind path (kindsOf ((q.var, p) :: chosen)) q.require = .ok k := by
  unfold checkWith at h
  split at h
  · rename_i hempty
    rw [labelled_isEmpty.mpr ha] at hempty
    cases hempty
  obtain ⟨_, hlabels, h⟩ := bind_ok h
  obtain ⟨_, _, hparams⟩ := bind_ok h
  refine ⟨fun slot hs => ?_, fun p hp hl chosen hc => ?_⟩
  · have := forM_ok hlabels slot hs
    obtain ⟨x, label⟩ := slot
    dsimp only at this
    split at this
    · cases this
    · rename_i hne
      exact labelled_isEmpty.mp (by simpa using hne)
  · obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hp
    have hmem : (p, i) ∈ sig.params.zipIdx := by
      rw [List.mk_mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hi, hget]
    have := forM_ok hparams _ hmem
    simp only [hl, beq_self_eq_true, ↓reduceIte] at this
    obtain ⟨k, hk⟩ := checkChoice_typed (forM_ok this chosen hc)
    exact ⟨_, k, hk⟩

theorem mem_withContext {policies : List RelationalPolicy} {q : RelationalPolicy} :
    q ∈ RelationalPolicy.sort (policies.filter (!·.context.isEmpty)) ↔
      q ∈ policies ∧ q.context ≠ [] := by
  simp [RelationalPolicy.sort, List.mem_mergeSort]

/-- What a successful generation gives: the template of the policies without
context, the conditions of the others after it, and their checks. -/
theorem generateWith_ok {policies : List RelationalPolicy} {sig : Signature} {m : Maximums}
    {t : Template} (h : generateWith policies sig m = .ok t) :
    ∃ t₀, generate ((policies.filter (·.context.isEmpty)).map (·.toPolicy)) sig m = .ok t₀ ∧
      (∀ k, k ∈ t.conditions ↔ k ∈ t₀.conditions ∨
        ∃ p ∈ sig.params, ∃ q ∈ policies, q.context ≠ [] ∧ q.appliesTo = p.label ∧
          ∃ chosen ∈ assignments sig q.context,
            instantiateWith (sig.params.map (·.name)) q p chosen = k) ∧
      ∀ q ∈ policies, q.context ≠ [] → checkWith (sig.params.map (·.name)) sig q = .ok () := by
  unfold generateWith at h
  obtain ⟨t₀, h₀, h⟩ := bind_ok h
  refine ⟨t₀, h₀, ?_⟩
  dsimp only at h
  split at h
  · rename_i hempty
    have hnone : ∀ q ∈ policies, q.context ≠ [] → False := by
      intro q hq hc
      have := mem_withContext.mpr ⟨hq, hc⟩
      rw [List.isEmpty_iff.mp hempty] at this
      cases this
    cases h
    refine ⟨fun k => ⟨.inl, fun hk => ?_⟩, fun q hq hc => (hnone q hq hc).elim⟩
    rcases hk with hk | ⟨_, _, q, hq, hc, _⟩
    · exact hk
    · exact (hnone q hq hc).elim
  · obtain ⟨_, hchecks, h⟩ := bind_ok h
    cases h
    refine ⟨fun k => ?_, fun q hq hc => forM_ok hchecks q (mem_withContext.mpr ⟨hq, hc⟩)⟩
    simp only [List.mem_append, List.mem_flatMap, List.mem_filter, mem_withContext, conditionsWith,
      List.mem_map, beq_iff_eq]
    constructor
    · rintro (hk | ⟨p, hp, q, ⟨⟨hq, hc⟩, hl⟩, chosen, hch, rfl⟩)
      · exact .inl hk
      · exact .inr ⟨p, hp, q, hq, hc, hl, chosen, hch, rfl⟩
    · rintro (hk | ⟨p, hp, q, hq, hc, hl, chosen, hch, rfl⟩)
      · exact .inl hk
      · exact .inr ⟨p, hp, q, ⟨⟨hq, hc⟩, hl⟩, chosen, hch, rfl⟩

/-! ### Headline theorems -/

/-- The call gives no empty list to a parameter that is not a list and that a
policy can read as context. Other parameters are not constrained. -/
def noEmptyContext (policies : List RelationalPolicy) (sig : Signature) (c : Call) : Prop :=
  ∀ q ∈ policies, ∀ slot ∈ q.context, ∀ p ∈ sig.params, p.label = slot.2 →
    p.type.isList = false → c p.name ≠ some (.list [])

/-- If generation succeeds, every well-formed policy that the tool activates
has a choice of parameters, so `holds` does not hold of it for want of one. -/
theorem relational_generator_covers {policies : List RelationalPolicy} {sig : Signature}
    {m : Maximums} {t : Template} (h : generateWith policies sig m = .ok t) :
    ∀ q ∈ policies, q.wellFormed → q.covers sig := by
  intro q hq hwf
  obtain ⟨_, _, _, hchecks⟩ := generateWith_ok h
  by_cases hc : q.context = []
  · rintro ⟨p, hp, hl⟩
    refine ⟨fun _ => p, fun slot hs => ?_⟩
    simp only [RelationalPolicy.slots, hc, List.mem_singleton] at hs
    subst hs
    exact ⟨hp, hl⟩
  · rw [RelationalPolicy.covers_iff hwf]
    exact fun ha => (checkWith_ok (hchecks q hq hc) ha).1

/-- If the conditions of a generated template hold for a call, every policy
holds for that call. No assumption is made about the call. -/
theorem relational_generator_sound {policies : List RelationalPolicy} {sig : Signature}
    {m : Maximums} {t : Template} (h : generateWith policies sig m = .ok t)
    (hwf : ∀ q ∈ policies, q.wellFormed) (s : State) (c : Call) (hc : t.conditionsHold s c) :
    ∀ q ∈ policies, q.holds sig s c := by
  intro q hq
  obtain ⟨t₀, h₀, hconds, hchecks⟩ := generateWith_ok h
  unfold RelationalPolicy.holds
  split
  · rename_i hctx
    intro p hp hl
    refine generator_sound h₀ s c (fun k hk => hc k ((hconds k).mpr (.inl hk))) p hp q.toPolicy
      (mem_applicable.mpr ⟨List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, by simp [hctx]⟩, rfl⟩,
        hl.symm⟩)
  · rename_i hctx
    intro choice hf
    obtain ⟨hp, hl⟩ := hf _ List.mem_cons_self
    have hch : q.chosen choice ∈ assignments sig q.context :=
      mem_assignments q.context fun slot hs => hf slot (List.mem_cons_of_mem _ hs)
    obtain ⟨_, _, hk⟩ := (checkWith_ok (hchecks q hq hctx) ⟨_, hp, hl⟩).2 _ hp hl _ hch
    exact RelationalPolicy.instantiateWith_sound (hwf q hq) hctx hf hk s c
      (hc _ ((hconds _).mpr (.inr ⟨_, hp, q, hq, hctx, hl.symm, _, hch, rfl⟩)))

/-- The converse: if a call satisfies every policy, the conditions of the
generated template hold for it. The call must supply the required arguments,
as in `generator_complete`, and give no empty list to a context parameter that
is not a list. So the template refuses no such call that the policies allow,
and soundness is not due to conditions that refuse every call. -/
theorem relational_generator_complete {policies : List RelationalPolicy} {sig : Signature}
    {m : Maximums} {t : Template} (h : generateWith policies sig m = .ok t)
    (hwf : ∀ q ∈ policies, q.wellFormed) (s : State) (c : Call) (hcall : sig.completeCall c)
    (hlists : noEmptyContext policies sig c) (hq : ∀ q ∈ policies, q.holds sig s c) :
    t.conditionsHold s c := by
  intro k hk
  obtain ⟨t₀, h₀, hconds, hchecks⟩ := generateWith_ok h
  rcases (hconds k).mp hk with hk | ⟨p, hp, q, hqm, hctx, hl, chosen, hch, rfl⟩
  · refine generator_complete h₀ s c hcall (fun p hp q' hq' => ?_) k hk
    obtain ⟨hmem, hl⟩ := mem_applicable.mp hq'
    obtain ⟨q, hqf, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨hqm, hctx⟩ := List.mem_filter.mp hqf
    have := hq q hqm
    simp only [RelationalPolicy.holds, List.isEmpty_iff.mp hctx, ↓reduceIte] at this
    exact this p hp hl.symm
  · have hnd := (hwf q hqm).1
    simp only [RelationalPolicy.slots, List.map_cons, List.nodup_cons] at hnd
    obtain ⟨choice, rfl, hfits, hbase⟩ := assignments_choice (fun _ => p) q.context chosen hch hnd.2
    have hmain : choice q.var = p := hbase _ hnd.1
    have hf : q.fits sig choice := by
      intro slot hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨hmain ▸ hp, hmain ▸ hl.symm⟩
      · exact hfits slot hs
    have hholds := hq q hqm
    simp only [RelationalPolicy.holds, hctx, ↓reduceIte] at hholds
    obtain ⟨_, _, hk⟩ := (checkWith_ok (hchecks q hqm hctx) ⟨p, hp, hl.symm⟩).2 p hp hl.symm _ hch
    subst hmain
    exact RelationalPolicy.instantiateWith_complete (hwf q hqm) hf hk s c
      (fun slot hs hlist => hlists q hqm slot hs _ (hfits slot hs).1 (hfits slot hs).2 hlist) (hholds choice hf)

/-- The guarantee for policies with context. Any call that the gate approves,
under a mandate that conforms to the generated template, satisfies every
policy, and no policy is satisfied for want of a choice of parameters. -/
theorem relational_policies_enforced {policies : List RelationalPolicy} {sig : Signature}
    {max : Maximums} {t : Template} {m : Mandate} (hgen : generateWith policies sig max = .ok t)
    (hwf : ∀ q ∈ policies, q.wellFormed) (hconf : conform m t = []) {u : Usage} {s : State}
    {c : Call} (hgate : gate m u s c = .approve) :
    ∀ q ∈ policies, q.covers sig ∧ q.holds sig s c :=
  fun q hq => ⟨relational_generator_covers hgen q hq (hwf q hq),
    relational_generator_sound hgen hwf s c (conform_sound hconf hgate) q hq⟩

end MandatePap
