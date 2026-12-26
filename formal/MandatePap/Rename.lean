-- SPDX-License-Identifier: Apache-2.0
import MandatePap.Eval
import MandatePap.Generate

/-! Renaming the variables of a policy does not change its value. -/

namespace MandatePap

/-! ### Fresh names -/

private theorem foldl_max_ge (l : List String) (n : Nat) :
    n ≤ l.foldl (fun n s => max n s.length) n ∧
      ∀ s ∈ l, s.length ≤ l.foldl (fun n s => max n s.length) n := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    have h := ih (max n a.length)
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨by omega, by omega, h.2⟩

theorem fresh_not_mem (avoid : List String) (base : String) : fresh avoid base ∉ avoid := by
  unfold fresh
  dsimp only
  cases h : List.find? (!avoid.contains ·)
      (base :: (List.range avoid.length).map fun i => s!"{base}_{i + 1}") with
  | some y =>
    have := List.find?_some h
    simpa using this
  | none =>
    intro hm
    have := (foldl_max_ge avoid 0).2 _ hm
    simp only [Option.getD_none, String.length_append, String.length_ofList,
      List.length_replicate] at this
    omega

/-! ### Except -/

theorem bind_ok {x : Result α} {f : α → Result β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem forM_ok {l : List α} {f : α → Result Unit} (h : l.forM f = .ok ()) :
    ∀ a ∈ l, f a = .ok () := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.forM_eq_forM, List.forM_cons] at h
    obtain ⟨_, h₁, h₂⟩ := bind_ok h
    intro b hb
    cases hb with
    | head => exact h₁
    | tail _ hb => exact ih h₂ b hb

/-! ### The renaming lemma -/

/-- What a renaming makes of a variable. -/
def renamed (ren : List (String × String)) (x : String) : String := (ren.lookup x).getD x

/-- The two environments agree on the variables of the context, up to the
renaming, and every new name is one to avoid. -/
def Agree (ctx : List (String × Kind)) (avoid : List String) (ren : List (String × String))
    (env₁ env₂ : Env) : Prop :=
  ∀ x, (ctx.lookup x).isSome → env₁ x = env₂ (renamed ren x) ∧ renamed ren x ∈ avoid

theorem Agree.bind {ctx avoid ren env₁ env₂} (h : Agree ctx avoid ren env₁ env₂)
    (x : String) (k : Kind) (v : Value) :
    Agree ((x, k) :: ctx) (fresh avoid x :: avoid) ((x, fresh avoid x) :: ren)
      (env₁.set x v) (env₂.set (fresh avoid x) v) := by
  intro z hz
  by_cases hzx : z = x
  · subst hzx
    simp [renamed, Env.set, List.lookup]
  · have hb : (z == x) = false := by simp [hzx]
    simp only [List.lookup, hb] at hz
    obtain ⟨h₁, h₂⟩ := h z hz
    have hne : renamed ren z ≠ fresh avoid x := fun e => fresh_not_mem avoid x (e ▸ h₂)
    have hr : renamed ((x, fresh avoid x) :: ren) z = renamed ren z := by
      simp [renamed, List.lookup, hb]
    rw [hr]
    exact ⟨by simp [Env.set, hzx, hne, h₁], List.mem_cons_of_mem _ h₂⟩

mutual
/-- A well-typed expression has the same value after renaming. -/
theorem eval_rename (s : State) (path : String) {ctx avoid ren env₁ env₂}
    (hA : Agree ctx avoid ren env₁ env₂) :
    (e : Expr) → {k : Kind} → inferKind path ctx e = .ok k →
      eval s env₂ (e.rename avoid ren) = eval s env₁ e
  | .lit v, _, _ => by simp [Expr.rename, eval]
  | .var x, _, h => by
    have hx : (ctx.lookup x).isSome := by
      unfold inferKind at h
      cases hl : ctx.lookup x with
      | some _ => rfl
      | none => simp [hl, fail] at h
    simp only [Expr.rename, eval]
    rw [(hA x hx).1]; rfl
  | .call ns fn args, _, h => by
    unfold inferKind at h
    obtain ⟨_, h, _⟩ := bind_ok h
    simp only [Expr.rename, eval, evalArgs_rename s path hA args h]
  | .cmp op a b, _, h => by
    unfold inferKind at h
    obtain ⟨_, ha, h⟩ := bind_ok h
    obtain ⟨_, hb, _⟩ := bind_ok h
    simp only [Expr.rename, eval, eval_rename s path hA a ha, eval_rename s path hA b hb]
  | .and a b, _, h => by
    unfold inferKind at h
    obtain ⟨_, ha, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, hb, _⟩ := bind_ok h
    simp only [Expr.rename, eval, eval_rename s path hA a ha, eval_rename s path hA b hb]
  | .or a b, _, h => by
    unfold inferKind at h
    obtain ⟨_, ha, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, hb, _⟩ := bind_ok h
    simp only [Expr.rename, eval, eval_rename s path hA a ha, eval_rename s path hA b hb]
  | .not a, _, h => by
    unfold inferKind at h
    obtain ⟨_, ha, _⟩ := bind_ok h
    simp only [Expr.rename, eval, eval_rename s path hA a ha]
  | .all xs x body, _, h => by
    unfold inferKind at h
    obtain ⟨_, hxs, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, hbody, _⟩ := bind_ok h
    simp only [Expr.rename, eval, eval_rename s path hA xs hxs]
    have hb := fun v : Scalar =>
      eval_rename s path (hA.bind x _ (.scalar v)) body hbody
    simp only [hb]

theorem evalArgs_rename (s : State) (path : String) {ctx avoid ren env₁ env₂}
    (hA : Agree ctx avoid ren env₁ env₂) :
    (es : List Expr) → checkArgs path ctx es = .ok () →
      evalArgs s env₂ (Expr.renameArgs avoid ren es) = evalArgs s env₁ es
  | [], _ => by simp [Expr.renameArgs, evalArgs]
  | e :: es, h => by
    unfold checkArgs at h
    obtain ⟨_, he, hes⟩ := bind_ok h
    simp only [Expr.renameArgs, evalArgs, eval_rename s path hA e he,
      evalArgs_rename s path hA es hes]
end

end MandatePap
