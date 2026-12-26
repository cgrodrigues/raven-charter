-- SPDX-License-Identifier: Apache-2.0
import MandatePap.Conform
import MandatePap.Eval
import MandatePap.Gate

/-! The value of an expression depends only on the names it uses. -/

namespace MandatePap

mutual
theorem eval_closed (s : State) {names : List String} {env₁ env₂ : Env}
    (hA : ∀ x ∈ names, env₁ x = env₂ x) :
    (e : Expr) → e.closed names = true → eval s env₁ e = eval s env₂ e
  | .lit _, _ => by simp [eval]
  | .var x, h => by
    simp only [Expr.closed, List.contains_iff_mem] at h
    simp [eval, hA x h]
  | .call _ _ args, h => by
    simp only [Expr.closed] at h
    simp [eval, evalArgs_closed s hA args h]
  | .cmp _ a b, h => by
    simp only [Expr.closed, Bool.and_eq_true] at h
    simp [eval, eval_closed s hA a h.1, eval_closed s hA b h.2]
  | .and a b, h => by
    simp only [Expr.closed, Bool.and_eq_true] at h
    simp [eval, eval_closed s hA a h.1, eval_closed s hA b h.2]
  | .or a b, h => by
    simp only [Expr.closed, Bool.and_eq_true] at h
    simp [eval, eval_closed s hA a h.1, eval_closed s hA b h.2]
  | .not a, h => by
    simp only [Expr.closed] at h
    simp [eval, eval_closed s hA a h]
  | .all xs x body, h => by
    simp only [Expr.closed, Bool.and_eq_true] at h
    have hb := fun v : Scalar =>
      eval_closed s (names := x :: names) (env₁ := env₁.set x (.scalar v))
        (env₂ := env₂.set x (.scalar v)) (by
          intro z hz
          by_cases hzx : z = x
          · simp [Env.set, hzx]
          · simp [Env.set, hzx, hA z ((List.mem_cons.mp hz).resolve_left hzx)]) body h.2
    simp only [eval, eval_closed s hA xs h.1, hb]

theorem evalArgs_closed (s : State) {names : List String} {env₁ env₂ : Env}
    (hA : ∀ x ∈ names, env₁ x = env₂ x) :
    (es : List Expr) → Expr.argsClosed names es = true → evalArgs s env₁ es = evalArgs s env₂ es
  | [], _ => by simp [evalArgs]
  | e :: es, h => by
    simp only [Expr.argsClosed, Bool.and_eq_true] at h
    simp [evalArgs, eval_closed s hA e h.1, evalArgs_closed s hA es h.2]
end

/-- Bindings only change the names they bind. -/
theorem bindAll_other {s : State} {env env' : Env} {bs : List (String × Expr)}
    (h : bindAll s env bs = some env') {x : String} (hx : x ∉ bs.map (·.1)) : env' x = env x := by
  induction bs generalizing env with
  | nil => simp only [bindAll, Option.some.injEq] at h; rw [h]
  | cons b bs ih =>
    obtain ⟨y, e⟩ := b
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    simp only [bindAll] at h
    split at h
    · rw [ih h hx.2]; simp [Env.set, hx.1]
    · cases h

end MandatePap
