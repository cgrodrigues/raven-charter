-- SPDX-License-Identifier: Apache-2.0
import MandatePap.Eval
import MandatePap.Generate

/-!
The theorems about generation. **Stated, not proved.** This file must not reach
`main` until every `sorry` is gone.
-/

namespace MandatePap

/-- The arguments a call supplies. -/
abbrev Call := Env

def isTrue (o : Outcome) : Prop := o = .bool true

/-- A policy holds for the value of a parameter: for the value itself, or for
every element if the parameter is a list. A missing argument is only allowed
if the parameter is optional. -/
def Policy.holds (q : Policy) (p : Param) (s : State) (c : Call) : Prop :=
  match c p.name with
  | none => p.optional = true
  | some v =>
    match p.type, v with
    | .scalar _, v => isTrue (eval s (Env.empty.set q.var v) q.require)
    | .list _, .list vs =>
      ∀ x ∈ vs, isTrue (eval s (Env.empty.set q.var (.scalar x)) q.require)
    | .list _, .scalar _ => False

def Condition.holds (k : Condition) (s : State) (c : Call) : Prop :=
  (k.optional = true ∧ c k.param = none) ∨ isTrue (eval s c k.expr)

def Template.conditionsHold (t : Template) (s : State) (c : Call) : Prop :=
  ∀ k ∈ t.conditions, k.holds s c

/-- If the conditions of a generated template hold for a call, every policy
that applies to a parameter of the tool holds for that call. -/
theorem generator_sound {policies : List Policy} {sig : Signature} {m : Maximums} {t : Template}
    (h : generate policies sig m = .ok t) (s : State) (c : Call)
    (hc : t.conditionsHold s c) :
    ∀ p ∈ sig.params, ∀ q ∈ applicable policies p, q.holds p s c := by
  sorry

/-- Extra conditions are a conjunction, next to the generated ones. -/
def Template.holdsWithExtra (t : Template) (extra : List Expr) (s : State) (c : Call) : Prop :=
  t.conditionsHold s c ∧ ∀ e ∈ extra, isTrue (eval s c e)

/-- Extra conditions never make a template more permissive. -/
theorem add_preserves (t : Template) (extra : List Expr) (s : State) (c : Call)
    (h : t.holdsWithExtra extra s c) : t.conditionsHold s c := by
  sorry

end MandatePap
