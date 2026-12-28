-- SPDX-License-Identifier: Apache-2.0
import MandatePap.Eval
import MandatePap.Mandate

/-!
Reference model of the host's gate. This component does not enforce anything:
the model says what the theorems assume of the gate that does.
-/

namespace MandatePap

/-- The arguments a call supplies. -/
abbrev Call := Env

/-- What the host knows about the use of a mandate when a call arrives. -/
structure Usage where
  /-- Calls already approved under the mandate. -/
  used : Int
  /-- Seconds since the mandate became valid. -/
  age : Int
  deriving Repr

inductive Decision where
  | approve
  | refuse (reason : String)
  deriving Repr, DecidableEq

/-- Add the values of the bindings to an environment, in order. -/
def bindAll (s : State) (env : Env) : List (String × Expr) → Option Env
  | [] => some env
  | (x, e) :: rest =>
    match eval s env e with
    | .ok v => bindAll s (env.set x v) rest
    | .error => none

def evalsToTrue (s : State) (env : Env) (e : Expr) : Bool :=
  decide (eval s env e = .bool true)

/-- The call has the argument, and it is not an empty list. -/
def supplied (c : Call) (x : String) : Bool :=
  match c x with
  | none | some (.list []) => false
  | some _ => true

/-- What a condition with context needs before its expression is evaluated: the
argument of its parameter and a supplied argument for each of the others.
Evaluation alone does not catch a missing one: `a <= 10 || k == 1` is true for
a small `a` when `k` is missing. -/
def Condition.ready (k : Condition) (c : Call) : Bool :=
  k.context.isEmpty || ((c k.param).isSome && k.context.all (supplied c))

/-- An optional argument that is missing passes. -/
def Condition.passes (k : Condition) (s : State) (c : Call) (env : Env) : Bool :=
  (k.optional && (c k.param).isNone) || (k.ready c && evalsToTrue s env k.expr)

def withinItems (c : Call) : String × Int → Bool
  | (p, n) =>
    match c p with
    | some (.list vs) => vs.length ≤ n
    | _ => true

/-- A ceiling applies to an integer. Any other value is refused. -/
def withinCeiling (c : Call) : String × Int → Bool
  | (p, n) =>
    match c p with
    | none => true
    | some (.scalar (.int v)) => v ≤ n
    | some _ => false

def gate (m : Mandate) (u : Usage) (s : State) (c : Call) : Decision :=
  if !(0 ≤ u.age && u.age < m.validitySeconds) then .refuse "not_valid_now"
  else if !(u.used < m.maxUses) then .refuse "max_uses_reached"
  else if !m.maxItems.all (withinItems c) then .refuse "too_many_items"
  else if !m.ceilings.all (withinCeiling c) then .refuse "ceiling_exceeded"
  else
    match bindAll s c m.extraBindings with
    | none => .refuse "binding_failed"
    | some env =>
      if !m.conditions.all (·.passes s c env) then .refuse "condition_failed"
      else if !m.extraConditions.all (evalsToTrue s env) then .refuse "extra_condition_failed"
      else .approve

end MandatePap
