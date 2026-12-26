-- SPDX-License-Identifier: Apache-2.0
import MandatePap.Expr

/-!
Semantics of the fragment. Evaluation gives a value or an error, and an error
is never treated as true.

Comparing values of different types is an error, as in `cel-python`. The CEL
specification gives `false` for `==` in that case, so the model is stricter.
-/

namespace MandatePap

inductive Outcome where
  | ok (v : Value)
  | error
  deriving Repr, BEq, DecidableEq

/-- The state of the systems of record, seen through the connectors. -/
abbrev State := (ns fn : String) → List Value → Outcome

abbrev Env := String → Option Value

def Env.empty : Env := fun _ => none

def Env.set (env : Env) (x : String) (v : Value) : Env :=
  fun y => if y = x then some v else env y

namespace Outcome

def bool (b : Bool) : Outcome := .ok (.scalar (.bool b))

/-- Conjunction: false wins over an error, on either side. -/
def and : Outcome → Outcome → Outcome
  | .ok (.scalar (.bool false)), _ => bool false
  | _, .ok (.scalar (.bool false)) => bool false
  | .ok (.scalar (.bool true)), .ok (.scalar (.bool true)) => bool true
  | _, _ => .error

/-- Disjunction: true wins over an error, on either side. -/
def or : Outcome → Outcome → Outcome
  | .ok (.scalar (.bool true)), _ => bool true
  | _, .ok (.scalar (.bool true)) => bool true
  | .ok (.scalar (.bool false)), .ok (.scalar (.bool false)) => bool false
  | _, _ => .error

def not : Outcome → Outcome
  | .ok (.scalar (.bool b)) => bool (!b)
  | _ => .error

/-- `all` over the outcomes of the body: false if any is false, otherwise an
error if any is an error, otherwise true. -/
def all (os : List Outcome) : Outcome := os.foldr and (bool true)

end Outcome

def Scalar.sameType : Scalar → Scalar → Bool
  | .int _, .int _ | .bool _, .bool _ | .str _, .str _ => true
  | _, _ => false

/-- Strict order within a type. False comes before true, strings are ordered
by code point. -/
def Scalar.lt : Scalar → Scalar → Bool
  | .int a, .int b => a < b
  | .bool a, .bool b => !a && b
  | .str a, .str b => a < b
  | _, _ => false

def compareValues (op : CmpOp) (a b : Value) : Outcome :=
  match a, b with
  | .scalar x, .scalar y =>
    if x.sameType y then
      .bool (match op with
        | .eq => x == y
        | .ne => x != y
        | .lt => x.lt y
        | .le => !y.lt x
        | .gt => y.lt x
        | .ge => !x.lt y)
    else .error
  | .list xs, .list ys =>
    if (xs.zip ys).all fun (x, y) => x.sameType y then
      match op with
      | .eq => .bool (xs == ys)
      | .ne => .bool (xs != ys)
      | _ => .error
    else .error
  | _, _ => .error

mutual
def eval (s : State) (env : Env) : Expr → Outcome
  | .lit v => .ok v
  | .var x =>
    match env x with
    | some v => .ok v
    | none => .error
  | .call ns fn args =>
    match evalArgs s env args with
    | some vs => s ns fn vs
    | none => .error
  | .cmp op a b =>
    match eval s env a, eval s env b with
    | .ok x, .ok y => compareValues op x y
    | _, _ => .error
  | .and a b => .and (eval s env a) (eval s env b)
  | .or a b => .or (eval s env a) (eval s env b)
  | .not a => .not (eval s env a)
  | .all xs x body =>
    match eval s env xs with
    | .ok (.list vs) => .all (vs.map fun v => eval s (env.set x (.scalar v)) body)
    | _ => .error

/-- The values of the arguments, or nothing if any of them is an error. -/
def evalArgs (s : State) (env : Env) : List Expr → Option (List Value)
  | [] => some []
  | e :: es =>
    match eval s env e, evalArgs s env es with
    | .ok v, some vs => some (v :: vs)
    | _, _ => none
end

end MandatePap
