-- SPDX-License-Identifier: Apache-2.0
import MandatePap.Expr
import MandatePap.Signature

/-!
Type check of a policy against the type of a parameter. The result type of a
connector call is not known here, so a call fits anywhere and a wrong type
shows up as an error at evaluation.
-/

namespace MandatePap

/-- What is known about the type of an expression. -/
inductive Kind where
  | any
  | scalar (t : ScalarType)
  /-- A list, with its element type if known. -/
  | list (t : Option ScalarType)
  deriving Repr, BEq, DecidableEq

def Kind.describe : Kind → String
  | .any => "any"
  | .scalar t => t.name
  | .list (some t) => s!"list<{t.name}>"
  | .list none => "list"

def Kind.compatible : Kind → Kind → Bool
  | .any, _ | _, .any => true
  | .scalar a, .scalar b => a == b
  | .list a, .list b => a.isNone || b.isNone || a == b
  | _, _ => false

def Scalar.type : Scalar → ScalarType
  | .int _ => .int | .bool _ => .bool | .str _ => .string

private def expect (path : String) (want got : Kind) : Result Unit :=
  if want.compatible got then pure ()
  else fail "type_mismatch" s!"expected {want.describe}, found {got.describe}" path

mutual
def inferKind (path : String) (ctx : List (String × Kind)) : Expr → Result Kind
  | .lit (.scalar v) => pure (.scalar v.type)
  | .lit (.list []) => pure (.list none)
  | .lit (.list (v :: vs)) =>
    if vs.all (·.type == v.type) then pure (.list (some v.type))
    else fail "type_mismatch" "list literal with elements of different types" path
  | .var x =>
    match ctx.lookup x with
    | some k => pure k
    | none => fail "unbound_variable" s!"unknown variable '{x}'" path
  | .call _ _ args => do
    checkArgs path ctx args
    pure .any
  | .cmp op a b => do
    let ka ← inferKind path ctx a
    let kb ← inferKind path ctx b
    expect path ka kb
    match op, ka, kb with
    | .eq, _, _ | .ne, _, _ => pure ()
    | _, .list _, _ | _, _, .list _ => fail "type_mismatch" "lists have no order" path
    | _, _, _ => pure ()
    pure (.scalar .bool)
  | .and a b | .or a b => do
    expect path (.scalar .bool) (← inferKind path ctx a)
    expect path (.scalar .bool) (← inferKind path ctx b)
    pure (.scalar .bool)
  | .not a => do
    expect path (.scalar .bool) (← inferKind path ctx a)
    pure (.scalar .bool)
  | .all xs x body => do
    let k ← inferKind path ctx xs
    expect path (.list none) k
    let element := match k with
      | .list (some t) => .scalar t
      | _ => .any
    expect path (.scalar .bool) (← inferKind path ((x, element) :: ctx) body)
    pure (.scalar .bool)

def checkArgs (path : String) (ctx : List (String × Kind)) : List Expr → Result Unit
  | [] => pure ()
  | e :: es => do
    let _ ← inferKind path ctx e
    checkArgs path ctx es
end

/-- Check that `e` is a condition over one variable of the given type. -/
def checkCondition (path x : String) (t : ScalarType) (e : Expr) : Result Unit := do
  expect path (.scalar .bool) (← inferKind path [(x, .scalar t)] e)

end MandatePap
