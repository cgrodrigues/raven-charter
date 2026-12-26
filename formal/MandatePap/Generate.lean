-- SPDX-License-Identifier: Apache-2.0
import MandatePap.Policy
import MandatePap.Template
import MandatePap.Typing

/-! From policies and a tool signature to a mandate template. -/

namespace MandatePap
open Lean (Json)

/-! ### Names -/

/-- A name that is not in `avoid`: `base` if possible, then `base_1`, `base_2`
and so on. The last resort is longer than every name in `avoid`. -/
def fresh (avoid : List String) (base : String) : String :=
  let candidates := base :: (List.range avoid.length).map fun i => s!"{base}_{i + 1}"
  let longest := avoid.foldl (fun n s => max n s.length) 0
  (candidates.find? (!avoid.contains ·)).getD (base ++ String.ofList (List.replicate (longest + 1) '_'))

mutual
/-- Rename free variables by `ren`. A bound variable whose name is in `avoid`
is renamed too, so that it cannot capture a parameter. -/
def Expr.rename (avoid : List String) (ren : List (String × String)) : Expr → Expr
  | .lit v => .lit v
  | .var x => .var ((ren.lookup x).getD x)
  | .call ns fn args => .call ns fn (Expr.renameArgs avoid ren args)
  | .cmp op a b => .cmp op (a.rename avoid ren) (b.rename avoid ren)
  | .and a b => .and (a.rename avoid ren) (b.rename avoid ren)
  | .or a b => .or (a.rename avoid ren) (b.rename avoid ren)
  | .not a => .not (a.rename avoid ren)
  | .all xs x body =>
    let y := fresh avoid x
    .all (xs.rename avoid ren) y (body.rename (y :: avoid) ((x, y) :: ren))

def Expr.renameArgs (avoid : List String) (ren : List (String × String)) : List Expr → List Expr
  | [] => []
  | e :: es => e.rename avoid ren :: Expr.renameArgs avoid ren es
end

mutual
/-- The connector namespaces an expression calls. -/
def Expr.namespaces : Expr → List String
  | .lit _ | .var _ => []
  | .call ns _ args => ns :: Expr.argsNamespaces args
  | .cmp _ a b | .and a b | .or a b => a.namespaces ++ b.namespaces
  | .not a => a.namespaces
  | .all xs _ body => xs.namespaces ++ body.namespaces

def Expr.argsNamespaces : List Expr → List String
  | [] => []
  | e :: es => e.namespaces ++ Expr.argsNamespaces es
end

/-! ### Contradictory bounds -/

/-- The integers from `lo` to `hi`, both included. -/
structure Interval where
  lo : Int := -(2 ^ 63)
  hi : Int := 2 ^ 63 - 1

def Interval.inter (a b : Interval) : Interval := ⟨max a.lo b.lo, min a.hi b.hi⟩

/-- The bounds that `x op n` puts on `x`. -/
def CmpOp.interval (op : CmpOp) (n : Int) : Interval :=
  match op with
  | .eq => ⟨n, n⟩
  | .lt => { hi := n - 1 }
  | .le => { hi := n }
  | .gt => { lo := n + 1 }
  | .ge => { lo := n }
  | .ne => {}

/-- `a op b` read from right to left. -/
def CmpOp.flip : CmpOp → CmpOp
  | .lt => .gt | .le => .ge | .gt => .lt | .ge => .le | op => op

/-- The numeric bounds that `e` puts on `x`, from its top-level conjunction. -/
def Expr.bounds (x : String) : Expr → Interval
  | .and a b => (a.bounds x).inter (b.bounds x)
  | .cmp op (.var y) (.lit (.scalar (.int n))) => if y == x then op.interval n else {}
  | .cmp op (.lit (.scalar (.int n))) (.var y) => if y == x then op.flip.interval n else {}
  | _ => {}

/-! ### Generation -/

/-- The policies that apply to a parameter, in order of id. -/
def applicable (policies : List Policy) (p : Param) : List Policy :=
  sortPolicies (policies.filter (·.appliesTo == p.label))

/-- A policy as a condition on a parameter. On a list, the policy is lifted
over the elements. -/
def instantiate (reserved : List String) (p : Param) (q : Policy) : Condition :=
  let avoid := reserved ++ q.require.namespaces
  let expr := match p.type with
    | .scalar _ => q.require.rename avoid [(q.var, p.name)]
    | .list _ =>
      let r := fresh avoid "r"
      .all (.var p.name) r (q.require.rename (r :: avoid) [(q.var, r)])
  { policy := q.id, param := p.name, optional := p.optional, expr }

/-- Check one policy against the parameter it applies to. -/
def checkPolicy (path : String) (reserved : List String) (p : Param) (q : Policy) :
    Result Unit := do
  let element := match p.type with
    | .scalar t | .list t => t
  if let some ns := q.require.namespaces.find? reserved.contains then
    fail "name_clash" s!"parameter '{ns}' has the name of a connector that policy '{q.id}' calls" path
  match checkCondition path q.var element q.require with
  | .ok () => pure ()
  | .error e => throw { e with
      message := s!"policy '{q.id}' on parameter '{p.name}' ({p.type.name}): {e.message}" }

def checkParam (path : String) (reserved : List String) (p : Param) (qs : List Policy) :
    Result Unit := do
  qs.forM (checkPolicy path reserved p)
  let interval : Interval :=
    qs.foldl (fun (i : Interval) q => i.inter (q.require.bounds q.var)) {}
  if interval.hi < interval.lo then
    fail "contradictory_bounds"
      s!"no value of '{p.name}' satisfies the bounds of: {", ".intercalate (qs.map (·.id))}" path

def generate (policies : List Policy) (sig : Signature) (maximums : Maximums) :
    Result Template := do
  let reserved := sig.params.map (·.name)
  sig.params.zipIdx.forM fun (p, i) =>
    checkParam s!"signature.params[{i}]" reserved p (applicable policies p)
  return {
    tool := sig.tool
    reservedNames := reserved
    conditions := sig.params.flatMap fun p =>
      (applicable policies p).map (instantiate reserved p)
    maximums
    boundedLists := (sig.params.filter fun p =>
      p.type.isList && !(applicable policies p).isEmpty).map (·.name)
    effects := sig.effects
    policySetHash :=
      Canonical.digest (Json.arr ((sortPolicies policies).map Policy.toJson).toArray)
    signatureHash := Canonical.digest sig.toJson }

/-- The `generate` command, from its JSON input to its JSON output. -/
def generateJson (input : Json) : Result Json := do
  let fs ← Decode.fields "" ["policies", "signature", "maximums"] input
  let policies ← decodePolicies "policies" (← Decode.required "" "policies" fs)
  let sig ← Signature.decode "signature" (← Decode.required "" "signature" fs)
  let maximums ← Maximums.decode "maximums" (← Decode.required "" "maximums" fs)
  return (← generate policies sig maximums).toJson

end MandatePap
