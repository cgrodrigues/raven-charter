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

/-! ### Policies with context -/

/-- The parameters of the tool with a label. -/
def labelled (sig : Signature) (label : String) : List Param :=
  sig.params.filter (·.label == label)

/-- Every way of giving each variable a parameter with its label. -/
def assignments (sig : Signature) : List (String × String) → List (List (String × Param))
  | [] => [[]]
  | (x, label) :: rest =>
    (labelled sig label).flatMap fun p => (assignments sig rest).map ((x, p) :: ·)

/-- How each variable is written in the condition: the name of its parameter,
or a new name bound to each element if the parameter is a list. The result has
the names bound, the renaming, and each list with the name bound to it, the
outermost first. -/
def bindLists (avoid : List String) :
    List (String × Param) → List String × List (String × String) × List (String × String)
  | [] => ([], [], [])
  | (x, p) :: rest =>
    if p.type.isList then
      let r := fresh avoid "r"
      let b := bindLists (r :: avoid) rest
      (r :: b.1, (x, r) :: b.2.1, (p.name, r) :: b.2.2)
    else
      let b := bindLists avoid rest
      (b.1, (x, p.name) :: b.2.1, b.2.2)

/-- `e` for every element of each list, the first list outermost. -/
def nest (lists : List (String × String)) (e : Expr) : Expr :=
  lists.foldr (fun (list, r) e => .all (.var list) r e) e

/-- A policy with context as a condition, for one parameter that activates it
and one choice of parameters for its context. A list is lifted over its
elements, so two lists give every pair.

The lists of the context are outermost and the activating one is innermost.
The gate refuses an empty list in the context, so every `all` is reached and
an argument that should be a list and is not gives an error. With the
activating list outermost, an empty one would hide such an argument. -/
def instantiateWith (reserved : List String) (q : RelationalPolicy) (p : Param)
    (context : List (String × Param)) : Condition :=
  let avoid := reserved ++ q.require.namespaces
  let b := bindLists avoid (context ++ [(q.var, p)])
  { policy := q.id, param := p.name, optional := p.optional
    expr := nest b.2.2 (q.require.rename (b.1 ++ avoid) b.2.1)
    context := context.map (·.2.name) }

/-- The conditions of a policy with context, for one parameter that activates it. -/
def conditionsWith (reserved : List String) (sig : Signature) (q : RelationalPolicy)
    (p : Param) : List Condition :=
  (assignments sig q.context).map (instantiateWith reserved q p)

/-- What the type check knows of each variable: the type of its parameter, or
of an element if the parameter is a list. -/
def kindsOf (chosen : List (String × Param)) : List (String × Kind) :=
  chosen.map fun (x, p) => match p.type with
    | .scalar t | .list t => (x, Kind.scalar t)

/-- Type check of a policy for one choice of parameters. -/
def checkChoice (path : String) (q : RelationalPolicy) (chosen : List (String × Param)) :
    Result Unit :=
  let check : Result Unit := do
    let kind ← inferKind path (kindsOf chosen) q.require
    if (Kind.scalar .bool).compatible kind then pure ()
    else fail "type_mismatch" s!"expected bool, found {kind.describe}" path
  match check with
  | .ok () => pure ()
  | .error e =>
    let names := ", ".intercalate (chosen.map fun (_, p) => s!"'{p.name}' ({p.type.name})")
    throw { e with message := s!"policy '{q.id}' on parameters {names}: {e.message}" }

/-- No parameter has the name of a connector that the policy calls. -/
def checkClash (reserved : List String) (q : RelationalPolicy) : Result Unit :=
  match q.require.namespaces.find? reserved.contains with
  | some ns =>
    fail "name_clash" s!"parameter '{ns}' has the name of a connector that policy '{q.id}' calls"
      "signature.params"
  | none => pure ()

/-- Check a policy with context against the tool. A tool without the label that
the policy applies to does not activate it, and nothing is asked. -/
def checkWith (reserved : List String) (sig : Signature) (q : RelationalPolicy) :
    Result Unit :=
  if (labelled sig q.appliesTo).isEmpty then pure () else do
    q.context.forM fun (_, label) =>
      if (labelled sig label).isEmpty then
        fail "incomplete_policy"
          s!"policy '{q.id}' applies to tool '{sig.tool}', which has no parameter labelled '{label}'"
          "signature.params"
      else pure ()
    checkClash reserved q
    sig.params.zipIdx.forM fun (p, i) =>
      if p.label == q.appliesTo then
        (assignments sig q.context).forM fun context =>
          checkChoice s!"signature.params[{i}]" q ((q.var, p) :: context)
      else pure ()

/-- Generate a template from policies that may have context.

Without any such policy, this is `generate`, which the theorems are about. The
conditions of the policies with context come after the others. The theorems
about them are in `RelationalTheorems`. -/
def generateWith (policies : List RelationalPolicy) (sig : Signature) (maximums : Maximums) :
    Result Template := do
  let t ← generate ((policies.filter (·.context.isEmpty)).map (·.toPolicy)) sig maximums
  let withContext := RelationalPolicy.sort (policies.filter (!·.context.isEmpty))
  if withContext.isEmpty then pure t else do
    let reserved := sig.params.map (·.name)
    withContext.forM (checkWith reserved sig)
    let active := withContext.filter fun q => !(labelled sig q.appliesTo).isEmpty
    let reads := fun (p : Param) => active.any fun q => q.slots.any (·.2 == p.label)
    pure { t with
      conditions := t.conditions ++ sig.params.flatMap fun p =>
        (withContext.filter (·.appliesTo == p.label)).flatMap (conditionsWith reserved sig · p)
      boundedLists := t.boundedLists ++ (sig.params.filter fun p =>
        p.type.isList && reads p && !t.boundedLists.contains p.name).map (·.name)
      policySetHash := Canonical.digest
        (Json.arr ((RelationalPolicy.sort policies).map RelationalPolicy.toJson).toArray) }

/-- Policies without context give the template that `generate` gives. -/
theorem generateWith_plain {policies : List RelationalPolicy}
    (h : ∀ q ∈ policies, q.context = []) (sig : Signature) (maximums : Maximums) :
    generateWith policies sig maximums = generate (policies.map (·.toPolicy)) sig maximums := by
  have all : policies.filter (·.context.isEmpty) = policies :=
    List.filter_eq_self.mpr fun q hq => by simp [h q hq]
  have none : policies.filter (!·.context.isEmpty) = [] :=
    List.filter_eq_nil_iff.mpr fun q hq => by simp [h q hq]
  simp only [generateWith, all, none, RelationalPolicy.sort, List.mergeSort_nil, List.isEmpty_nil,
    ite_true]
  cases generate (policies.map (·.toPolicy)) sig maximums <;> rfl

/-- The `generate` command, from its JSON input to its JSON output. -/
def generateJson (input : Json) : Result Json := do
  let fs ← Decode.fields "" ["policies", "signature", "maximums"] input
  let policies ← decodePolicies "policies" (← Decode.required "" "policies" fs)
  let sig ← Signature.decode "signature" (← Decode.required "" "signature" fs)
  let maximums ← Maximums.decode "maximums" (← Decode.required "" "maximums" fs)
  return (← generateWith policies sig maximums).toJson

end MandatePap
