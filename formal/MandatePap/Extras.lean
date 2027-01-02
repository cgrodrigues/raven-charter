-- SPDX-License-Identifier: Apache-2.0
import MandatePap.Mandate
import MandatePap.Typing

/-!
Type check of what a mandate adds. Unlike the check of a policy, it guesses
nothing: a type that nobody declared is a violation. A mistyped expression is
an error in the gate model, and another gate may give it a value, so the
mandate would be narrower here than there.
-/

namespace MandatePap
open Lean (Json)

/-- What a connector function takes and returns, as the host declares it. -/
structure FnType where
  params : List ParamType
  returns : ParamType

/-- The functions of each connector. -/
abbrev Connectors := List (String × List (String × FnType))

private def decodeMap (path : String) (f : String → Json → Result α) :
    Json → Result (List (String × α))
  | .obj o => o.toList.mapM fun (k, v) => do return (k, ← f s!"{path}.{k}" v)
  | _ => Decode.malformed "expected an object" path

private def FnType.decode (path : String) (j : Json) : Result FnType := do
  let fs ← Decode.fields path ["params", "returns"] j
  return {
    params := ← Decode.list s!"{path}.params" ParamType.decode (← Decode.required path "params" fs)
    returns := ← ParamType.decode s!"{path}.returns" (← Decode.required path "returns" fs) }

def Connectors.decode (path : String) : Json → Result Connectors :=
  decodeMap path fun path => decodeMap path FnType.decode

def ParamType.kind : ParamType → Kind
  | .scalar t => .scalar t
  | .list t => .list (some t)

/-- What the names of an extra expression may stand for. -/
structure Scope where
  /-- The parameters of the tool, also if their types are not known. -/
  params : List String
  connectors : Connectors
  /-- Every connector: declared, or called somewhere in the mandate. -/
  connectorNames : List String

private def expectKind (path : String) (want got : Kind) : Result Unit :=
  if want.compatible got then pure ()
  else fail "extra_type_mismatch" s!"expected {want.describe}, found {got.describe}" path

private def boolean : Kind := .scalar .bool

mutual
/-- The type of an expression. Nothing has the type `any` but the elements of an
empty list literal, of which there are none, and a binding already reported. -/
def strictKind (scope : Scope) (path : String) (ctx : List (String × Kind)) : Expr → Result Kind
  | .lit (.scalar v) => pure (.scalar v.type)
  | .lit (.list []) => pure (.list none)
  | .lit (.list (v :: vs)) =>
    if vs.all (·.type == v.type) then pure (.list (some v.type))
    else fail "extra_type_mismatch" "list literal with elements of different types" path
  | .var x =>
    match ctx.lookup x with
    | some k => pure k
    | none =>
      if scope.params.contains x then
        fail "extra_type_unknown" s!"the type of '{x}' is not known without the signature" path
      else if scope.connectorNames.contains x then
        fail "connector_used_as_value" s!"'{x}' is a connector, and has no value" path
      else fail "extra_name_unknown" s!"'{x}' has no value here" path
  | .call ns fn args => do
    let kinds ← strictKinds scope path ctx args
    let some f := (scope.connectors.lookup ns).bind (·.lookup fn)
      | fail "extra_type_unknown" s!"the types of '{ns}.{fn}' are not declared" path
    unless kinds.length == f.params.length do
      fail "extra_type_mismatch" s!"'{ns}.{fn}' takes {f.params.length} argument(s)" path
    for (want, got) in f.params.zip kinds do expectKind path want.kind got
    pure f.returns.kind
  | .cmp op a b => do
    let ka ← strictKind scope path ctx a
    let kb ← strictKind scope path ctx b
    expectKind path ka kb
    match op, ka, kb with
    | .eq, _, _ | .ne, _, _ => pure boolean
    | _, .list _, _ | _, _, .list _ => fail "extra_type_mismatch" "lists have no order" path
    | _, _, _ => pure boolean
  | .and a b | .or a b => do
    expectKind path boolean (← strictKind scope path ctx a)
    expectKind path boolean (← strictKind scope path ctx b)
    pure boolean
  | .not a => do
    expectKind path boolean (← strictKind scope path ctx a)
    pure boolean
  | .all xs x body => do
    let k ← strictKind scope path ctx xs
    expectKind path (.list none) k
    let element := match k with
      | .list (some t) => .scalar t
      | _ => .any
    expectKind path boolean (← strictKind scope path ((x, element) :: ctx) body)
    pure boolean

def strictKinds (scope : Scope) (path : String) (ctx : List (String × Kind)) :
    List Expr → Result (List Kind)
  | [] => pure []
  | e :: es => do return (← strictKind scope path ctx e) :: (← strictKinds scope path ctx es)
end

private def Error.violation (e : Error) : Violation :=
  { code := e.code, message := e.message, path := e.path }

/-- The extra expressions that are mistyped, or whose types are not known. -/
def checkExtraTypes (m : Mandate) (t : Template) (signature : Option Signature)
    (connectors : Connectors) : List Violation := Id.run do
  let exprs := t.conditions.map (·.expr) ++ m.extraBindings.map (·.2) ++ m.extraConditions
  let scope : Scope := {
    params := t.reservedNames, connectors
    connectorNames := connectors.map (·.1) ++ exprs.flatMap Expr.namespaces }
  let mut ctx := (signature.map (·.params)).getD [] |>.map fun p => (p.name, p.type.kind)
  let mut found := []
  for ((name, e), i) in m.extraBindings.zipIdx do
    match strictKind scope s!"mandate.extra_bindings[{i}].expr" ctx e with
    | .ok k => ctx := (name, k) :: ctx
    | .error e =>
      found := found ++ [e.violation]
      -- One mistake is reported once, and not again where the name is used.
      ctx := (name, .any) :: ctx
  for (e, i) in m.extraConditions.zipIdx do
    let path := s!"mandate.extra_conditions[{i}]"
    if let .error e := strictKind scope path ctx e >>= expectKind path boolean then
      found := found ++ [e.violation]
  return found

end MandatePap
