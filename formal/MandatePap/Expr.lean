-- SPDX-License-Identifier: Apache-2.0
import MandatePap.Canonical
import MandatePap.Decode

/-! The supported CEL fragment: syntax tree, JSON form and CEL text. -/

namespace MandatePap
open Lean (Json)

inductive Scalar where
  | int (n : Int)
  | bool (b : Bool)
  | str (s : String)
  deriving Repr, DecidableEq

inductive Value where
  | scalar (v : Scalar)
  | list (vs : List Scalar)
  deriving Repr, DecidableEq

inductive CmpOp where
  | eq | ne | lt | le | gt | ge
  deriving Repr, DecidableEq

inductive Expr where
  | lit (v : Value)
  | var (name : String)
  /-- A connector call `ns.fn(args)`. -/
  | call (ns fn : String) (args : List Expr)
  | cmp (op : CmpOp) (a b : Expr)
  | and (a b : Expr)
  | or (a b : Expr)
  | not (a : Expr)
  /-- `xs.all(x, body)`. -/
  | all (xs : Expr) (x : String) (body : Expr)
  deriving Repr

/-! Lean does not derive decidable equality for a type nested in `List`. -/

mutual
def Expr.same : Expr → Expr → Bool
  | .lit v, .lit w => v == w
  | .var x, .var y => x == y
  | .call ns fn as, .call ns' fn' bs => ns == ns' && fn == fn' && Expr.sameArgs as bs
  | .cmp op a b, .cmp op' a' b' => op == op' && a.same a' && b.same b'
  | .and a b, .and a' b' => a.same a' && b.same b'
  | .or a b, .or a' b' => a.same a' && b.same b'
  | .not a, .not a' => a.same a'
  | .all xs x body, .all xs' x' body' => xs.same xs' && x == x' && body.same body'
  | _, _ => false

def Expr.sameArgs : List Expr → List Expr → Bool
  | [], [] => true
  | a :: as, b :: bs => a.same b && Expr.sameArgs as bs
  | _, _ => false
end

mutual
theorem Expr.same_iff : (a b : Expr) → (a.same b = true ↔ a = b)
  | .lit _, b => by cases b <;> simp [Expr.same]
  | .var _, b => by cases b <;> simp [Expr.same]
  | .call _ _ as, b => by cases b <;> simp [Expr.same, Expr.sameArgs_iff as, and_assoc]
  | .cmp _ x y, b => by cases b <;> simp [Expr.same, Expr.same_iff x, Expr.same_iff y, and_assoc]
  | .and x y, b => by cases b <;> simp [Expr.same, Expr.same_iff x, Expr.same_iff y]
  | .or x y, b => by cases b <;> simp [Expr.same, Expr.same_iff x, Expr.same_iff y]
  | .not x, b => by cases b <;> simp [Expr.same, Expr.same_iff x]
  | .all x _ y, b => by cases b <;> simp [Expr.same, Expr.same_iff x, Expr.same_iff y, and_assoc]

theorem Expr.sameArgs_iff : (as bs : List Expr) → (Expr.sameArgs as bs = true ↔ as = bs)
  | [], bs => by cases bs <;> simp [Expr.sameArgs]
  | a :: as, bs => by cases bs <;> simp [Expr.sameArgs, Expr.same_iff a, Expr.sameArgs_iff as]
end

instance : DecidableEq Expr := fun a b => decidable_of_iff _ (Expr.same_iff a b)

def CmpOp.symbol : CmpOp → String
  | .eq => "==" | .ne => "!=" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="

def CmpOp.ofSymbol? (s : String) : Option CmpOp :=
  [CmpOp.eq, .ne, .lt, .le, .gt, .ge].find? (·.symbol == s)

/-! ### Names -/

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

mutual
/-- The names that an expression binds with `all`. -/
def Expr.binders : Expr → List String
  | .lit _ | .var _ => []
  | .call _ _ args => Expr.argsBinders args
  | .cmp _ a b | .and a b | .or a b => a.binders ++ b.binders
  | .not a => a.binders
  | .all xs x body => x :: (xs.binders ++ body.binders)

def Expr.argsBinders : List Expr → List String
  | [] => []
  | e :: es => e.binders ++ Expr.argsBinders es
end

/-- A connector that an expression calls by the name of one of its own values.
`x.startsWith("a")` is a string function if `x` is a value, and those are
outside the fragment. -/
def Expr.methodCall? (values : List String) (e : Expr) : Option String :=
  e.namespaces.find? (values ++ e.binders).contains

/-! ### JSON -/

def Scalar.toJson : Scalar → Json
  | .int n => Json.mkObj [("int", n)]
  | .bool b => Json.mkObj [("bool", b)]
  | .str s => Json.mkObj [("string", s)]

mutual
def Expr.toJson : Expr → Json
  | .lit (.scalar v) => v.toJson
  | .lit (.list vs) => Json.mkObj [("list", Json.arr (vs.map Scalar.toJson).toArray)]
  | .var x => Json.mkObj [("var", x)]
  | .call ns fn args => Json.mkObj [("call", Json.mkObj [
      ("ns", ns), ("fn", fn), ("args", Json.arr (Expr.argsToJson args).toArray)])]
  | .cmp op a b => binary op.symbol a.toJson b.toJson
  | .and a b => binary "&&" a.toJson b.toJson
  | .or a b => binary "||" a.toJson b.toJson
  | .not a => Json.mkObj [("op", "!"), ("args", Json.arr #[a.toJson])]
  | .all xs x body => Json.mkObj [("all", Json.mkObj [
      ("in", xs.toJson), ("var", x), ("body", body.toJson)])]
where
  binary (op : String) (a b : Json) : Json := Json.mkObj [("op", op), ("args", Json.arr #[a, b])]

def Expr.argsToJson : List Expr → List Json
  | [] => []
  | e :: es => e.toJson :: Expr.argsToJson es
end

def Scalar.decode (path : String) (j : Json) : Result Scalar := do
  match ← Decode.fields path ["int", "bool", "string"] j with
  | [("int", v)] => .int <$> Decode.int64 s!"{path}.int" v
  | [("bool", v)] => .bool <$> Decode.bool s!"{path}.bool" v
  | [("string", v)] => .str <$> Decode.string s!"{path}.string" v
  | _ => Decode.malformed "expected one literal" path

/-- CEL macro names. `ns.all(x, y)` would read as the macro, not as a call. -/
def macroNames : List String := ["all", "exists", "exists_one", "map", "filter", "has"]

def maxDepth : Nat := 200

/-- Decode an expression at most `fuel` levels deep. -/
def Expr.decodeAux : Nat → String → Json → Result Expr
  | 0, path, _ => fail "expression_too_deep" s!"more than {maxDepth} nested levels" path
  | fuel + 1, path, j => do
    let .obj o := j | fail "unknown_node" "expected a syntax tree node, not CEL text" path
    match o.toList with
    | [("int", _)] | [("bool", _)] | [("string", _)] =>
      return .lit (.scalar (← Scalar.decode path j))
    | [("list", v)] => return .lit (.list (← Decode.list s!"{path}.list" Scalar.decode v))
    | [("var", v)] => return .var (← Decode.identifier s!"{path}.var" v)
    | [("call", v)] =>
      let path := s!"{path}.call"
      let fs ← Decode.fields path ["ns", "fn", "args"] v
      let ns ← Decode.identifier s!"{path}.ns" (← Decode.required path "ns" fs)
      let fn ← Decode.identifier s!"{path}.fn" (← Decode.required path "fn" fs)
      if macroNames.contains fn then
        fail "unknown_node" s!"'{fn}' is a CEL macro, not a connector function" s!"{path}.fn"
      let args ← Decode.list s!"{path}.args" (Expr.decodeAux fuel) (← Decode.required path "args" fs)
      return .call ns fn args
    | [("all", v)] =>
      let path := s!"{path}.all"
      let fs ← Decode.fields path ["in", "var", "body"] v
      let xs ← Expr.decodeAux fuel s!"{path}.in" (← Decode.required path "in" fs)
      let x ← Decode.identifier s!"{path}.var" (← Decode.required path "var" fs)
      let body ← Expr.decodeAux fuel s!"{path}.body" (← Decode.required path "body" fs)
      return .all xs x body
    | [("args", args), ("op", .str op)] =>
      let args ← Decode.list s!"{path}.args" (Expr.decodeAux fuel) args
      match op, args with
      | "!", [a] => return .not a
      | "&&", [a, b] => return .and a b
      | "||", [a, b] => return .or a b
      | op, [a, b] =>
        match CmpOp.ofSymbol? op with
        | some op => return .cmp op a b
        | none => fail "unknown_node" s!"unsupported operator '{op}'" path
      | op, _ => fail "unknown_node" s!"unsupported operator '{op}' or wrong number of operands" path
    | [("unsupported", .str what)] =>
      -- How the CEL reader reports a construct that has no node.
      fail "unknown_node" s!"{what} is outside the supported fragment" path
    | fs =>
      let keys := ", ".intercalate (fs.map (·.1))
      fail "unknown_node" s!"not a node of the supported fragment (fields: {keys})" path

def Expr.decode : String → Json → Result Expr := Expr.decodeAux maxDepth

/-! ### CEL text -/

private def celEscape (c : Char) : String :=
  match c with
  | '"' => "\\\""
  | '\\' => "\\\\"
  | '\n' => "\\n"
  | '\r' => "\\r"
  | '\t' => "\\t"
  | c =>
    if c.toNat < 0x20 || c.toNat == 0x7f then
      "\\u00" ++ String.ofList [Nat.digitChar (c.toNat / 16), Nat.digitChar (c.toNat % 16)]
    else c.toString

def Scalar.toCel : Scalar → String
  | .int n => toString n
  | .bool b => toString b
  | .str s => "\"" ++ s.foldl (fun acc c => acc ++ celEscape c) "" ++ "\""

private def paren (need : Bool) (s : String) : String := if need then s!"({s})" else s

mutual
/-- CEL text for a position that needs at least the given precedence:
0 `||`, 1 `&&`, 2 comparison, 3 `!`, 4 receiver of a method. -/
def Expr.toCelAt : Nat → Expr → String
  | _, .lit (.scalar v) => v.toCel
  | _, .lit (.list vs) => "[" ++ ", ".intercalate (vs.map Scalar.toCel) ++ "]"
  | _, .var x => x
  | _, .call ns fn args => s!"{ns}.{fn}({", ".intercalate (Expr.argsToCel args)})"
  | p, .or a b => paren (p > 0) s!"{a.toCelAt 0} || {b.toCelAt 1}"
  | p, .and a b => paren (p > 1) s!"{a.toCelAt 1} && {b.toCelAt 2}"
  | p, .cmp op a b => paren (p > 2) s!"{a.toCelAt 3} {op.symbol} {b.toCelAt 3}"
  | p, .not a => paren (p > 3) s!"!{a.toCelAt 3}"
  | _, .all xs x body => s!"{xs.toCelAt 4}.all({x}, {body.toCelAt 0})"

def Expr.argsToCel : List Expr → List String
  | [] => []
  | e :: es => e.toCelAt 0 :: Expr.argsToCel es
end

def Expr.toCel : Expr → String := Expr.toCelAt 0

end MandatePap
