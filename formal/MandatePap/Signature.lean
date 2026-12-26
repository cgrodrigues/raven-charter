-- SPDX-License-Identifier: Apache-2.0
import MandatePap.Decode

/-! The annotated signature of a tool. -/

namespace MandatePap
open Lean (Json)

inductive ScalarType where
  | int | bool | string
  deriving Repr, BEq, DecidableEq

inductive ParamType where
  | scalar (t : ScalarType)
  | list (t : ScalarType)
  deriving Repr, BEq, DecidableEq

structure Param where
  name : String
  type : ParamType
  label : String
  /-- The call may leave the argument out. Policies then apply only when it
  is supplied. -/
  optional : Bool := false
  deriving Repr, BEq

/-- What the host does after an approved call, such as consuming a key. The
component copies effects and does not interpret them. -/
abbrev Effect := List (String × String)

structure Signature where
  tool : String
  params : List Param
  effects : List Effect := []
  deriving Repr, BEq

def ScalarType.name : ScalarType → String
  | .int => "int" | .bool => "bool" | .string => "string"

def ParamType.name : ParamType → String
  | .scalar t => t.name
  | .list t => s!"list<{t.name}>"

def ParamType.isList : ParamType → Bool
  | .scalar _ => false
  | .list _ => true

def ParamType.all : List ParamType :=
  [ScalarType.int, .bool, .string].flatMap fun t => [.scalar t, .list t]

/-- Shapes that a tool may well have, but that this version does not support. -/
private def isUnsupportedShape (s : String) : Bool :=
  s.startsWith "list<" || s.startsWith "map<" ||
    ["list", "map", "object", "double", "bytes", "timestamp", "duration"].contains s

def ParamType.decode (path : String) (j : Json) : Result ParamType := do
  let s ← Decode.string path j
  match ParamType.all.find? (·.name == s) with
  | some t => pure t
  | none =>
    if isUnsupportedShape s then
      fail "unsupported_param_type" s!"type '{s}' is not supported yet" path
    else fail "unknown_param_type" s!"unknown type '{s}'" path

def Param.toJson (p : Param) : Json :=
  Json.mkObj <| [("name", Json.str p.name), ("type", p.type.name), ("label", p.label)]
    ++ if p.optional then [("optional", Json.bool true)] else []

def Param.decode (path : String) (j : Json) : Result Param := do
  let fs ← Decode.fields path ["name", "type", "label", "optional"] j
  let nameJson ← Decode.required path "name" fs
  let rawName ← Decode.string s!"{path}.name" nameJson
  if rawName.contains '.' || rawName.contains '[' then
    fail "unsupported_param_type" s!"field path '{rawName}' is not supported yet" s!"{path}.name"
  let name ← Decode.identifier s!"{path}.name" nameJson
  let type ← ParamType.decode s!"{path}.type" (← Decode.required path "type" fs)
  let label ← match fs.lookup "label" with
    | none | some .null | some (.str "") =>
      fail "unlabelled_parameter" s!"parameter '{name}' has no label; use 'neutral' if no policy applies"
        s!"{path}.label"
    | some l => Decode.string s!"{path}.label" l
  let optional ← match fs.lookup "optional" with
    | none => pure false
    | some b => Decode.bool s!"{path}.optional" b
  return { name, type, label, optional }

def Effect.toJson (e : Effect) : Json := Json.mkObj (e.map fun (k, v) => (k, Json.str v))

def Effect.decode (path : String) : Json → Result Effect
  | .obj o => o.toList.mapM fun (k, v) => do return (k, ← Decode.string s!"{path}.{k}" v)
  | _ => Decode.malformed "expected an object" path

def Signature.toJson (s : Signature) : Json :=
  Json.mkObj [("tool", s.tool), ("params", Json.arr (s.params.map Param.toJson).toArray),
    ("effects", Json.arr (s.effects.map Effect.toJson).toArray)]

def Signature.decode (path : String) (j : Json) : Result Signature := do
  let fs ← Decode.fields path ["tool", "params", "effects"] j
  let tool ← Decode.string s!"{path}.tool" (← Decode.required path "tool" fs)
  if tool.isEmpty then Decode.malformed "empty tool name" s!"{path}.tool"
  let params ← Decode.list s!"{path}.params" Param.decode (← Decode.required path "params" fs)
  if let some name := Decode.firstDuplicate (params.map (·.name)) then
    fail "duplicate_parameter" s!"parameter '{name}' occurs more than once" s!"{path}.params"
  let effects ← match fs.lookup "effects" with
    | none => pure []
    | some e => Decode.list s!"{path}.effects" Effect.decode e
  return { tool, params, effects }

end MandatePap
