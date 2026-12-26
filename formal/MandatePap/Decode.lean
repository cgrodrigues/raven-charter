-- SPDX-License-Identifier: Apache-2.0
import Lean.Data.Json

/-! Errors and strict JSON decoding. Anything unexpected is an error. -/

namespace MandatePap
open Lean (Json)

structure Error where
  code : String
  message : String
  path : String := ""
  deriving Repr, BEq, DecidableEq

abbrev Result := Except Error

def Error.toJson (e : Error) : Json :=
  Json.mkObj [("error", Json.mkObj [
    ("code", e.code), ("message", e.message), ("path", e.path)])]

def fail (code message path : String) : Result α := .error { code, message, path }

namespace Decode

def malformed (message path : String) : Result α := fail "invalid_input" message path

def string (path : String) : Json → Result String
  | .str s => pure s
  | _ => malformed "expected a string" path

def bool (path : String) : Json → Result Bool
  | .bool b => pure b
  | _ => malformed "expected a boolean" path

/-- An integer in CEL's 64-bit range, written without a fraction or exponent. -/
def int64 (path : String) (j : Json) : Result Int :=
  match j with
  | .num ⟨n, 0⟩ =>
    if -(2 ^ 63) ≤ n ∧ n < 2 ^ 63 then pure n else malformed "integer outside the 64-bit range" path
  | _ => malformed "expected an integer" path

def array (path : String) : Json → Result (List Json)
  | .arr xs => pure xs.toList
  | _ => malformed "expected a list" path

/-- Decode every element of a list, giving each its own path. -/
def list (path : String) (f : String → Json → Result α) (j : Json) : Result (List α) := do
  (← array path j).zipIdx.mapM fun (x, i) => f s!"{path}[{i}]" x

/-- The fields of an object that may only have the given keys. -/
def fields (path : String) (allowed : List String) : Json → Result (List (String × Json))
  | .obj o => do
    for (k, _) in o.toList do
      unless allowed.contains k do malformed s!"unexpected field '{k}'" path
    pure o.toList
  | _ => malformed "expected an object" path

def required (path key : String) (fs : List (String × Json)) : Result Json :=
  match fs.lookup key with
  | some j => pure j
  | none => malformed s!"missing field '{key}'" path

private def reservedWords : List String :=
  ["true", "false", "null", "in", "as", "break", "const", "continue", "else", "for", "function",
   "if", "import", "let", "loop", "package", "namespace", "return", "var", "void", "while"]

def isIdentifier (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs =>
    let start := fun c => ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '_'
    start c && cs.all (fun c => start c || ('0' ≤ c && c ≤ '9')) && !reservedWords.contains s

def identifier (path : String) (j : Json) : Result String := do
  let s ← string path j
  if isIdentifier s then pure s else fail "invalid_name" s!"'{s}' is not a CEL identifier" path

/-- The first value that occurs twice. -/
def firstDuplicate : List String → Option String
  | [] => none
  | x :: xs => if xs.contains x then some x else firstDuplicate xs

end Decode
end MandatePap
