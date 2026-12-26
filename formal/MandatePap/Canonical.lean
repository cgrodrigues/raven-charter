-- SPDX-License-Identifier: Apache-2.0
import Lean.Data.Json
import MandatePap.Sha256

/-!
Canonical JSON: keys sorted by code point, no insignificant whitespace, UTF-8
without escaping anything JSON does not require. Python's
`json.dumps(v, sort_keys=True, separators=(",", ":"), ensure_ascii=False)`
gives the same bytes.
-/

namespace MandatePap.Canonical
open Lean (Json)

private def escapeChar (c : Char) : String :=
  match c with
  | '"' => "\\\""
  | '\\' => "\\\\"
  | '\n' => "\\n"
  | '\r' => "\\r"
  | '\t' => "\\t"
  | '\x08' => "\\b"
  | '\x0c' => "\\f"
  | c =>
    if c.toNat < 0x20 then
      "\\u00" ++ String.ofList [Nat.digitChar (c.toNat / 16), Nat.digitChar (c.toNat % 16)]
    else c.toString

def quote (s : String) : String :=
  "\"" ++ s.foldl (fun acc c => acc ++ escapeChar c) "" ++ "\""

partial def render : Json → String
  | .null => "null"
  | .bool b => toString b
  | .num n => toString n
  | .str s => quote s
  | .arr xs => "[" ++ ",".intercalate (xs.toList.map render) ++ "]"
  -- `Json` keeps objects in a tree ordered by key.
  | .obj fields =>
    "{" ++ ",".intercalate (fields.toList.map fun (k, v) => quote k ++ ":" ++ render v) ++ "}"

def digest (j : Json) : String := "sha256:" ++ Sha256.hash (render j)

end MandatePap.Canonical
