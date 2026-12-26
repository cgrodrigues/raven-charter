-- SPDX-License-Identifier: Apache-2.0
import Lean.Data.Json
import MandatePap

/-!
Test tool, not part of the product: runs the reference gate on one case per
line, so that the tests can compare it with another implementation. A case has
a `mandate`, a `usage`, the arguments of the `call` and the `state`, a list of
connector calls with their results. Any other connector call is an error.
-/

open Lean MandatePap

def scalarOf (path : String) : Json → Result Scalar
  | .str s => pure (.str s)
  | .bool b => pure (.bool b)
  | j => .int <$> Decode.int64 path j

def valueOf (path : String) : Json → Result Value
  | .arr xs => .list <$> xs.toList.mapM (scalarOf path)
  | j => .scalar <$> scalarOf path j

def stateOf (j : Json) : Result State := do
  let entries ← Decode.list "state" (j := j) fun path e => do
    let fs ← Decode.fields path ["ns", "fn", "args", "result"] e
    let get := fun k => Decode.required path k fs
    return (← Decode.string path (← get "ns"), ← Decode.string path (← get "fn"),
      ← Decode.list path valueOf (← get "args"), ← valueOf path (← get "result"))
  return fun ns fn args =>
    match entries.find? fun (n, f, a, _) => n == ns && f == fn && a == args with
    | some (_, _, _, v) => .ok v
    | none => .error

def run (input : Json) : Result String := do
  let fs ← Decode.fields "" ["mandate", "usage", "call", "state"] input
  let (m, violations) ← Mandate.decode "mandate" (← Decode.required "" "mandate" fs)
  unless violations.isEmpty do fail "bad_case" "the mandate has unsupported parts" "mandate"
  let usage ← Decode.fields "usage" ["used", "age"] (← Decode.required "" "usage" fs)
  let u : Usage := {
    used := ← Decode.int64 "usage" (← Decode.required "usage" "used" usage)
    age := ← Decode.int64 "usage" (← Decode.required "usage" "age" usage) }
  let .obj args ← Decode.required "" "call" fs | Decode.malformed "expected an object" "call"
  let args ← args.toList.mapM fun (k, v) => do return (k, ← valueOf "call" v)
  let s ← stateOf (← Decode.required "" "state" fs)
  return match gate m u s (fun x => args.lookup x) with
    | .approve => "approve"
    | .refuse reason => reason

partial def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let rec loop : IO UInt32 := do
    let line ← stdin.getLine
    if line.isEmpty then return 0
    match (Json.parse line).mapError (fun e => (⟨"invalid_json", e, ""⟩ : Error)) >>= run with
    | .ok decision => IO.println decision; loop
    | .error e => IO.eprintln (repr e); return 1
  loop
