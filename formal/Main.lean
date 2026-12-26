-- SPDX-License-Identifier: Apache-2.0
import Lean.Data.Json
import MandatePap

open Lean MandatePap

def info : Json :=
  Json.mkObj [
    ("generator_version", generatorVersion),
    ("fragment_version", fragmentVersion)
  ]

def usage : String := "usage: mandate-pap info
       mandate-pap generate < input.json
       mandate-pap conform < input.json"

/-- Run a command on the JSON in standard input. The result, or an error
object with exit code 1, goes to standard output. -/
def runJson (command : Json → Result (Json × UInt32)) : IO UInt32 := do
  let result ← try
      let text ← (← IO.getStdin).readToEnd
      pure <| match Json.parse text with
        | .ok input => command input
        | .error e => fail "invalid_json" e ""
    catch e => pure (fail "invalid_json" (toString e) "")
  let (output, code) := match result with
    | .ok r => r
    | .error e => (e.toJson, 1)
  IO.println (Canonical.render output)
  return code

/-- A mandate that does not conform has its own exit code, so that a script
cannot take it for success. -/
def conformCommand (input : Json) : Result (Json × UInt32) := do
  let violations ← conformJson input
  return (verdictJson violations, if violations.isEmpty then 0 else 3)

def main (args : List String) : IO UInt32 := do
  match args with
  | ["info"] =>
    IO.println (Canonical.render info)
    return 0
  | ["generate"] => runJson fun input => return (← generateJson input, 0)
  | ["conform"] => runJson conformCommand
  | _ =>
    IO.eprintln usage
    return 2
