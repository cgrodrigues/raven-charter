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
       mandate-pap generate < input.json"

/-- Run a command on the JSON in standard input. The result, or an error
object, goes to standard output. -/
def runJson (command : Json → Result Json) : IO UInt32 := do
  let result ← try
      let text ← (← IO.getStdin).readToEnd
      pure <| match Json.parse text with
        | .ok input => command input
        | .error e => fail "invalid_json" e ""
    catch e => pure (fail "invalid_json" (toString e) "")
  match result with
  | .ok output =>
    IO.println (Canonical.render output)
    return 0
  | .error e =>
    IO.println (Canonical.render e.toJson)
    return 1

def main (args : List String) : IO UInt32 := do
  match args with
  | ["info"] =>
    IO.println (Canonical.render info)
    return 0
  | ["generate"] => runJson generateJson
  | _ =>
    IO.eprintln usage
    return 2
