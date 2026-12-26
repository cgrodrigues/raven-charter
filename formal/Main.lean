-- SPDX-License-Identifier: Apache-2.0
import Lean.Data.Json
import MandatePap

open Lean MandatePap

def info : Json :=
  Json.mkObj [
    ("generator_version", generatorVersion),
    ("fragment_version", fragmentVersion)
  ]

def main (args : List String) : IO UInt32 := do
  match args with
  | ["info"] =>
    IO.println info.compress
    return 0
  | _ =>
    IO.eprintln "usage: mandate-pap info"
    return 2
