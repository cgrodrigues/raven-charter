-- SPDX-License-Identifier: Apache-2.0
import Lean
import MandatePap

/-!
Proof audit, run by CI with `lake env lean Audit.lean`.

Collects the axioms behind every declaration of the `MandatePap` modules and
fails on anything beyond Lean's three standard ones. `sorry` and `admit` show
up as `sorryAx`, and `native_decide` as an axiom of its own, so both fail.
-/

open Lean Elab Command

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

run_cmd do
  let header := (← getEnv).header
  let mut checked : Nat := 0
  let mut bad : Array String := #[]
  for (mod, data) in header.moduleNames.zip header.moduleData do
    unless (`MandatePap).isPrefixOf mod do continue
    for name in data.constNames do
      checked := checked + 1
      for ax in ← collectAxioms name do
        unless allowedAxioms.contains ax do bad := bad.push s!"  {name} uses {ax}"
  if checked == 0 then
    throwError "proof audit: no MandatePap declarations found"
  unless bad.isEmpty do
    throwError "proof audit: unexpected axioms\n{"\n".intercalate bad.toList}"
  logInfo m!"proof audit: {checked} declarations, no unexpected axioms"
