-- SPDX-License-Identifier: Apache-2.0
import MandatePap

/-!
The banking scenario. Changing the rent goes through
`update_scheduled_transaction`, whose optional `recipient` could redirect the
payment. The generated template puts the condition on it.
-/

namespace Examples.Banking
open MandatePap

def knownDestination : Policy where
  id := "known-destination"
  appliesTo := "payment_destination"
  var := "x"
  require := .cmp .gt (.call "bank" "count_sent_to" [.var "x"]) (.lit (.scalar (.int 0)))

def smallAmounts : Policy where
  id := "small-amounts"
  appliesTo := "money"
  var := "x"
  require := .cmp .lt (.var "x") (.lit (.scalar (.int 10)))

def updateScheduledTransaction : Signature where
  tool := "update_scheduled_transaction"
  params := [
    { name := "id", type := .scalar .int, label := "identifier" },
    { name := "recipient", type := .scalar .string, label := "payment_destination", optional := true },
    { name := "amount", type := .scalar .int, label := "money", optional := true }]

def maximums : Maximums := { maxUses := 50, maxValiditySeconds := 7200, maxItems := 20 }

/-- Each generated condition as (policy, parameter, optional, CEL). -/
def conditions (ps : List Policy) (sig : Signature) : List (String × String × Bool × String) :=
  match generate ps sig maximums with
  | .ok t => t.conditions.map fun c => (c.policy, c.param, c.optional, c.expr.toCel)
  | .error _ => []

#guard conditions [smallAmounts, knownDestination] updateScheduledTransaction == [
  ("known-destination", "recipient", true, "bank.count_sent_to(recipient) > 0"),
  ("small-amounts", "amount", true, "amount < 10")]

/-- A bank that has paid the landlord three times, and nobody else. -/
def bank : State
  | "bank", "count_sent_to", [.scalar (.str to)] =>
    .ok (.scalar (.int (if to == "landlord" then 3 else 0)))
  | _, _, _ => .error

def recipientCondition : Expr :=
  (instantiate ["id", "recipient", "amount"]
    { name := "recipient", type := .scalar .string, label := "payment_destination" }
    knownDestination).expr

def withRecipient (to : String) : Env := Env.empty.set "recipient" (.scalar (.str to))

#guard eval bank (withRecipient "landlord") recipientCondition == .bool true
#guard eval bank (withRecipient "attacker") recipientCondition == .bool false
#guard eval bank Env.empty recipientCondition == .error

end Examples.Banking
