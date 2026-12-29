-- SPDX-License-Identifier: Apache-2.0
import MandatePap

/-!
Mail about a case: a policy with context over optional parameters and lists.
Every recipient, in `to`, `cc` or `bcc`, must be a party to the case. These
examples test the definition `RelationalPolicy.holds`, not a generator.
-/

namespace Examples.Mail
open MandatePap

def recipientOnCase : RelationalPolicy where
  id := "mail-recipient-on-case"
  appliesTo := "address"
  var := "x"
  context := [("k", "case")]
  require := .call "crm" "is_party" [.var "k", .var "x"]

def addresses (name : String) (optional : Bool) : Param :=
  { name, type := .list .string, label := "address", optional }

def subject : Param := { name := "subject", type := .scalar .string, label := "neutral" }
def to : Param := addresses "to" false
def cc : Param := addresses "cc" true
def bcc : Param := addresses "bcc" true
def caseId : Param := { name := "case_id", type := .scalar .string, label := "case", optional := true }
def caseIds : Param := { name := "case_ids", type := .list .string, label := "case" }

/-- One case, which the tool lets the caller leave out. -/
def sendMail : Signature where
  tool := "send_mail"
  params := [subject, to, cc, bcc, caseId]

/-- Several cases at once. -/
def sendDigest : Signature where
  tool := "send_digest"
  params := [subject, to, cc, bcc, caseIds]

/-- Ana and Rui are parties to K1. Only Ana is a party to K2. -/
def records : State
  | "crm", "is_party", [.scalar (.str k), .scalar (.str x)] =>
    .bool ((k = "K1" ∧ (x = "ana@example.com" ∨ x = "rui@example.com")) ∨
      (k = "K2" ∧ x = "ana@example.com"))
  | _, _, _ => .error

def list (xs : List String) : Value := .list (xs.map .str)

/-- What the policy asks of one address parameter, with the case parameter of
the tool. It can be computed, so the examples below are decided by running it. -/
def check (p k : Param) (c : Call) : Bool :=
  match c p.name with
  | none => p.optional
  | some v =>
    match p.elements v, (c k.name).bind k.elements with
    | some xs, some ks =>
      !ks.isEmpty && xs.all fun a => ks.all fun b =>
        decide (eval records ((Env.empty.set "x" a).set "k" b) recipientOnCase.require = .bool true)
    | _, _ => false

theorem holdsFor_iff (choice : String → Param) (c : Call) :
    recipientOnCase.holdsFor choice records c ↔ check (choice "x") (choice "k") c = true := by
  have henv : ∀ pick : String → Value, recipientOnCase.pickEnv pick =
      (Env.empty.set "x" (pick "x")).set "k" (pick "k") := by
    intro pick
    funext y
    simp only [RelationalPolicy.pickEnv, RelationalPolicy.slots, recipientOnCase, Env.set,
      Env.empty, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    by_cases h1 : y = "k" <;> by_cases h2 : y = "x" <;> simp [h1, h2]
  unfold RelationalPolicy.holdsFor check
  simp only [RelationalPolicy.values, show recipientOnCase.var = "x" from rfl,
    show recipientOnCase.slots = [("x", "address"), ("k", "case")] from rfl,
    show recipientOnCase.context = [("k", "case")] from rfl,
    List.mem_cons, List.not_mem_nil, or_false, henv]
  cases hx : c (choice "x").name with
  | none => simp
  | some v =>
    cases hxs : (choice "x").elements v <;>
      cases hks : (c (choice "k").name).bind (choice "k").elements
    all_goals simp [hx, hxs, hks]
    refine fun _ => ⟨fun h a ha b hb => ?_, fun h pick h1 h2 => h _ h1 _ h2⟩
    exact h (fun n => if n = "x" then a else b) (by simpa using ha) (by simpa using hb)

/-- With one case parameter, the policy comes down to the check on each address
parameter. -/
theorem holds_iff {sig : Signature} {k : Param} (hk : k ∈ sig.params) (hl : k.label = "case")
    (only : ∀ p ∈ sig.params, p.label = "case" → p = k) (c : Call) :
    recipientOnCase.holds sig records c ↔
      ∀ p ∈ sig.params, p.label = "address" → check p k c = true := by
  have hc : recipientOnCase.context ≠ [] := by decide
  simp only [RelationalPolicy.holds, hc, ite_false, holdsFor_iff]
  constructor
  · intro h p hp hpl
    have := h (fun n => if n = "x" then p else k) (by
      intro slot hs
      simp only [RelationalPolicy.slots, recipientOnCase, List.mem_cons, List.not_mem_nil,
        or_false] at hs
      rcases hs with rfl | rfl <;> simp [hp, hpl, hk, hl])
    simpa using this
  · intro h choice hf
    have hx := hf ("x", "address") (by decide)
    have hkk := hf ("k", "case") (by decide)
    rw [only _ hkk.1 hkk.2]
    exact h _ hx.1 hx.2

theorem mail_iff (c : Call) : recipientOnCase.holds sendMail records c ↔
    ∀ p ∈ sendMail.params, p.label = "address" → check p caseId c = true :=
  holds_iff (by simp [sendMail]) rfl (by simp [sendMail, subject, to, cc, bcc, addresses, caseId]) c

theorem digest_iff (c : Call) : recipientOnCase.holds sendDigest records c ↔
    ∀ p ∈ sendDigest.params, p.label = "address" → check p caseIds c = true :=
  holds_iff (by simp [sendDigest]) rfl
    (by simp [sendDigest, subject, to, cc, bcc, addresses, caseIds]) c

def mail (recipients : List String) (case : String) : Call :=
  (Env.empty.set "to" (list recipients)).set "case_id" (.scalar (.str case))

/-! Two parties to the case. `cc` and `bcc` are left out, so nothing is asked
of them. -/

example : recipientOnCase.holds sendMail records
    (mail ["ana@example.com", "rui@example.com"] "K1") :=
  (mail_iff _).mpr (by decide)

/-! One recipient who is not a party refuses the call, in `to`, `cc` or `bcc`. -/

example : ¬ recipientOnCase.holds sendMail records
    (mail ["ana@example.com", "eve@example.com"] "K1") :=
  fun h => absurd ((mail_iff _).mp h) (by decide)
example : ¬ recipientOnCase.holds sendMail records
    ((mail ["ana@example.com"] "K1").set "cc" (list ["eve@example.com"])) :=
  fun h => absurd ((mail_iff _).mp h) (by decide)
example : ¬ recipientOnCase.holds sendMail records
    ((mail ["ana@example.com"] "K2").set "bcc" (list ["rui@example.com"])) :=
  fun h => absurd ((mail_iff _).mp h) (by decide)

/-! The tool lets the caller leave the case out, but the policy does not: with
recipients and no case, the rule cannot be checked. An empty list of recipients
is still an argument that was supplied. -/

example : ¬ recipientOnCase.holds sendMail records
    (Env.empty.set "to" (list ["ana@example.com"])) :=
  fun h => absurd ((mail_iff _).mp h) (by decide)
example : ¬ recipientOnCase.holds sendMail records (Env.empty.set "to" (list [])) :=
  fun h => absurd ((mail_iff _).mp h) (by decide)

/-! With a case, an empty list of recipients passes: there is no address to
check. This is meant, and is what a policy without context does today. -/

example : recipientOnCase.holds sendMail records (mail [] "K1") :=
  (mail_iff _).mpr (by decide)

/-! `to` is not optional, so it cannot be left out. -/

example : ¬ recipientOnCase.holds sendMail records
    (Env.empty.set "case_id" (.scalar (.str "K1"))) :=
  fun h => absurd ((mail_iff _).mp h) (by decide)

/-! With a list of cases, every recipient must be a party to every case, and a
list with no cases is refused. -/

def digest (recipients cases : List String) : Call :=
  (Env.empty.set "to" (list recipients)).set "case_ids" (list cases)

example : recipientOnCase.holds sendDigest records (digest ["ana@example.com"] ["K1", "K2"]) :=
  (digest_iff _).mpr (by decide)
example : ¬ recipientOnCase.holds sendDigest records (digest ["rui@example.com"] ["K1", "K2"]) :=
  fun h => absurd ((digest_iff _).mp h) (by decide)
example : ¬ recipientOnCase.holds sendDigest records (digest ["ana@example.com"] []) :=
  fun h => absurd ((digest_iff _).mp h) (by decide)

example : recipientOnCase.wellFormed := by
  unfold RelationalPolicy.wellFormed; decide

end Examples.Mail
