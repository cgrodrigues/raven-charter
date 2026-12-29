-- SPDX-License-Identifier: Apache-2.0
import MandatePap

/-!
The refund scenario: what the policies over several arguments mean, with a call
that meets each one and a call that does not. These examples test the
definition `RelationalPolicy.holds`, not a generator. Amounts are in cents.
-/

namespace Examples.Refund
open MandatePap

def customerIsOwner : RelationalPolicy where
  id := "refund-customer-is-owner"
  appliesTo := "credit_amount"
  var := "a"
  context := [("c", "customer"), ("k", "complaint")]
  require := .cmp .eq (.var "c") (.call "crm" "complaint_owner" [.var "k"])

def withinDisputed : RelationalPolicy where
  id := "refund-within-disputed"
  appliesTo := "credit_amount"
  var := "a"
  context := [("k", "complaint")]
  require := .cmp .le (.var "a")
    (.call "billing" "disputed_amount" [.call "crm" "complaint_owner" [.var "k"], .var "k"])

def fullAmount : RelationalPolicy where
  id := "refund-full-amount"
  appliesTo := "credit_amount"
  var := "a"
  context := [("k", "complaint")]
  require := .cmp .eq (.var "a") (.call "crm" "claimed_amount" [.var "k"])

def complaintId : Param := { name := "complaint_id", type := .scalar .string, label := "complaint" }
def amount : Param := { name := "amount", type := .scalar .int, label := "credit_amount" }
def customerId : Param := { name := "customer_id", type := .scalar .string, label := "customer" }

def grantCredit : Signature where
  tool := "grant_credit"
  params := [complaintId, amount, customerId]

/-- Ana claims 15.00 on K1, all of it in dispute. Rui claims 20.00 on K2, with
only 8.00 still in dispute. -/
def records : State
  | "crm", "complaint_owner", [.scalar (.str k)] =>
    if k = "K1" then .ok (.scalar (.str "ana"))
    else if k = "K2" then .ok (.scalar (.str "rui")) else .error
  | "crm", "claimed_amount", [.scalar (.str k)] =>
    if k = "K1" then .ok (.scalar (.int 1500))
    else if k = "K2" then .ok (.scalar (.int 2000)) else .error
  | "billing", "disputed_amount", [.scalar (.str c), .scalar (.str k)] =>
    if c = "ana" ∧ k = "K1" then .ok (.scalar (.int 1500))
    else if c = "rui" ∧ k = "K2" then .ok (.scalar (.int 800)) else .error
  | _, _, _ => .error

def credit (k : String) (a : Int) (c : String) : Call :=
  ((Env.empty.set "complaint_id" (.scalar (.str k))).set "amount" (.scalar (.int a))).set
    "customer_id" (.scalar (.str c))

/-! In `grant_credit` each label has one parameter, so one choice fits. -/

def chosen : String → Param
  | "a" => amount
  | "k" => complaintId
  | _ => customerId

theorem only_choice {q : RelationalPolicy} {choice : String → Param}
    (hq : ∀ slot ∈ q.slots, slot ∈ [("a", "credit_amount"), ("c", "customer"), ("k", "complaint")])
    (h : q.fits grantCredit choice) : ∀ slot ∈ q.slots, choice slot.1 = chosen slot.1 := by
  intro slot hs
  obtain ⟨hm, hl⟩ := h slot hs
  have := hq slot hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  simp only [grantCredit, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases this with rfl | rfl | rfl <;> rcases hm with e | e | e <;>
    simp_all [chosen, amount, complaintId, customerId]

/-- For a call of `grant_credit`, a policy with context comes down to one check. -/
theorem holds_iff {q : RelationalPolicy} {c : Call} (hc : q.context ≠ [])
    (hq : ∀ slot ∈ q.slots, slot ∈ [("a", "credit_amount"), ("c", "customer"), ("k", "complaint")]) :
    q.holds grantCredit records c ↔
      (∀ slot ∈ q.slots, (c (chosen slot.1).name).isSome) ∧
      eval records (q.env chosen c) q.require = .bool true := by
  have fits : q.fits grantCredit chosen := by
    intro slot hs
    have := hq slot hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl <;> simp [chosen, grantCredit, amount, complaintId, customerId]
  rw [RelationalPolicy.holds_plain hc (by unfold Signature.plain; decide)]
  simp only [MandatePap.isTrue]
  refine ⟨fun h => h chosen fits, fun h choice hf => ?_⟩
  have same := only_choice hq hf
  have henv : q.env choice c = q.env chosen c := by
    funext x
    unfold RelationalPolicy.env
    split
    · next hx =>
      obtain ⟨slot, hs, rfl⟩ := List.mem_map.mp hx
      rw [same slot hs]
    · rfl
  exact ⟨fun slot hs => same slot hs ▸ h.1 slot hs, henv ▸ h.2⟩

/-! A complaint by its owner, by someone else, and one that does not exist. -/

example : customerIsOwner.holds grantCredit records (credit "K1" 1500 "ana") :=
  (holds_iff (by decide) (by decide)).mpr (by decide)
example : ¬ customerIsOwner.holds grantCredit records (credit "K1" 1500 "rui") :=
  fun h => absurd ((holds_iff (by decide) (by decide)).mp h) (by decide)
example : ¬ customerIsOwner.holds grantCredit records (credit "K9" 1500 "ana") :=
  fun h => absurd ((holds_iff (by decide) (by decide)).mp h) (by decide)

/-! An amount within what is in dispute, and one above it. -/

example : withinDisputed.holds grantCredit records (credit "K2" 800 "rui") :=
  (holds_iff (by decide) (by decide)).mpr (by decide)
example : ¬ withinDisputed.holds grantCredit records (credit "K2" 2000 "rui") :=
  fun h => absurd ((holds_iff (by decide) (by decide)).mp h) (by decide)

/-! The whole claim, and a part of it. -/

example : fullAmount.holds grantCredit records (credit "K1" 1500 "ana") :=
  (holds_iff (by decide) (by decide)).mpr (by decide)
example : ¬ fullAmount.holds grantCredit records (credit "K2" 800 "rui") :=
  fun h => absurd ((holds_iff (by decide) (by decide)).mp h) (by decide)

/-! Leaving the complaint out does not free the amount, although the expression
alone is true. -/

def smallOrKnown : RelationalPolicy where
  id := "small-or-known"
  appliesTo := "credit_amount"
  var := "a"
  context := [("k", "complaint")]
  require := .or (.cmp .le (.var "a") (.lit (.scalar (.int 1000))))
    (.cmp .eq (.var "k") (.lit (.scalar (.str "K1"))))

def withoutComplaint : Call := Env.empty.set "amount" (.scalar (.int 500))

example : eval records (smallOrKnown.env chosen withoutComplaint) smallOrKnown.require =
    .bool true := by decide
example : ¬ smallOrKnown.holds grantCredit records withoutComplaint :=
  fun h => absurd ((holds_iff (by decide) (by decide)).mp h) (by decide)

/-! With two complaints, the policy must hold for both. The first one passing
is not enough. -/

def secondComplaint : Param := { name := "other_id", type := .scalar .string, label := "complaint" }

def grantCreditTwice : Signature where
  tool := "grant_credit_twice"
  params := [complaintId, secondComplaint, amount]

example : ¬ fullAmount.holds grantCreditTwice records
    ((credit "K1" 1500 "ana").set "other_id" (.scalar (.str "K2"))) := by
  intro h
  have hc : fullAmount.context ≠ [] := by decide
  rw [RelationalPolicy.holds_plain hc (by unfold Signature.plain; decide)] at h
  simp only [MandatePap.isTrue] at h
  refine absurd (h (fun x => if x = "a" then amount else secondComplaint) ?_).2 (by decide)
  intro slot hs
  simp only [RelationalPolicy.slots, fullAmount, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> simp [grantCreditTwice, amount, secondComplaint]

/-! A tool with a complaint and no amount does not activate the policy. A tool
with an amount and no complaint is not covered, so generation must fail: the
policy would hold of any call. -/

def closeComplaint : Signature where
  tool := "close_complaint"
  params := [complaintId, { name := "resolution", type := .scalar .string, label := "neutral" }]

def grantBonus : Signature where
  tool := "grant_bonus"
  params := [amount]

example : fullAmount.wellFormed ∧ customerIsOwner.wellFormed ∧ withinDisputed.wellFormed := by
  unfold RelationalPolicy.wellFormed; decide
example : fullAmount.covers grantCredit := by
  rw [RelationalPolicy.covers_iff (by unfold RelationalPolicy.wellFormed; decide)]
  simp [fullAmount, grantCredit, amount, complaintId, customerId]
example : fullAmount.covers closeComplaint := by
  simp [RelationalPolicy.covers, fullAmount, closeComplaint, complaintId]
example : ¬ fullAmount.covers grantBonus := by
  rw [RelationalPolicy.covers_iff (by unfold RelationalPolicy.wellFormed; decide)]
  simp [fullAmount, grantBonus, amount]
example (c : Call) : fullAmount.holds grantBonus records c := by
  have hc : fullAmount.context ≠ [] := by decide
  simp only [RelationalPolicy.holds, hc, ite_false]
  intro choice hf
  obtain ⟨hm, hl⟩ := hf ("k", "complaint") (by decide)
  simp only [grantBonus, List.mem_cons, List.not_mem_nil, or_false] at hm
  simp [hm, amount] at hl

/-! One name with two labels. The tool has both labels, but no parameter has
both, so no choice fits and the policy would hold of any call. It is not
covered, and it is not well formed. -/

def nameUsedTwice : RelationalPolicy where
  id := "name-used-twice"
  appliesTo := "credit_amount"
  var := "a"
  context := [("a", "complaint")]
  require := .lit (.scalar (.bool false))

theorem nothing_fits (choice : String → Param) : ¬ nameUsedTwice.fits grantCredit choice := by
  intro hf
  have h₁ := (hf ("a", "credit_amount") (by decide)).2
  have h₂ := (hf ("a", "complaint") (by decide)).2
  simp [h₁] at h₂

example (c : Call) : nameUsedTwice.holds grantCredit records c := by
  have hc : nameUsedTwice.context ≠ [] := by decide
  simp only [RelationalPolicy.holds, hc, ite_false]
  exact fun choice hf => absurd hf (nothing_fits choice)
example : ¬ nameUsedTwice.covers grantCredit := fun h =>
  (h ⟨amount, by simp [grantCredit], rfl⟩).elim nothing_fits
example : ¬ nameUsedTwice.wellFormed := by
  unfold RelationalPolicy.wellFormed; decide

end Examples.Refund
