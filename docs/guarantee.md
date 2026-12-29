# The guarantee

When a tool is registered, its mandate template is generated from the company policies and
the semantic types of the tool parameters. A theorem, proved once in Lean, guarantees that
any call approved under a mandate that conforms to that template satisfies every applicable
policy in force.

That theorem is `policies_enforced`, in `formal/MandatePap/Theorems.lean`. "In force" means
the policies that the template was generated from: when they change, the template must be
generated again.

| Theorem | Statement |
|---|---|
| `policies_enforced` | If a template was generated from some policies, a mandate conforms to it, and the gate model approves a call under the mandate, every policy that applies to a parameter of the tool holds for that call. |
| `generator_sound` | If the conditions of a generated template hold for a call, every applicable policy holds for it. |
| `conform_sound` | If a mandate conforms to a template and the gate model approves a call under it, the template's conditions hold for that call. |
| `conform_limits` | Such a call is also within the tenant's maximums for uses, validity and list length. |
| `add_preserves` | If a template's conditions and some extra conditions all hold for a call, the template's conditions hold. |
| `generator_complete` | If a call supplies the required arguments and satisfies every applicable policy, the conditions of the template hold for it. |

## Policies with context

The theorems above are about policies without `with`. For those, the generator gives the
template it always gave: this is the theorem `generateWith_plain`.

[Policies with context](fragment.md#policies-with-context) have theorems of their own, in
`formal/MandatePap/RelationalTheorems.lean`. They are about `generateWith`, which takes
policies of both kinds.

| Theorem | Statement |
|---|---|
| `relational_policies_enforced` | If a template was generated from some well-formed policies, a mandate conforms to it, and the gate model approves a call under the mandate, every policy holds for that call, and every policy that the tool activates has a choice of parameters. |
| `relational_generator_covers` | If generation succeeds, every well-formed policy that the tool activates has a choice of parameters. Without this, a policy that fits no parameter would hold of every call. |
| `relational_generator_sound` | If the conditions of a generated template hold for a call, every policy holds for it. |
| `relational_generator_complete` | If a call supplies the required arguments, gives no empty list to a context parameter that is not a list, and satisfies every policy, the conditions of the template hold for it. |

What it means for such a policy to hold is the definition `RelationalPolicy.holds`, in
`formal/MandatePap/Relational.lean`, with examples in `formal/Examples/Refund.lean` and
`formal/Examples/Mail.lean`. The theorems are only as good as that definition, and nobody
outside the project has reviewed it yet.

- **Well-formed** means that the variables of a policy have different names and different
  labels. A policy read from JSON always is, because the decoder refuses any other.
- `relational_generator_sound` makes no assumption about the call. In particular, the
  arguments may have the wrong types.
- `relational_generator_complete` needs one assumption more than `generator_complete`. The
  gate takes an empty list in the context for a missing argument, without looking at the
  type of the parameter. So a call that gives `[]` to a context parameter that is not a
  list is refused, even if a connector accepts `[]`. Such a call does not fit the
  signature. The assumption is about the parameters that a policy can read as context,
  and no others.
- Completeness is not needed for safety. It shows that the template refuses no call that
  the policies allow and that meets these assumptions. Policies that contradict each
  other still refuse every call, as they should.
- The gate model evaluates `context` as [the gate must](conform.md#what-the-gate-must-do).
  A gate that ignores `context` is outside these theorems.

## What "a policy holds" means

This is the definition `Policy.holds`, and the theorems are only as good as it is.

- **A policy applies to a parameter** when its `applies_to` is the parameter's label.
- **Scalar parameter:** the policy's expression is true for the argument. An error is not
  true.
- **List parameter:** the expression is true for every element of the argument, and so
  holds for an empty list.
- **Missing argument:** the parameter is optional, or the expression is true without a
  value.

## Notes on the theorems

- `generator_sound` covers every state of the systems of record and every call, with
  arguments of any type. It needs only that generation succeeded.
- `generator_complete` is not needed for safety. It shows that the template refuses
  nothing that the policies allow, so `generator_sound` does not hold merely because the
  conditions refuse everything.
- `conform_sound` holds for any template, even one written by hand, and for any extra
  bindings and conditions. The conformance check makes sure that they cannot change the
  meaning of a generated condition.
- `add_preserves` is immediate, because extra conditions are only ever combined by
  conjunction. `conform_sound` shows that the conformance check keeps to that rule.
- `generator_sound` rests on one lemma, `eval_rename`: putting the parameter's name in place of
  the policy's variable does not change the value of the expression, even when names clash.
- The theorems are about syntax trees. Printing a condition as CEL text, and reading it
  back in the host, is outside the proof.

What the theorems assume is listed in the [threat model](threat-model.md).
