# The guarantee

The goal: when a tool is registered, its mandate template is generated from the company
policies and the semantic types of the tool parameters, and any call approved under a
mandate that conforms to that template satisfies every applicable policy in force.

It is built from these statements, in `formal/MandatePap/Theorems.lean`:

| Theorem | Statement | Status |
|---|---|---|
| `generator_sound` | If the conditions of a generated template hold for a call, every policy that applies to a parameter of the tool holds for that call. | Proved |
| `add_preserves` | If a template's conditions and some extra conditions all hold for a call, the template's conditions hold. | Proved |
| `generator_complete` | If a call supplies the required arguments and satisfies every applicable policy, the conditions of the template hold for it. | Proved |
| `conform_sound` | If a mandate conforms to a template and the gate model approves a call under it, the template's conditions hold for that call. | Not started |

Until `conform_sound` is proved, the guarantee stops at the template: it says nothing yet
about mandates.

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
- `add_preserves` is immediate, because extra conditions are only ever combined by
  conjunction. The work of keeping to that rule falls to the conformance check.
- The proofs rest on one lemma, `eval_rename`: putting the parameter's name in place of
  the policy's variable does not change the value of the expression, even when names clash.
- The theorems are about syntax trees. Printing a condition as CEL text, and reading it
  back in the host, is outside the proof.

What the theorems assume is listed in the [threat model](threat-model.md).
