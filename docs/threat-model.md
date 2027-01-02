# Threat model

The component generates mandate templates and checks mandates against them. It
does not enforce anything when a tool is called: the gate of the host system does.

## Proved in Lean

- The generator never produces a template more permissive than the policies.
- Adding extra conditions to a mandate preserves the guarantee.
- A mandate accepted by the conformance check inherits the guarantee of its template.

## Assumed, not proved

- Parameter labels are complete and correct. A misspelt label matches no policy, so
  its parameter is left unchecked.
- The CEL policies say what the company means.
- The CEL parser, the CEL text that the generator prints, and the JSON reader and writer
  are correct.
- The host gate behaves like the gate model in Lean.
  [What the gate must do](conform.md#what-the-gate-must-do) lists the rules.
- The template came from the generator, with the policies in force. The host can confirm it
  by generating the template again.
- Connectors return the true state of the systems of record.
- The facts that connectors return still hold when the use is counted. The gate reads them
  before, and not again.
- Connectors return values of their declared types, and the host checks this.
  `cel-python` accepts some mistyped expressions that the Lean model treats as
  errors, such as `x > 0 || 3`.
- The HTTP service passes everything but CEL text through unchanged, and turns that text into
  the right syntax tree. The tests compare it with the official CEL suite, and check that it
  reads what the generator prints as the same tree.
- Omitting an optional argument is harmless: the tool does not replace it with a
  value that a policy would have refused.

## Not covered

- Rules nobody wrote.
- Cumulative limits across mandates or over time.
- Delegation between agents.
- Whether a tool does what it declares.
