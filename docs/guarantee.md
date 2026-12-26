# The guarantee

> **Status: target.** Nothing on this page is proved yet.

When a tool is registered, its mandate template is generated from the company
policies and the semantic types of the tool parameters. The goal is a theorem,
proved once in Lean, that any call approved under a mandate that conforms to
that template satisfies every applicable policy in force.

It is built from three statements:

| Theorem | Statement |
|---|---|
| `generator_sound` | If the conditions of a generated template hold for a call, every policy that applies to the tool holds for that call. |
| `add_preserves` | Adding extra conditions to a template, without redefining a reserved name, never makes it more permissive. |
| `conform_sound` | If a mandate conforms to a template and the gate model approves a call under it, the template's conditions hold for that call. |

On a list parameter, a policy holds when it holds for every element. On an
optional parameter, a policy applies only when the call supplies the argument.

What the theorems assume is listed in the [threat model](threat-model.md).
