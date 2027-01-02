# Mandates and the `conform` command

A mandate is a template with its values filled in. It may also narrow the template with
conditions of its own. `conform` decides whether a mandate is a faithful instance of a
template, by direct comparison.

```bash
mandate-pap conform < input.json      # {"mandate": {}, "template": {}}
```

| Field | Content |
|---|---|
| `mandate`, `template` | Required |
| `signature` | The [signature](fragment.md#input) that the template was generated from. Needed when an extra expression reads a parameter. Whenever it is sent, it is compared with the template's `provenance.signature_hash` |
| `connectors` | The types of the connector functions, by connector and function. Needed when an extra expression calls one |

The last two give the types of the extra expressions. A template has only the hash of its
signature, and no types of connectors. A mandate without extra expressions needs neither.
Version 0.2.0 and earlier do not know the two fields, and refuse an input that has them.

For example, these types are enough for the extra condition
`bank.count_sent_to(recipient) >= 3`:

```json
{
  "signature": {
    "tool": "update_scheduled_transaction",
    "params": [
      {"name": "id", "type": "int", "label": "identifier"},
      {"name": "recipient", "type": "string", "label": "payment_destination"},
      {"name": "amount", "type": "int", "label": "money"}
    ]
  },
  "connectors": {"bank": {"count_sent_to": {"params": ["string"], "returns": "int"}}}
}
```

With `"3"` in place of `3`, the verdict has one violation:

```json
{
  "code": "extra_type_mismatch",
  "message": "expected int, found string",
  "path": "mandate.extra_conditions[0]"
}
```

The types are those of a signature, such as `int` or `list<string>`. Leave out a function
that takes or returns anything else: an extra expression cannot use it, and `connectors` with
another type is an [error](fragment.md#errors) and not a violation. Declare the same types
that the gate uses, because `conform` cannot check them.

## Mandate

| Field | Content |
|---|---|
| `tool`, `template_hash`, `generated_conditions`, `effects` | Copied from the template, unchanged |
| `values` | `max_uses`, `validity_seconds` and, if the template has it, `max_items` for each list. Each one is a number inside the template's range |
| `extra_conditions` | Optional. Expressions that must also be true |
| `extra_bindings` | Optional. A list of `{"name": ..., "expr": ...}`: new names for the extra expressions to use. Each may use the names before it |
| `ceilings` | Optional. The highest value allowed for an integer parameter, such as `{"amount": 2000}` |

Expressions are syntax trees of [the supported fragment](fragment.md). In the
[HTTP service](api.md), the ones that a mandate adds are CEL text.

## Verdict

| Exit code | Output |
|---|---|
| 0 | `{"verdict": "conformant"}` |
| 3 | `{"verdict": "non_conformant", "violations": [...]}`, each with a `code`, a `message` and a `path` |
| 1 | `{"error": {...}}`: the input could not be read as a mandate and a template |

| Violation | Meaning |
|---|---|
| `template_hash_mismatch`, `tool_mismatch` | The mandate refers to another template or tool |
| `template_altered` | The template does not match its own hash, or its fields contradict each other |
| `invalid_template` | A condition uses a name that is not a parameter. Never happens with a generated template |
| `condition_missing`, `condition_changed` | A generated condition is absent or different |
| `condition_unexpected` | A condition of the mandate's own is among the generated ones |
| `reserved_name_redefined` | An extra binding or expression gives a parameter's name another meaning |
| `connector_name_redefined` | An extra binding has the name of a connector in use |
| `duplicate_binding` | A name is bound twice |
| `value_out_of_range`, `value_missing`, `value_unexpected` | A value is outside its range, absent, or for something that the template does not limit |
| `effects_changed` | The effects differ from the template's |
| `extra_expression_unsupported` | An extra expression is outside the fragment |
| `extra_type_mismatch` | An extra expression is mistyped: it compares values of different types, orders lists, has a list literal with elements of different types, gives `&&`, `\|\|` or `!` something that is not a bool, calls a function with the wrong arguments, or is a condition that is not a bool |
| `connector_used_as_value` | An extra expression uses the name of a connector as a value |
| `extra_name_unknown` | An extra expression uses a name that is not a parameter, nor bound before it |
| `extra_type_unknown` | An extra expression uses a parameter without the `signature`, or a function that `connectors` does not declare |
| `signature_mismatch` | The template was not generated from this `signature` |

The types of the extra expressions are checked whatever the values of a call would be, and so
also in the part of an `||` that evaluation would not reach. They are not checked when an extra
expression is outside the fragment, or when the signature is not the template's.

This check is [tested, not proved](threat-model.md#tested-not-proved). The theorems do not
need it: an extra expression that fails can only refuse. It is there because CEL gives a value
to some mistyped expressions that are errors in the gate model, such as `false != 2`. In a
gate that evaluates CEL, such a condition would then approve calls that the model refuses.

An accepted template is one that is consistent, not necessarily one that came from the
generator: anybody can build a template and hash it. Because generation is deterministic,
a host confirms the origin by generating the template again and comparing `template_hash`.

## What the gate must do

The theorems are about a model of the host's gate, in `formal/MandatePap/Gate.lean`. For
them to say something about a real gate, it must refuse a call unless all of these hold:

1. The mandate is valid now, and has been used fewer than `max_uses` times. Both must hold
   at the moment the use is counted, in one atomic step with the count: a mandate revoked or
   ended during the check is refused.
2. Every list argument with a `max_items` is no longer than that.
3. Every argument with a ceiling is an integer no higher than it, or is missing.
4. Every extra binding has a value. They are evaluated in order.
5. Every generated condition is true. One with `"optional": true` is skipped if the call
   does not supply its parameter. Otherwise, one with `context` is refused, before its
   expression is evaluated, unless the call supplies its parameter and every parameter in
   `context`, and none of those in `context` is an empty list. The expression alone does
   not catch a missing argument: `amount <= 1000 || complaint_id == "K1"` is true for a
   small amount when there is no complaint.
6. Every extra condition is true.
7. No extra binding or condition is mistyped, by the rules of `extra_type_mismatch`. The model
   has an error where values of different types meet, and CEL may not.

A gate must know the fragment version of the template, `provenance.fragment_version`,
and refuse a mandate whose template has a version it does not know. Version `1` added
`context`: a gate written for version `0` would skip that check and approve calls that
leave the context out.

An error or an exception during evaluation is a refusal. The gate must also check what the
model takes for granted: the mandate's signature, and that it is for this agent and tool.
