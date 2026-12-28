# The supported CEL fragment and the `generate` command

Fragment version `0`.

## Expressions

The executable takes an expression as a syntax tree in JSON. Each node is an object:

| CEL | Node |
|---|---|
| `10` | `{"int": 10}` |
| `true` | `{"bool": true}` |
| `"abc"` | `{"string": "abc"}` |
| `[1, 2]` | `{"list": [{"int": 1}, {"int": 2}]}` |
| `x` | `{"var": "x"}` |
| `bank.count_sent_to(x)` | `{"call": {"ns": "bank", "fn": "count_sent_to", "args": [{"var": "x"}]}}` |
| `a < b` | `{"op": "<", "args": [a, b]}`, and the same for `== != <= > >= && \|\|` |
| `!a` | `{"op": "!", "args": [a]}` |
| `xs.all(y, body)` | `{"all": {"in": xs, "var": "y", "body": body}}` |

Integers have 64 bits. A list literal holds literals of one type. Everything else is
rejected, including arithmetic, string functions, maps, nested lists and the macros
`exists`, `exists_one`, `map`, `filter` and `has`. A function called on a value, such as
`x.startsWith("a")`, is a string function and not a connector call.

The [HTTP service](api.md) takes CEL text instead, and turns it into these trees.

## Semantics

Evaluation gives a value or an error, and an error never counts as true.

- A connector call gives whatever the system of record answers. It is an error if the
  connector fails or if an argument is an error.
- `&&` is false if either side is false, even if the other is an error. `||` is true if
  either side is true, even if the other is an error.
- `all` is false if the body is false for some element, otherwise an error if it is an
  error for some element, otherwise true. It is true on an empty list.
- Comparing values of different types is an error. The CEL specification gives `false`
  for `==` in that case.

## Input

```json
{"policies": [], "signature": {}, "maximums": {}}
```

- **Policy**: `id`, `applies_to` (a label), `var` and `require`. A policy is written for
  one value, `var`. With `with`, it may also read other arguments of the same call, as
  described [below](#policies-with-context).
- **Signature**: `tool`, `params` and, optionally, `effects`, which are copied to the
  template. A parameter has a `name`, a `type`, a `label` and, if the call may leave it
  out, `"optional": true`.
- **Types**: `int`, `bool`, `string` and `list<T>` of those. A label on a list applies to
  each element.
- **Label `neutral`**: no policy applies to the parameter.
- **Maximums**: `max_uses`, `max_validity_seconds` and `max_items`.

A label that no policy mentions is accepted and gives no condition, so a misspelt label
leaves its parameter unchecked. The host must check labels against its own list.

## Policies with context

Some rules relate several arguments of one call, such as "the amount credited is the amount
claimed in this complaint":

```json
{"id": "refund-full-amount", "applies_to": "credit_amount", "var": "a",
 "with": {"k": "complaint"},
 "require": {"op": "==", "args": [{"var": "a"},
   {"call": {"ns": "crm", "fn": "claimed_amount", "args": [{"var": "k"}]}}]}}
```

`with` gives each extra variable the label of the parameter it stands for.

- **Only `applies_to` activates the policy.** A tool with a `complaint` and no
  `credit_amount` is not affected.
- **The context is required.** If a tool has a `credit_amount` and no `complaint`,
  generation fails with `incomplete_policy`.
- **Several parameters with one label** give one condition for each combination, so none
  goes unchecked.
- **A missing argument.** If the call leaves out the parameter that activates the policy,
  and that parameter is optional, the condition is skipped. If the call supplies it, the
  call must supply every parameter of the context too, even an optional one.
- **Lists.** The rule must hold for each element, and for every pair when two parameters
  are lists. A list in the context must not be empty.
- **Names and labels.** The variables of a policy must have different names and different
  labels.

A rule that joins two parts with `&&` is better written as two policies: the refusal then
says which part failed.

In a condition over several lists, those of the context are outermost:
`case_ids.all(r, to.all(r_1, crm.is_party(r, r_1)))`. An empty list of recipients then
cannot hide a `case_ids` that is not a list.

The theorems about these policies are described in [the guarantee](guarantee.md#policies-with-context).

## Output

The template, in canonical JSON: keys sorted, no insignificant whitespace, UTF-8.

- Each condition has its CEL text in `cel` and its syntax tree in `expr`.
- Conditions follow the order of the parameters, then the policy id. Those of policies
  with context come after the others, in the same order.
- A condition with `"optional": true` applies only when the call supplies the parameter.
- A condition of a policy with context has `context`, the names of the other parameters it
  reads. [The gate](conform.md#what-the-gate-must-do) must find them in the call before it
  evaluates the condition.
- `ranges.max_items` bounds the length of each list that a condition reads.
- `"unconstrained": true` marks a template without conditions.
- `template_hash` is the SHA-256 of the template without that field. The order of the
  policies in the input does not affect it.

## Errors

On an error the exit code is 1 and the output is
`{"error": {"code": "...", "message": "...", "path": "..."}}`.

| Code | Meaning |
|---|---|
| `invalid_json` | The input is not JSON in UTF-8 |
| `invalid_input` | A missing, unexpected or malformed field |
| `invalid_name` | A name that is not a CEL identifier |
| `invalid_label` | A policy that applies to `neutral` or to an empty label, or a variable in `with` that has one |
| `unlabelled_parameter` | A parameter without a label |
| `duplicate_parameter`, `duplicate_policy_id` | A repeated name or id |
| `duplicate_variable`, `duplicate_label` | A policy whose variables share a name or a label |
| `incomplete_policy` | A tool that activates a policy and has no parameter for a label in its `with` |
| `name_clash` | A parameter with the name of a connector that its policies call |
| `unknown_param_type` | A type that does not exist |
| `unsupported_param_type` | A tool shape that is not supported yet: nested lists, objects, maps, field paths, other scalar types |
| `aggregate_policy` | A policy with `"scope": "aggregate"`, over a whole list |
| `unknown_node` | An expression outside the fragment |
| `expression_too_deep` | An expression with more than 200 nested levels |
| `unbound_variable` | A variable that is neither the policy's `var` nor in its `with` |
| `type_mismatch` | A policy that does not fit the types of its parameters |
| `contradictory_bounds` | Numeric bounds that no value satisfies. Other contradictions are not detected |
