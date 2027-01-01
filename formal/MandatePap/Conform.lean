-- SPDX-License-Identifier: Apache-2.0
import MandatePap.Extras
import MandatePap.Generate
import MandatePap.Mandate

/-! Is a mandate a faithful instance of a template? Every check is a direct
comparison. -/

namespace MandatePap
open Lean (Json)

mutual
/-- Every free variable is one of `names`. -/
def Expr.closed (names : List String) : Expr → Bool
  | .lit _ => true
  | .var x => names.contains x
  | .call _ _ args => Expr.argsClosed names args
  | .cmp _ a b | .and a b | .or a b => a.closed names && b.closed names
  | .not a => a.closed names
  | .all xs x body => xs.closed names && body.closed (x :: names)

def Expr.argsClosed (names : List String) : List Expr → Bool
  | [] => true
  | e :: es => e.closed names && Expr.argsClosed names es
end

/-- A violation unless `ok`. -/
def require (ok : Bool) (code message path : String) : List Violation :=
  if ok then [] else [{ code, message, path }]

def checkOrigin (m : Mandate) (t : Template) : List Violation :=
  require (m.templateHash == t.hash) "template_hash_mismatch"
    "the mandate does not refer to this template" "mandate.template_hash"
  ++ require (m.tool == t.tool) "tool_mismatch" "the mandate is for another tool" "mandate.tool"

/-- A generated template always passes. -/
def checkTemplate (t : Template) : List Violation :=
  t.conditions.flatMap fun k =>
    require (k.expr.closed t.reservedNames) "invalid_template"
      s!"the condition of policy '{k.policy}' uses a name that is not a parameter"
      "template.generated_conditions"

def checkConditions (m : Mandate) (t : Template) : List Violation :=
  let same := fun (a b : Condition) => a.policy == b.policy && a.param == b.param
  (t.conditions.flatMap fun k =>
    require (decide (k ∈ m.conditions))
      (if m.conditions.any (same k) then "condition_changed" else "condition_missing")
      s!"policy '{k.policy}' on parameter '{k.param}'" "mandate.generated_conditions")
  ++ m.conditions.zipIdx.flatMap fun (k, i) =>
    require (decide (k ∈ t.conditions) || t.conditions.any (same k)) "condition_unexpected"
      s!"policy '{k.policy}' on parameter '{k.param}' is not in the template; use extra_conditions"
      s!"mandate.generated_conditions[{i}]"

def checkNames (m : Mandate) (t : Template) : List Violation :=
  let names := m.extraBindings.map (·.1)
  let exprs := m.extraBindings.map (·.2) ++ m.extraConditions
  let connectors := (t.conditions.map (·.expr) ++ exprs).flatMap Expr.namespaces
  (names.flatMap fun x =>
    require (!t.reservedNames.contains x) "reserved_name_redefined"
      s!"'{x}' is a parameter of the tool" "mandate.extra_bindings"
    ++ require (!connectors.contains x) "connector_name_redefined"
      s!"'{x}' is a connector" "mandate.extra_bindings")
  ++ require (Decode.firstDuplicate names).isNone "duplicate_binding"
    "a name is bound more than once" "mandate.extra_bindings"
  ++ (exprs.flatMap Expr.binders).flatMap fun x =>
    require (!t.reservedNames.contains x) "reserved_name_redefined"
      s!"'{x}' is a parameter of the tool, and an extra expression binds it with 'all'" "mandate"

def inRange (value max : Int) : Bool := 1 ≤ value && value ≤ max

def checkValues (m : Mandate) (t : Template) : List Violation :=
  let check := fun value max path =>
    require (inRange value max) "value_out_of_range" s!"{value} is not in [1, {max}]" path
  check m.maxUses t.maximums.maxUses "mandate.values.max_uses"
  ++ check m.validitySeconds t.maximums.maxValiditySeconds "mandate.values.validity_seconds"
  ++ (t.boundedLists.flatMap fun p =>
    match m.maxItems.lookup p with
    | some n => check n t.maximums.maxItems s!"mandate.values.max_items.{p}"
    | none => require false "value_missing" s!"no max_items for '{p}'" "mandate.values.max_items")
  ++ (m.maxItems.flatMap fun (p, _) =>
    require (t.boundedLists.contains p) "value_unexpected"
      s!"the template has no max_items for '{p}'" "mandate.values.max_items")
  ++ m.ceilings.flatMap fun (p, _) =>
    require (t.reservedNames.contains p) "value_unexpected"
      s!"'{p}' is not a parameter of the tool" "mandate.ceilings"

def checkEffects (m : Mandate) (t : Template) : List Violation :=
  require (decide (m.effects = t.effects)) "effects_changed"
    "the effects differ from the template's" "mandate.effects"

/-- The violations of a mandate against a template. It conforms if there are none. -/
def conform (m : Mandate) (t : Template) : List Violation :=
  checkOrigin m t ++ checkTemplate t ++ checkConditions m t ++ checkNames m t
    ++ checkValues m t ++ checkEffects m t

/-- Functions called on a value, such as `recipient.startsWith("a")`, in what the
mandate adds. The gate model takes them for connector calls. -/
def checkMethodCalls (m : Mandate) (t : Template) : List Violation :=
  let values := t.reservedNames ++ m.extraBindings.map (·.1)
  let check := fun path (e : Expr) => match e.methodCall? values with
    | none => []
    | some x => [{ code := "extra_expression_unsupported", path
                   message := s!"'{x}' is a value, and calling a function on a value is not supported" }]
  m.extraBindings.flatMap (check "mandate.extra_bindings" ·.2)
  ++ m.extraConditions.flatMap (check "mandate.extra_conditions")

/-- The types of what the mandate adds, against the signature that the template
came from and the connectors that the host declares. -/
def checkExtras (m : Mandate) (t : Template) (signature : Option Signature)
    (connectors : Connectors) : List Violation :=
  let same := signature.all fun s => Canonical.digest s.toJson == t.signatureHash
  if same then checkExtraTypes m t signature connectors
  else [{ code := "signature_mismatch", path := "signature"
          message := "the template was not generated from this signature" }]

/-- The `conform` command: the violations, from its JSON input. -/
def conformJson (input : Json) : Result (List Violation) := do
  let fs ← Decode.fields "" ["mandate", "template", "signature", "connectors"] input
  let templateJson ← Decode.required "" "template" fs
  let t ← Template.decode "template" templateJson
  let (m, found) ← Mandate.decode "mandate" (← Decode.required "" "mandate" fs)
  let signature ← (fs.lookup "signature").mapM (Signature.decode "signature")
  let connectors ← match fs.lookup "connectors" with
    | none => pure []
    | some j => Connectors.decode "connectors" j
  let intact := Canonical.render t.toJson == Canonical.render templateJson
  let unsupported := found ++ checkMethodCalls m t
  -- An expression that could not be read is missing from the mandate, and
  -- the names that it defines with it.
  let readable := unsupported.all (·.code != "extra_expression_unsupported")
  return require intact "template_altered"
      "the template does not match its own hash, or its fields contradict each other" "template"
    ++ unsupported ++ (if readable then checkExtras m t signature connectors else [])
    ++ conform m t

def verdictJson (violations : List Violation) : Json :=
  if violations.isEmpty then Json.mkObj [("verdict", "conformant")]
  else Json.mkObj [("verdict", "non_conformant"),
    ("violations", Json.arr (violations.map Violation.toJson).toArray)]

end MandatePap
