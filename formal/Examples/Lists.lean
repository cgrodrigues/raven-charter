-- SPDX-License-Identifier: Apache-2.0
import MandatePap

/-! List parameters: a policy written for one value is lifted over the elements. -/

namespace Examples.Lists
open MandatePap

def knownAddress : Policy where
  id := "known-address"
  appliesTo := "email_destination"
  var := "x"
  require := .call "directory" "is_known" [.var "x"]

def param (name : String) : Param :=
  { name, type := .list .string, label := "email_destination" }

def condition (reserved : List String) (name : String) : Expr :=
  (instantiate reserved (param name) knownAddress).expr

#guard (condition ["recipients", "cc", "subject"] "cc").toCel ==
  "cc.all(r, directory.is_known(r))"

-- The bound variable avoids the parameter names.
#guard (condition ["r", "r_1"] "r").toCel == "r.all(r_2, directory.is_known(r_2))"

/-- Knows two addresses, and fails on a third. -/
def directory : State
  | "directory", "is_known", [.scalar (.str "down@example.com")] => .error
  | "directory", "is_known", [.scalar (.str a)] =>
    .bool (["ana@example.com", "rui@example.com"].contains a)
  | _, _, _ => .error

def sendTo (to : List String) : Outcome :=
  eval directory (Env.empty.set "cc" (.list (to.map .str))) (condition ["cc"] "cc")

#guard sendTo [] == .bool true
#guard sendTo ["ana@example.com", "rui@example.com"] == .bool true
#guard sendTo ["ana@example.com", "eve@example.com", "rui@example.com"] == .bool false
#guard sendTo ["ana@example.com", "down@example.com"] == .error
#guard sendTo ["down@example.com", "eve@example.com"] == .bool false

-- Renaming a parameter into a policy does not capture its bound variables:
-- `[1, 2].all(y, a.f(x, y))` on a parameter named `y`.
#guard ((Expr.all (.lit (.list [.int 1, .int 2])) "y" (.call "a" "f" [.var "x", .var "y"])).rename
  ["y"] [("x", "y")]).toCel == "[1, 2].all(y_1, a.f(y, y_1))"

end Examples.Lists
