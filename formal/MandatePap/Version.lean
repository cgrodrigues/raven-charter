-- SPDX-License-Identifier: Apache-2.0

namespace MandatePap

/-- Version of the generator. A change to the generated output for the same
input is a breaking change. -/
def generatorVersion : String := "0.1.0-dev"

/-- Version of the supported CEL fragment, independent of the generator's. -/
def fragmentVersion : String := "0"

end MandatePap
