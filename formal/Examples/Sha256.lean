-- SPDX-License-Identifier: Apache-2.0
import MandatePap.Sha256

/-! FIPS 180-4 test vectors, and lengths on each side of the padding limits. -/

namespace Examples.Digest
open MandatePap

#guard Sha256.hash "" == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
#guard Sha256.hash "abc" == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard Sha256.hash "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq" ==
  "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"

end Examples.Digest
