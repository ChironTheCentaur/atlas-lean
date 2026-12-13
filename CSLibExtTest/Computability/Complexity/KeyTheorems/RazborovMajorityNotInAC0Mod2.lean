/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.KeyTheorems.RazborovMajorityNotInAC0Mod2

namespace MetaMathlibExt.Complexity.KeyTheorems.RazborovMajorityNotInAC0Mod2Test

open Cslib.Complexity.Classes

example : majorityDec ∉ AC0Mod 2 :=
  MetaMathlibExt.Complexity.KeyTheorems.Smolensky.razborov_majority_not_in_ac0_mod_two

end MetaMathlibExt.Complexity.KeyTheorems.RazborovMajorityNotInAC0Mod2Test
