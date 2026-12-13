/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.KeyTheorems.ParityNotInAC0

namespace MetaMathlibExt.Complexity.KeyTheorems.ParityNotInAC0Test

open Cslib.Complexity.Classes

example : parityDec ∉ AC0 :=
  MetaMathlibExt.Complexity.KeyTheorems.ParityNotInAC0.parity_not_in_ac0

end MetaMathlibExt.Complexity.KeyTheorems.ParityNotInAC0Test
