/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.KeyTheorems.TwoSATInP

namespace MetaMathlibExt.Complexity.KeyTheorems.TwoSATInPTest

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.TwoSATInP

example : twoSatDec ∈ MetaMathlibExt.ComplexityTheory.P :=
  two_sat_in_p

end MetaMathlibExt.Complexity.KeyTheorems.TwoSATInPTest
