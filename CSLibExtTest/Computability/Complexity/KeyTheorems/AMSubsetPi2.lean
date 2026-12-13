/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Complexity.KeyTheorems.AMSubsetPi2

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.AMSubsetPi2

example : AM ⊆ PiK 2 :=
  am_subset_pi2

example (L : DecisionProblem) (hL : L ∈ AM) : L ∈ PiK 2 :=
  am_subset_pi2 hL
