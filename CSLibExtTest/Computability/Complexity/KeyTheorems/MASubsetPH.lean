/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Complexity.KeyTheorems.MASubsetPH

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.MASubsetPH

example : MA ⊆ PH :=
  ma_subset_ph

example (L : DecisionProblem) (hL : L ∈ MA) : L ∈ PH :=
  ma_subset_ph hL
