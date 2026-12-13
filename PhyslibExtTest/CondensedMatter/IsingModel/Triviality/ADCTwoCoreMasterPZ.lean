/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCTwoCoreMasterPZ
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCTwoCoreMasterPZ`

* The tower-2 sub-window of the first inner sub-annulus starts at `t_0²` and ends at
  `t_1^{1/4}`.
* #164's window after `4^e` is inside tower 2's.
* The axioms of the two restated masters.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCTwoCoreMasterPZ

open StatMech.Ising.Triviality

/-- The inner chain of block `j` starts at `4^{a_j + 1}`; its first window starts at the square. -/
example (j : ℕ) : (4 ^ (t2A j + 1)) ^ 2 = t2SubWlo (t2A j + 1) 0 :=
  (t2Sub_window (t2A j + 1) 0).1

/-- The window end to the fourth power is the next inner sub-radius. -/
example (j i : ℕ) : t2SubWhi (t2A j + 1) i ^ 4 = t2RI j (i + 1) :=
  (t2Sub_window (t2A j + 1) i).2.2

#print axioms t2Sub_window
#print axioms pzWinHi_le_mwWhi
#print axioms pzWinHi_pow_four_le
#print axioms adc_4d_two_core_master_of_pzMoments
#print axioms adc_4d_two_core_master_of_crossVertUniform

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCTwoCoreMasterPZ
