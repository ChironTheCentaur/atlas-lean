/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.ComplexDetailedBalance
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Biology.Biophysics.ComplexDetailedBalance`
-/

namespace DomainsTest.Biology.Biophysics.ComplexDetailedBalance

open Domains.Biology.Biophysics.ComplexDetailedBalance

-- Three-vertex reversible cycle with balanced rates (product 1*2*3 = 3*2*1).
private noncomputable def balancedCycleRates : Fin 3 → Fin 3 → ℝ :=
  ![![0, 1, 1], ![3, 0, 2], ![2, 1, 0]]

example : IsReversibleRates balancedCycleRates := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [balancedCycleRates]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [balancedCycleRates]
  · intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [balancedCycleRates] at h <;>
      norm_num [balancedCycleRates]

/--
info: 'Domains.Biology.Biophysics.ComplexDetailedBalance.isFormallyBalanced_and_isComplexBalanced_iff_isDetailedBalanced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isFormallyBalanced_and_isComplexBalanced_iff_isDetailedBalanced

end DomainsTest.Biology.Biophysics.ComplexDetailedBalance
