/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedLambda5

/-!
# `Λ = 5` Mixed Exclusion Grid: Shared `√2` Bounds

Twenty-eight-digit bounds on `√2` for the isolated `2 × 2` steps of the grid certificates in
`Bootstrap3DMixedLambda5Grid`. There the `ℚ` and `√2` parts of the determinants cancel to about
eleven digits, below the reach of the twelve-digit bounds of `Bootstrap3DMixedCorrelator`.
-/

@[expose] public section

open Set Filter Topology BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open StatMech.Ising.Criticality.Bootstrap

noncomputable section

/-- Certified 28-digit lower bound `1414213562373095048801688724 / 10²⁷ < √2`. -/
theorem sqrt_two_gt_l5grid :
    (1414213562373095048801688724 : ℝ) / 1000000000000000000000000000 < √2 := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

/-- Certified 28-digit upper bound `√2 < 1414213562373095048801688725 / 10²⁷`. -/
theorem sqrt_two_lt_l5grid :
    √2 < (1414213562373095048801688725 : ℝ) / 1000000000000000000000000000 := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

/-- Gap between `√2` and its 28-digit lower bound. -/
def grid5GapLo : ℝ := √2 - 1414213562373095048801688724 / 1000000000000000000000000000

/-- Gap between the 28-digit upper bound of `√2` and `√2`. -/
def grid5GapHi : ℝ := 1414213562373095048801688725 / 1000000000000000000000000000 - √2

theorem grid5GapLo_nonneg : 0 ≤ grid5GapLo := by
  unfold grid5GapLo; linarith [sqrt_two_gt_l5grid]

theorem grid5GapHi_nonneg : 0 ≤ grid5GapHi := by
  unfold grid5GapHi; linarith [sqrt_two_lt_l5grid]

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
