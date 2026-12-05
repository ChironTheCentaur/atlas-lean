/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.BeurlingAhlforsLehto

@[expose] public section

namespace MathlibExtTest.BeurlingAhlforsLehto

open MathlibExt.Analysis.BeurlingAhlfors MathlibExt.Analysis.BeurlingAhlforsLehto

/-- The catalogue statement `lehtoLowerBound_wanted`, from the two named hypotheses. -/
example (hF : BeurlingTestFormulas) (hL : BeurlingLpBounded) :
    ∀ p : ℝ, 1 < p → pstar p - 1 ≤ beurlingNorm p :=
  lehtoLowerBound_of_props hF hL

/-- Every admissible constant at `p = 2` is at least `1`. -/
example (hF : BeurlingTestFormulas) {C : ℝ} (h : IsBound 2 C) : 1 ≤ C := by
  have := lehto_lower_bound_of_isBound hF (by norm_num) h
  rw [pstar_two] at this
  linarith

/-- At `p = 3/2` the bound is `p/(p-1) - 1 = 2`. -/
example (hF : BeurlingTestFormulas) {C : ℝ} (h : IsBound (3 / 2) C) : 2 ≤ C := by
  have := lehto_lower_bound_of_isBound hF (by norm_num) h
  rw [pstar_of_le_two (by norm_num) (by norm_num)] at this
  norm_num at this
  linarith

/-- The polar-coordinate norm of the radial test function. -/
example : MeasureTheory.eLpNorm (radialTest (-1 / 2)) (ENNReal.ofReal 2) MeasureTheory.volume =
    ENNReal.ofReal (2 * Real.pi / (-1 / 2 * 2 + 2)) ^ (1 / (2 : ℝ)) :=
  eLpNorm_radialTest (by norm_num) (by norm_num)

#print axioms lehtoLowerBound_of_props
#print axioms lehto_lower_bound_of_isBound
#print axioms lehto_lower_bound_of_bounded
#print axioms eLpNorm_radialTest
#print axioms eLpNorm_quadTest
#print axioms radial_le_of_isBound
#print axioms quad_le_of_isBound
#print axioms lintegral_ball_norm_rpow

end MathlibExtTest.BeurlingAhlforsLehto
