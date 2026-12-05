/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.BeurlingAhlforsFormulas

@[expose] public section

namespace MathlibExtTest.BeurlingAhlforsFormulas

open MathlibExt.Analysis.BeurlingAhlfors MathlibExt.Analysis.BeurlingAhlforsLehto
open MathlibExt.Analysis.BeurlingAhlforsFormulas

/-- The named hypothesis of `BeurlingAhlforsLehto` is now a theorem. -/
example : BeurlingTestFormulas := beurlingTestFormulas

/-- The catalogue statement from `BeurlingLpBounded` alone. -/
example (hL : BeurlingLpBounded) : ∀ p : ℝ, 1 < p → pstar p - 1 ≤ beurlingNorm p :=
  lehtoLowerBound_of_lpBounded hL

/-- With no hypothesis: every admissible constant at `p = 2` is at least `1`. -/
example {C : ℝ} (h : IsBound 2 C) : 1 ≤ C := by
  have := lehto_lower_bound (by norm_num) h
  rw [pstar_two] at this
  linarith

/-- With no hypothesis: every admissible constant at `p = 4` is at least `3`. -/
example {C : ℝ} (h : IsBound 4 C) : 3 ≤ C := by
  have := lehto_lower_bound (by norm_num) h
  rw [pstar_of_two_le (by norm_num)] at this
  linarith

/-- A concrete value: `B(|w|⁻¹ 1_𝔻)(1/2) = -2`. -/
example : beurlingTransform (radialTest (-1)) ((1 / 2 : ℝ) : ℂ) = -2 := by
  have h : ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  rw [beurling_radialTest_in (by norm_num) (by simp) (by rw [h]; norm_num), h,
    Complex.conj_ofReal]
  rw [show (-1 : ℝ) - 2 = -3 by norm_num, Real.rpow_neg (by norm_num),
    show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  push_cast
  norm_num

/-- The quadratic family vanishes outside the disk. -/
example : beurlingTransform (quadTest (-1)) 2 = 0 :=
  beurling_quadTest_out (by norm_num) (by norm_num) (by simp)

/-- The kernel's principal value over a disk about `0` containing `z` is `0`. -/
example : ∫ w in {w : ℂ | (1 / 4 : ℝ) < ‖w - 1 / 2‖}, kerOn (1 / 2) (Metric.ball 0 1) w = 0 :=
  setIntegral_kerOn_ball (by norm_num) (by norm_num)

#print axioms beurlingTestFormulas
#print axioms lehto_lower_bound
#print axioms lehto_lower_bound_norm
#print axioms lehtoLowerBound_of_lpBounded
#print axioms beurling_radialTest_in
#print axioms beurling_radialTest_out
#print axioms beurling_quadTest_in
#print axioms beurling_quadTest_out
#print axioms setIntegral_kerOn_ball
#print axioms beurlingTransform_eq_of_lipschitz
#print axioms beurlingTransform_eq_polar
#print axioms integral_eq_polar_two_terms
#print axioms angular_kernel
#print axioms angular_sq_kernel

end MathlibExtTest.BeurlingAhlforsFormulas
