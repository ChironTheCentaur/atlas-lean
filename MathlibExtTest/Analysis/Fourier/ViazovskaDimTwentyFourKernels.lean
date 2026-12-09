/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.ViazovskaDimTwentyFourKernels

/-!
# Tests for `MathlibExt.Analysis.Fourier.ViazovskaDimTwentyFourKernels`
-/

open Complex Real
open UpperHalfPlane hiding I
open MathlibExt.Analysis.Fourier.ViazovskaDimEight
open MathlibExt.Analysis.Fourier.ViazovskaDimTwentyFour

section

example (z : ℍ) :
    ((z : ℂ) + 1) ^ 10 * phi24 (ModularGroup.S • ((1 : ℝ) +ᵥ z)) +
      ((z : ℂ) - 1) ^ 10 * phi24 (ModularGroup.S • ((-1 : ℝ) +ᵥ z)) -
      2 * (z : ℂ) ^ 10 * phi24 (ModularGroup.S • z) = 2 * phi24 z :=
  phi24_S_second_diff z

example (z : ℍ) : psiT24 z - psiS24 z = psiI24 z :=
  psiT24_sub_psiS24 z

example (z : ℍ) : (z : ℂ) ^ 10 * psiT24 (ModularGroup.S • z) = -psiT24 z :=
  z_pow_ten_mul_psiT24_S_smul z

example (z : ℍ) : (z : ℂ) ^ 10 * psiS24 (ModularGroup.S • z) = -psiI24 z :=
  z_pow_ten_mul_psiS24_S_smul z

example (z : ℍ) : (z : ℂ) ^ 10 * psiI24 (ModularGroup.S • z) = -psiS24 z :=
  z_pow_ten_mul_psiI24_S_smul z

example : ∃ C : ℝ, 0 < C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
    ‖phi24 z‖ ≤ C * Real.exp (-2 * π * z.im) :=
  exists_bound_phi24_of_half_le

example : ∃ C : ℝ, 0 < C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
    ‖phiM10 z - 60480 * cexp (-2 * π * I * (z : ℂ)) - 9434880‖ ≤
      C * Real.exp (-2 * π * z.im) :=
  exists_bound_phiM10_sub_of_half_le

example : ∃ C : ℝ, 0 < C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
    ‖(psiS24 z - (1 / 12 : ℂ) * phiM12 z) + 5600 * cexp (-2 * π * I * (z : ℂ))‖ ≤ C :=
  exists_bound_psiS24_sub_twelfth_phiM12_of_half_le

example (t : ℝ) (ht : 0 < t) : 0 ≤ B24 t ht :=
  B24_imPt_nonneg t ht

example (t : ℝ) (ht : 1 ≤ t) :
    0 ≤ B24 t (by linarith) - (1 / 156) * (t - 10 / (3 * π)) * Real.exp (2 * π * t) :=
  B24_sub_sing_imPt_nonneg ht

example (t : ℝ) (ht : 0 < t) : G24 t ht ≤ 0 :=
  G24_imPt_nonpos t ht

end
