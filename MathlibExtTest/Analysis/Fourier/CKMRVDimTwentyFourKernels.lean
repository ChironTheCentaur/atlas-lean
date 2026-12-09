/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels

namespace MathlibExtTest.Analysis.Fourier.CKMRVDimTwentyFourKernels

open Complex Real
open UpperHalfPlane hiding I
open MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels

/-! ### Concrete checks on the dimension-24 plus-sector CKMRV kernel laws -/

example (τ z : ℍ) : PhiPlus (ModularGroup.S • τ) z = -(τ : ℂ) ^ 12 * PhiPlus τ z :=
  PhiPlus_tau_S_smul τ z

example (τ z : ℍ) : PhiPlus ((1 : ℝ) +ᵥ τ) z = PhiPlus τ z + π * I * BPlusKer τ z :=
  PhiPlus_tau_vadd_one τ z

example (τ w : ℍ) :
    g3Plus τ ((1 : ℝ) +ᵥ w) + g3Plus τ ((-1 : ℝ) +ᵥ w) - 2 * g3Plus τ w = 2 * PhiPlus τ w :=
  g3Plus_second_diff τ w

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.PhiPlus_tau_S_smul'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PhiPlus_tau_S_smul

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.PhiPlus_tau_vadd_one'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PhiPlus_tau_vadd_one

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.PhiPlus_z_vadd_one'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PhiPlus_z_vadd_one

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.omega_S_smul'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms omega_S_smul

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.g3Plus_eq_quad'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms g3Plus_eq_quad

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.g3Plus_second_diff'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms g3Plus_second_diff

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.g3Plus_tau_S_smul'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms g3Plus_tau_S_smul

/-! ### Concrete checks on the dimension-24 minus-sector CKMRV kernel laws -/

example (τ w : ℍ) : PhiMinus (ModularGroup.S • τ) w = (τ : ℂ) ^ 12 * PhiMinus τ w :=
  PhiMinus_tau_S_smul τ w

example (τ w : ℍ) : PhiMinus ((1 : ℝ) +ᵥ τ) w = PhiMinus τ w + π * I * BMinusKer τ w :=
  PhiMinus_tau_vadd_one τ w

example (τ w : ℍ) : PhiMinus τ ((1 : ℝ) +ᵥ w) = -PhiMinus τ w :=
  PhiMinus_z_vadd_one τ w

example (τ w : ℍ) :
    g3Minus τ ((1 : ℝ) +ᵥ w) + g3Minus τ ((-1 : ℝ) +ᵥ w) - 2 * g3Minus τ w = 2 * PhiMinus τ w :=
  g3Minus_second_diff τ w

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.PhiMinus_tau_S_smul'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PhiMinus_tau_S_smul

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.PhiMinus_tau_vadd_one'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PhiMinus_tau_vadd_one

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.PhiMinus_z_vadd_one'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PhiMinus_z_vadd_one

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.g3Minus_eq'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms g3Minus_eq

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.g3Minus_tau_S_smul'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms g3Minus_tau_S_smul

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.g3Minus_second_diff'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms g3Minus_second_diff

/-! ### Section 2: removable singularities and residues -/

open Filter Topology in
example {τ : ℍ} (h4 : ModularForm.E₄ τ ≠ 0) (h6 : ModularForm.E₆ τ ≠ 0) (m : ℤ) :
    ∃ L : ℂ, Tendsto (fun w => g3Plus τ (ofComplex w) -
        ((m : ℂ) / (π * I)) / (w - ((τ : ℂ) + (m : ℂ))))
      (𝓝[≠] ((τ : ℂ) + (m : ℂ))) (𝓝 L) :=
  exists_tendsto_g3Plus_sub_pole h4 h6 m

open Filter Topology in
example {τ : ℍ} (h4 : ModularForm.E₄ τ ≠ 0) (h6 : ModularForm.E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => g3Minus τ (ofComplex w) - (1 / (π * I)) / (w - ((τ : ℂ) + 1)))
      (𝓝[≠] ((τ : ℂ) + 1)) (𝓝 L) := by
  simpa using exists_tendsto_g3Minus_sub_pole_pm_one h4 h6 1 (Or.inl rfl)

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.exists_tendsto_jpole'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_tendsto_jpole

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.exists_tendsto_PhiPlus_at_self'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_tendsto_PhiPlus_at_self

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.exists_tendsto_g3Plus_sub_pole'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_tendsto_g3Plus_sub_pole

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.exists_tendsto_PhiPlus_at_S'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_tendsto_PhiPlus_at_S

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.exists_tendsto_g3BPlus_at_S'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_tendsto_g3BPlus_at_S

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.exists_tendsto_PhiMinus_at_self'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_tendsto_PhiMinus_at_self

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.exists_tendsto_g3Minus_at_self'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_tendsto_g3Minus_at_self

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.exists_tendsto_g3Minus_sub_pole_pm_one'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_tendsto_g3Minus_sub_pole_pm_one

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.exists_tendsto_PhiMinus_at_S'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_tendsto_PhiMinus_at_S

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.exists_tendsto_g3BMinus_at_S'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_tendsto_g3BMinus_at_S

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.exists_tendsto_g3Minus_at_S'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_tendsto_g3Minus_at_S

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.cuspJet_disc'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cuspJet_disc

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.Ga_eq_cusp_factor'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ga_eq_cusp_factor

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.Gb_eq_cusp_factor'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Gb_eq_cusp_factor

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.bdd2_cuspNumGa'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bdd2_cuspNumGa

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.bdd2_cuspNumGb'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bdd2_cuspNumGb

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.kernel_plus_bounds_of_jInv_bound'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kernel_plus_bounds_of_jInv_bound

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.kernel_plus_bounds_of_denom_bounds'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kernel_plus_bounds_of_denom_bounds

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.xJet_L_S'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms xJet_L_S

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.xJet_lambda'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms xJet_lambda

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.minusForm_eq_cusp'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms minusForm_eq_cusp

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.exists_bound_minus_w_factors'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_bound_minus_w_factors

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.exists_bound_minus_tau_factors'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_bound_minus_tau_factors

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.kernel_minus_bounds_of_jInv_bound'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kernel_minus_bounds_of_jInv_bound

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.kernel_minus_bounds_of_denom_bounds'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kernel_minus_bounds_of_denom_bounds

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.kernel_bounds_of_denom_bounds'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kernel_bounds_of_denom_bounds

/-! ### Section 3C: holomorphy off the orbit and exported contour bounds -/

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.continuousOn_kernels'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuousOn_kernels

-- Name too long for one line: match the axiom list as a substring.
/--
differentiableAt_kernels_z_of_orbit_disjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms differentiableAt_kernels_z_of_orbit_disjoint

-- Name too long for one line: match the axiom list as a substring.
/--
differentiableAt_kernels_tau_of_orbit_disjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms differentiableAt_kernels_tau_of_orbit_disjoint

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.exists_tendsto_AMinusKer_at_self'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_tendsto_AMinusKer_at_self

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.exists_bound_on_line_one'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_bound_on_line_one

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.exists_bound_on_line_three_halves'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_bound_on_line_three_halves

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.exists_bound_on_detour_and_ray'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_bound_on_detour_and_ray

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.exists_bound_hi_on_detour_and_ray'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_bound_hi_on_detour_and_ray

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.exists_bound_hi_on_ray'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_bound_hi_on_ray

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.exists_plus_AB_tau_decay'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_plus_AB_tau_decay

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.exists_g3Plus_high_bound'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_g3Plus_high_bound

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.exists_g3Minus_high_bound'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_g3Minus_high_bound

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.exists_q_bound_minus_tau_factors'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_q_bound_minus_tau_factors

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.exists_kernel_AB_q_bound_of_jInv_bound'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_kernel_AB_q_bound_of_jInv_bound

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.exists_minus_AB_tau_decay'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_minus_AB_tau_decay

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.exists_jInv_sub_lower_sep'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_jInv_sub_lower_sep

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.exists_kernel_AB_q_bound_sep'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_kernel_AB_q_bound_sep

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.exists_bound_on_line_one_AB_decay'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_bound_on_line_one_AB_decay

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.exists_bound_hi_on_ray_AB_decay'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_bound_hi_on_ray_AB_decay

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.exists_KZ_norm_mul_jInv_sub'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_KZ_norm_mul_jInv_sub

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.exists_PSKer_norm_mul_jInv_sub'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_PSKer_norm_mul_jInv_sub

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.exists_stripDenBound_KZ'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_stripDenBound_KZ

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.exists_stripDenBound_PSKer'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_stripDenBound_PSKer

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.stripKernelBounds_KZ'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stripKernelBounds_KZ

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.stripKernelBounds_PSKer'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stripKernelBounds_PSKer

end MathlibExtTest.Analysis.Fourier.CKMRVDimTwentyFourKernels
