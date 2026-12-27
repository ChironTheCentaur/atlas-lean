/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D

open MeasureTheory Real FourierTransform
open scoped ENNReal ContDiff
open MathlibExt.Analysis.Scattering.HabermanMixedNorm3D
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
open MathlibExt.Analysis.Scattering.HabermanLpchiaL13D

namespace MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D

/-! Statement freeze (restated signatures) and axiom audit, generated from the source by twin.py. -/

example {σ σ' : ℝ} (hσ0 : 0 < σ) (hσσ' : σ < σ') (hσ1 : σ < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : R3 → ℂ, Integrable g → Continuous g → Integrable (𝓕 g) →
      mixLpq 2 (2 / (1 - σ)) g ≤ C * wMass σ' g :=
  slice_sobolev (σ := σ) (σ' := σ') (hσ0 := hσ0) (hσσ' := hσσ') (hσ1 := hσ1)

example {σ σ' : ℝ} (hσ0 : 0 < σ) (hσσ' : σ < σ') (hσ1 : σ < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (V : R3 ≃ₗᵢ[ℝ] R3) (g : R3 → ℂ), Integrable g → Continuous g →
      Integrable (𝓕 g) → mixLpq 2 (2 / (1 - σ)) (g ∘ V) ≤ C * wMassF V σ' g :=
  slice_sobolev_frame (σ := σ) (σ' := σ') (hσ0 := hσ0) (hσσ' := hσσ') (hσ1 := hσ1)

example {g : R3 → ℂ} (hg : Integrable g) (hgc : Continuous g)
    (hFg : Integrable (𝓕 g)) (x : R3) :
    ‖g x‖ₑ ≤ ∑' p : ℕ × ℕ, ‖piece g p.1 p.2 x‖ₑ :=
  enorm_le_tsum_piece (g := g) (hg := hg) (hgc := hgc) (hFg := hFg) (x := x)

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.lintegral_finsetSum_rpow_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_finsetSum_rpow_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.lintegral_tsum_rpow_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_tsum_rpow_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.sliceP_rpow_le_tsum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sliceP_rpow_le_tsum

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.mixLpq_le_tsum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mixLpq_le_tsum

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.sliceP_rpow_planeConv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sliceP_rpow_planeConv_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.mixLpq_planeConv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mixLpq_planeConv_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.mul_le_one'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mul_le_one'

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.phiB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms phiB

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.contDiff_phiB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contDiff_phiB

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.phiB_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms phiB_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.phiB_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms phiB_le_one

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.phiB_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms phiB_eq_one

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.phiB_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms phiB_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.hasCompactSupport_phiB_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasCompactSupport_phiB_comp

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.contDiff_phiB_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contDiff_phiB_comp

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.IsBumpProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsBumpProfile

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.isBumpProfile_phiB_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isBumpProfile_phiB_comp

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.IsBumpProfile.sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsBumpProfile.sub

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.IsBumpProfile.toS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsBumpProfile.toS

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.IsBumpProfile.kerS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsBumpProfile.kerS

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.kerOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kerOf

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.IsBumpProfile.kerOf_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsBumpProfile.kerOf_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.IsBumpProfile.fourier_kerOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsBumpProfile.fourier_kerOf

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.IsBumpProfile.integrable_kerOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsBumpProfile.integrable_kerOf

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.IsBumpProfile.continuous_kerOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsBumpProfile.continuous_kerOf

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.IsBumpProfile.lintegral_kerOf_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsBumpProfile.lintegral_kerOf_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.scl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scl

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms base

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.baseF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms baseF

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.scl_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scl_pos

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.isBumpProfile_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isBumpProfile_base

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.isBumpProfile_baseF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isBumpProfile_baseF

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.sym' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sym

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.symF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms symF

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.sum_sym' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_sym

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.symF_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms symF_eq_one

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.abs_symF_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_symF_le_one

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.one_add_sq_ge_of_symF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms one_add_sq_ge_of_symF

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.norm_planeConv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_planeConv_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.continuous_planeConv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuous_planeConv

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.KK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KK

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.KKF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KKF

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.piece' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms piece

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.integrable_scaleK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integrable_scaleK

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.integrable_KK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integrable_KK

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.integrable_KKF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integrable_KKF

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.measurable_KK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_KK

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.measurable_KKF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_KKF

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.fourier_KK_conv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourier_KK_conv

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.fourier_KKF_conv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourier_KKF_conv

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.fourier_piece' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourier_piece

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.abs_sym_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_sym_le_one

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.continuous_sym' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuous_sym

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.continuous_symF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuous_symF

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.continuous_inner_ev' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuous_inner_ev

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.mult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mult

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.continuous_mult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuous_mult

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.abs_mult_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_mult_le_one

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.norm_le_integral_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_le_integral_fourier

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.piece_nice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms piece_nice

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.integrable_char_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integrable_char_smul

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.enorm_le_tsum_piece' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms enorm_le_tsum_piece

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.memLp_two_of_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms memLp_two_of_bound

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.eLpNorm_two_eq_lintegral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eLpNorm_two_eq_lintegral

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.kA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kA

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.boxC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms boxC

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.boxC_alg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms boxC_alg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.mixLpq_piece_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mixLpq_piece_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.wt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wt

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.box_low_freq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms box_low_freq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.sq_symF_le_wt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sq_symF_le_wt

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.wMass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wMass

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.eLpNorm_KKF_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eLpNorm_KKF_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.base_min' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms base_min

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.boxC_le_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms boxC_le_sum

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.kA_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kA_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.boxC_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms boxC_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.scl_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scl_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.scalar_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scalar_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.two_le_r' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms two_le_r

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.mixLpq_piece_le_geom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mixLpq_piece_le_geom

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.slice_sobolev' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms slice_sobolev

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.wtF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wtF

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.wMassF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wMassF

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.wMass_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wMass_comp

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D.slice_sobolev_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms slice_sobolev_frame

end MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D
