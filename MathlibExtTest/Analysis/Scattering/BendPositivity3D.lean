/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.BendPositivity3D

/-!
# Tests for `BendPositivity3D` (bend positivity steps 2-3)
-/

namespace MathlibExtTest.Analysis.Scattering.BendPositivity3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (e)
open MathlibExt.Analysis.Scattering.BendPositivity3D

/-- The `η → 0` margin is the d-ceiling form `κ − d/((1 + d) r)`: at `κ = 1, r = d = 1`, `1/2`. -/
example : margin 1 0 1 1 0 0 = 1 / 2 := by
  simp [margin, capT2, capGap]; norm_num

/-- The cap hypotheses are meetable: `z = e₀`, `p = e₀` (`d = r = 1`, `η = η₂ = 0`) is on the cap,
and there the normals agree (`θ² ≤ 0`). -/
example : theta (e 0) (e 0) ^ 2 ≤ 0 := by
  have h2 : ‖(e 0 : E3)‖ = 1 := by simp [e]
  have h3 : ‖(e 0 + e 0 : E3)‖ = 2 := by
    rw [← two_smul ℝ, norm_smul, h2]; norm_num
  have := (cap_bounds (r := 1) (d := 1) (η := 0) (η₂ := 0) (z := e 0) (p := e 0) one_pos one_pos
    le_rfl le_rfl (by rw [h2]; norm_num) (by rw [h3]; norm_num) (by rw [h2]; norm_num)).2.2.2.1
  simpa using this

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.hessG_X' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hessG_X

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.hess_compare' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hess_compare

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.theta_sq_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms theta_sq_eq

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.cap_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cap_bounds

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.bend_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bend_ge

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.norm_fderiv_Ψ_tan_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_fderiv_Ψ_tan_ge

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.bend_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bend_lower

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.hconv_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hconv_of_mem

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.PolarBoxData.h1LocErr_of_class' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PolarBoxData.h1LocErr_of_class

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.abs_chr_G_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_chr_G_le

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.norm_gammaV_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_gammaV_le

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.norm_gammaV_le_class' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_gammaV_le_class

/-- C3 non-vacuity: the threshold is positive at a concrete ceiling `1/2 < 1`. -/
example : 0 < etaCh 1 0 1 1 0 := etaCh_pos one_pos le_rfl one_pos le_rfl (by norm_num)

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.etaCh_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms etaCh_pos

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.gap0_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gap0_le

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.capGap_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms capGap_le

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.capT2_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms capT2_le

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.margin_ge_of_le_etaCh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms margin_ge_of_le_etaCh

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.margin_pos_of_le_etaCh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms margin_pos_of_le_etaCh

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.etaChClass_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms etaChClass_pos

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.class_bend_inputs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms class_bend_inputs

/-- Floor non-vacuity: the lateral threshold is positive for a concrete class. -/
example : 0 < etaY 1 1 0 := etaY_pos one_pos one_pos le_rfl

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.etaY_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms etaY_pos

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.s₀_lt_ρc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms s₀_lt_ρc

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.norm_Ψ_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_Ψ_sq

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.lat_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lat_le_one

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.kappaBend_ge_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kappaBend_ge_floor

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.ρc_le_of_region' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ρc_le_of_region

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.coef_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms coef_le

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.class_bend_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms class_bend_floor

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.uhat_zero_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uhat_zero_gt

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.uhat_zero_sq_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uhat_zero_sq_mul

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.norm_Ψ_sq'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_Ψ_sq'

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.one_sub_uhat_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms one_sub_uhat_lt

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.lat_sq_le_of_uhat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lat_sq_le_of_uhat

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.one_sub_invSqrt_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms one_sub_invSqrt_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.one_sub_uhat_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms one_sub_uhat_eq

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.norm_Ψ_sq_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_Ψ_sq_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.abs_ρc_polarBox_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_ρc_polarBox_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.polarBox_lat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polarBox_lat

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.abs_lat_polarBox_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_lat_polarBox_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.xc_polarBox_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms xc_polarBox_mem

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.norm_Ψ_polarBox_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_Ψ_polarBox_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.polarBox_mem_region' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polarBox_mem_region

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.boxD_le_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms boxD_le_budget

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.budget_le_of_small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms budget_le_of_small

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.abs_add_abs_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_add_abs_sq_le

/-- Bump non-vacuity: `φ₀ ψ₀ = φ₀` at the nested sizes of the family (`L = 1`). -/
example (Z : EuclideanSpace ℝ (Fin 3)) :
    bumpBox (a := 1 / 2) (b := 3 / 4) (by norm_num) (by norm_num) Z *
      bumpBox (a := 3 / 4) (b := 1) (by norm_num) (by norm_num) Z =
    bumpBox (a := 1 / 2) (b := 3 / 4) (by norm_num) (by norm_num) Z :=
  bumpBox_mul_of_le _ _ _ _ le_rfl Z

/-- Bump non-vacuity: the bump is `1` at the centre. -/
example : bumpBox (a := 1 / 2) (b := 3 / 4) (by norm_num) (by norm_num) 0 = 1 :=
  bumpBox_eq_one _ _ fun i => by simp

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.contDiff_bumpBox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contDiff_bumpBox

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.abs_bumpBox_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_bumpBox_le

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.bumpBox_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bumpBox_eq_one

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.mem_boxSet_of_bumpBox_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mem_boxSet_of_bumpBox_ne

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.exists_fderiv_bumpBox_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_fderiv_bumpBox_le

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.bumpBox_mul_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bumpBox_mul_of_le

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.polarBox_mem_region_of_level' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polarBox_mem_region_of_level

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.xc_le_of_region' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms xc_le_of_region

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.lat_sum_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lat_sum_sq_le

/-- The class smallness conditions of `polarBox_mem_region_class` are meetable (at `η = 0`). -/
example : (0 : ℝ) * budK1 (1 + 0) (1 / 8) (placeP 1 0) (1 / 2) ≤ 1 * 1 / 6 / 2 ∧
    budK2 (1 + 0) (1 / 8) (placeP 1 0) (1 / 2) ^ 2 * (placeSig 1 1 1 0 * 0) ≤
      (1 * 1 / 6 / 2 : ℝ) ^ 2 := by
  constructor <;> simp <;> norm_num

/--
info: 'MathlibExt.Analysis.Scattering.BendPositivity3D.polarBox_mem_region_class' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polarBox_mem_region_class

end MathlibExtTest.Analysis.Scattering.BendPositivity3D
