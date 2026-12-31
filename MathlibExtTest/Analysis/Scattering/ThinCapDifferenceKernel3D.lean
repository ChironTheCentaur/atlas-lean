/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D

/-!
# Tests for `ThinCapDifferenceKernel3D` (`BR-13`, piece `A4`)

* Headline: `a4` has exactly the type `A4Statement` of `ThinCapDefs3D`, and its rate is `1/8`.
* Value checks: `a4Const 1 0 = 1300 e³⁶`; the flat slope of `Δ = e₂` at `p = e₂`, `h = 1`
  is `1`.
* Negative control: a rate kernel with `A = 0` must vanish off the diagonal, so the constant
  function `1` is not one; the `A` of `A4` is not vacuous.
* Axiom guards for every theorem of the module.
-/

open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D
open MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## Headline -/

example : A4Statement := a4

/-! ## Value checks -/

example : a4Const 1 0 = 1300 * Real.exp 36 := by norm_num [a4Const]

example : MathlibExt.Analysis.Scattering.ThinCapDefs3D.slope (0 : E3) 0 1
    (EuclideanSpace.single 2 1)
    (EuclideanSpace.single 2 1) = 1 := by
  rw [MathlibExt.Analysis.Scattering.ThinCapDefs3D.slope]; simp

/-! ## Negative control -/

example : ¬ RateKernel (1 / 8) (fun _ : E3 × E3 => (1 : ℝ)) 0 := by
  intro hk
  have hne : (0 : E3) ≠ EuclideanSpace.single 2 1 := by
    intro h; have := congrArg (· 2) h; simp at this
  have h := hk.le ((0 : E3), EuclideanSpace.single 2 1) hne
  simp at h
  linarith

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.chart_two_capDepth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chart_two_capDepth

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.capDepth_sub_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capDepth_sub_div

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.chart_two_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chart_two_sub

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.unZ_chart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unZ_chart

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.norm_dir_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_dir_le

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.norm_dir_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_dir_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.slope_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms slope_eq

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.abs_slope_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_slope_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.norm_ge_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_ge_sub

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.slope_err' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms slope_err

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.poly_mul_gauss_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms poly_mul_gauss_le

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.chart_two_sub'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chart_two_sub'

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.norm_chart_sub_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_chart_sub_sq

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.frame_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frame_two

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.norm_chart_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_chart_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.norm_chart_sub_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_chart_sub_ge

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.inv_norm_sq_err' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inv_norm_sq_err

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.abs_sheetKer_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_sheetKer_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.hasFDerivAt_dir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_dir

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.norm_smulRight_inner_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_smulRight_inner_le

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.norm_dirD_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_dirD_le

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.smulRight_inner_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms smulRight_inner_sub

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.real_inv_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms real_inv_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.real_inv_cube_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms real_inv_cube_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.norm_dirD_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_dirD_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.hasFDerivAt_slope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_slope

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.norm_snd_sub_fst_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_snd_sub_fst_le

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.norm_slopeD_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_slopeD_le

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.norm_slopeD_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_slopeD_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.hasFDerivAt_sheet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_sheet

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.sheetD_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sheetD_eq

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.norm_flat_slopeD_comp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_flat_slopeD_comp_le

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.norm_sheetD_sub_comp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sheetD_sub_comp_le

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.contDiff_gaussCut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_gaussCut

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.gaussCut_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gaussCut_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.hasCompactSupport_gaussCut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasCompactSupport_gaussCut

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.gaussCut_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gaussCut_bounds

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.exp_bookkeeping' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exp_bookkeeping

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.raw_grad_f1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms raw_grad_f1

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.raw_grad_f2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms raw_grad_f2

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.raw_grad_f3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms raw_grad_f3

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.raw_grad_f4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms raw_grad_f4

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.raw_grad_f5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms raw_grad_f5

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.raw_grad_e1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms raw_grad_e1

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.raw_grad_e2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms raw_grad_e2

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.raw_grad_e3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms raw_grad_e3

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.raw_grad_e4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms raw_grad_e4

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.raw_grad_e5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms raw_grad_e5

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.raw_grad_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms raw_grad_le

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.pair_size_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pair_size_le

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.pair_grad_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pair_grad_le

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.exists_capBump' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_capBump

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.contDiffAt_sheet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiffAt_sheet

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.capZ_eq_unZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capZ_eq_unZ

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.hasFDerivAt_capPsi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_capPsi

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.contDiffAt_capPsi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiffAt_capPsi

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.norm_depthDiff_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_depthDiff_le

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.capK_hasFDerivAt_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capK_hasFDerivAt_le

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.combine_size' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms combine_size

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.combine_grad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms combine_grad

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.chart_pair_geom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chart_pair_geom

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.abs_capK_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_capK_le

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.contDiffAt_capK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiffAt_capK

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.capPsi_far' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capPsi_far

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.capK_near' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capK_near

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.capK_eventually_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capK_eventually_zero

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D.a4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms a4
