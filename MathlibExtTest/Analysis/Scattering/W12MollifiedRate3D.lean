/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.W12MollifiedRate3D

open MathlibExt.Analysis.Scattering.W12MollifiedRate3D

/--
info: 'MathlibExt.Analysis.Scattering.W12MollifiedRate3D.sq_integral_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_integral_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.W12MollifiedRate3D.sub_sub_fderiv_eq_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sub_sub_fderiv_eq_integral

/--
info: 'MathlibExt.Analysis.Scattering.W12MollifiedRate3D.integrable_molKer_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_molKer_mul

/--
info: 'MathlibExt.Analysis.Scattering.W12MollifiedRate3D.integrable_molKer_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_molKer_smul

/--
info: 'MathlibExt.Analysis.Scattering.W12MollifiedRate3D.norm_lt_of_molKer_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_lt_of_molKer_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.W12MollifiedRate3D.sub_molH_eq_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sub_molH_eq_integral

/--
info: 'MathlibExt.Analysis.Scattering.W12MollifiedRate3D.ofReal_sq_sub_sub_fderiv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ofReal_sq_sub_sub_fderiv_le

/--
info: 'MathlibExt.Analysis.Scattering.W12MollifiedRate3D.lintegral_molKer_slice_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_molKer_slice_le

/--
info: 'MathlibExt.Analysis.Scattering.W12MollifiedRate3D.lintegral_sq_sub_molH_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_sq_sub_molH_le

/--
info: 'MathlibExt.Analysis.Scattering.W12MollifiedRate3D.exists_translate_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_translate_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.W12MollifiedRate3D.norm_clm_le_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_clm_le_sum

/--
info: 'MathlibExt.Analysis.Scattering.W12MollifiedRate3D.sq_sum_abs_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_sum_abs_le

/--
info: 'MathlibExt.Analysis.Scattering.W12MollifiedRate3D.lintegral_fderiv_molH_translate_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_fderiv_molH_translate_le

/--
info: 'MathlibExt.Analysis.Scattering.W12MollifiedRate3D.integral_sq_sub_molH_le_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_sq_sub_molH_le_of

/--
info: 'MathlibExt.Analysis.Scattering.W12MollifiedRate3D.tendsto_sq_mul_integral_sq_sub_molH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_sq_mul_integral_sq_sub_molH

/-! Non-vacuity: the hypotheses hold for `h = 0`, `a = 0`. -/
example : Filter.Tendsto (fun T => T ^ 2 * ∫ x, ((0 : EuclideanSpace ℝ (Fin 3) → ℝ) x -
    MathlibExt.Analysis.Scattering.W12MollifiedFamily3D.molH T 0 x) ^ 2) Filter.atTop (nhds 0) :=
  tendsto_sq_mul_integral_sq_sub_molH (B := 0) (R := 0) MeasureTheory.MemLp.zero
    (fun _ => by simp) (fun _ _ => rfl) (fun g _ _ v => by simp) MeasureTheory.MemLp.zero
