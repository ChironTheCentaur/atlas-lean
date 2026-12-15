/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D

/-!
# High-Frequency Eikonal Travel-Time Tomography in `ℝ³`: API Checks

Verifies that every theorem of
`MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D` depends only on the
standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D

open MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.sqrt_one_add_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sqrt_one_add_le

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.abs_sqrt_one_add_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_sqrt_one_add_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.abs_sqrt_one_add_sub_one_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_sqrt_one_add_sub_one_le

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.slowness_eq_norm_fderiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms slowness_eq_norm_fderiv

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.continuous_slowness_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_slowness_comp

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.phase_sub_eq_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phase_sub_eq_integral

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.phase_sub_le_travelTime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phase_sub_le_travelTime

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.phase_sub_eq_travelTime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phase_sub_eq_travelTime

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.norm_deriv_of_isCharacteristic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_deriv_of_isCharacteristic

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.deriv_ray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deriv_ray

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.contDiff_ray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_ray

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.continuous_ray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_ray

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.abs_travelTime_ray_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_travelTime_ray_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.hasDerivAt_travelTime_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_travelTime_smul

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.phase_sub_le_lin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phase_sub_le_lin

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.hasFDerivAt_stratPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_stratPhase

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.fderiv_stratPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_stratPhase

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.contDiff_stratPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_stratPhase

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.stratPhase_eikonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stratPhase_eikonal

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.gradient_stratPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gradient_stratPhase

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.isCharacteristic_ray_strat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isCharacteristic_ray_strat

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.strat_travelTime_minimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms strat_travelTime_minimal

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.measurePreserving_sliceEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurePreserving_sliceEquiv

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.inner_sliceEquiv_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_sliceEquiv_symm

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.norm_sliceEquiv_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sliceEquiv_symm

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.integrable_comp_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_comp_frame

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.fourier_xray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_xray

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.norm_sliceEquiv_symm_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sliceEquiv_symm_zero

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.sliceFrame_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sliceFrame_apply

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.inner_frameDir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_frameDir

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.xray_inversion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms xray_inversion

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.xray_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms xray_injective

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.abs_le_norm_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_le_norm_frame

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.sliceEquiv_symm_apply_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sliceEquiv_symm_apply_zero

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.sliceEquiv_symm_apply_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sliceEquiv_symm_apply_succ

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.sliceEquiv_symm_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sliceEquiv_symm_line

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.frame_line_eq_ray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frame_line_eq_ray

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.xray_eq_two_mul_linTravelTime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms xray_eq_two_mul_linTravelTime

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.norm_exp_I_mul_sub_one_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_exp_I_mul_sub_one_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.abs_travelTime_ray_sub_L_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_travelTime_ray_sub_L_le

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.norm_wkbField_sub_bornField_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_wkbField_sub_bornField_le

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.wkb_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wkb_residual

/--
info: 'MathlibExt.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D.norm_wkb_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_wkb_residual

end MathlibExtTest.Analysis.Scattering.HighFrequencyEikonalTraveltimeTomography3D
