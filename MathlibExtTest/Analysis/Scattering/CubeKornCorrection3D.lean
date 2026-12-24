/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CubeKornCorrection3D

/-!
# Axiom Verification for `CubeKornCorrection3D` (AH79B rung 5)
-/

/-- info: 'MathlibExt.Analysis.Scattering.CubeKornCorrection3D.outer_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeKornCorrection3D.outer_eq

/-- info: 'MathlibExt.Analysis.Scattering.CubeKornCorrection3D.side_pos_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeKornCorrection3D.side_pos_subset

/-- info: 'MathlibExt.Analysis.Scattering.CubeKornCorrection3D.side_neg_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeKornCorrection3D.side_neg_subset

/-- info: 'MathlibExt.Analysis.Scattering.CubeKornCorrection3D.measurableSet_outer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeKornCorrection3D.measurableSet_outer

/-- info: 'MathlibExt.Analysis.Scattering.CubeKornCorrection3D.hN_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeKornCorrection3D.hN_mono

/-- info: 'MathlibExt.Analysis.Scattering.CubeKornCorrection3D.eLpNorm_two_add_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeKornCorrection3D.eLpNorm_two_add_le

/-- info: 'MathlibExt.Analysis.Scattering.CubeKornCorrection3D.hN_add_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeKornCorrection3D.hN_add_le

/-- info: 'MathlibExt.Analysis.Scattering.CubeKornCorrection3D.hN_sub_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeKornCorrection3D.hN_sub_comm

/-- info: 'MathlibExt.Analysis.Scattering.CubeKornCorrection3D.hN_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeKornCorrection3D.hN_mul_le

/-- info: 'MathlibExt.Analysis.Scattering.CubeKornCorrection3D.contDiff_kap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeKornCorrection3D.contDiff_kap

/-- info: 'MathlibExt.Analysis.Scattering.CubeKornCorrection3D.abs_kap_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeKornCorrection3D.abs_kap_le

/-- info: 'MathlibExt.Analysis.Scattering.CubeKornCorrection3D.exists_bound_deriv_transition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeKornCorrection3D.exists_bound_deriv_transition

/-- info: 'MathlibExt.Analysis.Scattering.CubeKornCorrection3D.exists_bound_fderiv_kap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeKornCorrection3D.exists_bound_fderiv_kap

/-- info: 'MathlibExt.Analysis.Scattering.CubeKornCorrection3D.contDiff_cutT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeKornCorrection3D.contDiff_cutT

/-- info: 'MathlibExt.Analysis.Scattering.CubeKornCorrection3D.cutT_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeKornCorrection3D.cutT_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.CubeKornCorrection3D.extR_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeKornCorrection3D.extR_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.CubeKornCorrection3D.cutT_eq_zero_of_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeKornCorrection3D.cutT_eq_zero_of_ne

/-- info: 'MathlibExt.Analysis.Scattering.CubeKornCorrection3D.hN_kap_extR_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeKornCorrection3D.hN_kap_extR_le

/-- info: 'MathlibExt.Analysis.Scattering.CubeKornCorrection3D.hN_cutT_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeKornCorrection3D.hN_cutT_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.CubeKornCorrection3D.contDiff_cutAll' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeKornCorrection3D.contDiff_cutAll

/-- info: 'MathlibExt.Analysis.Scattering.CubeKornCorrection3D.cutAll_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeKornCorrection3D.cutAll_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.CubeKornCorrection3D.hN_cutAll_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeKornCorrection3D.hN_cutAll_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.CubeKornCorrection3D.hN_outer_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeKornCorrection3D.hN_outer_le

/-- info: 'MathlibExt.Analysis.Scattering.CubeKornCorrection3D.strN_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeKornCorrection3D.strN_mono

/-- info: 'MathlibExt.Analysis.Scattering.CubeKornCorrection3D.exists_cube_correction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeKornCorrection3D.exists_cube_correction
