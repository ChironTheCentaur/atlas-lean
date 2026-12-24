/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FourierGaugeDefect3D

/-!
# Axiom Verification for `FourierGaugeDefect3D` (AH79B rung 5)
-/

/-- info: 'MathlibExt.Analysis.Scattering.FourierGaugeDefect3D.norm_coord_mul_wv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierGaugeDefect3D.norm_coord_mul_wv_le

/-- info: 'MathlibExt.Analysis.Scattering.FourierGaugeDefect3D.norm_gaugeSym_wv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierGaugeDefect3D.norm_gaugeSym_wv_le

/-- info: 'MathlibExt.Analysis.Scattering.FourierGaugeDefect3D.continuous_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierGaugeDefect3D.continuous_fourier

/-- info: 'MathlibExt.Analysis.Scattering.FourierGaugeDefect3D.aestronglyMeasurable_gaugeSym' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierGaugeDefect3D.aestronglyMeasurable_gaugeSym

/-- info: 'MathlibExt.Analysis.Scattering.FourierGaugeDefect3D.eLpNorm_gaugeSym_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierGaugeDefect3D.eLpNorm_gaugeSym_le

/-- info: 'MathlibExt.Analysis.Scattering.FourierGaugeDefect3D.eLpNorm_defect_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierGaugeDefect3D.eLpNorm_defect_le

/-- info: 'MathlibExt.Analysis.Scattering.FourierGaugeDefect3D.defect_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierGaugeDefect3D.defect_sub

/-- info: 'MathlibExt.Analysis.Scattering.FourierGaugeDefect3D.fourierInv_eq_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierGaugeDefect3D.fourierInv_eq_comp

/-- info: 'MathlibExt.Analysis.Scattering.FourierGaugeDefect3D.eLpNorm_fourierInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierGaugeDefect3D.eLpNorm_fourierInv

/-- info: 'MathlibExt.Analysis.Scattering.FourierGaugeDefect3D.integrable_gaugeSym' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierGaugeDefect3D.integrable_gaugeSym

/-- info: 'MathlibExt.Analysis.Scattering.FourierGaugeDefect3D.memLp_qv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierGaugeDefect3D.memLp_qv

/-- info: 'MathlibExt.Analysis.Scattering.FourierGaugeDefect3D.memLp_Vc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierGaugeDefect3D.memLp_Vc

/-- info: 'MathlibExt.Analysis.Scattering.FourierGaugeDefect3D.sub_symTr_fderiv_Vc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierGaugeDefect3D.sub_symTr_fderiv_Vc

/-- info: 'MathlibExt.Analysis.Scattering.FourierGaugeDefect3D.eLpNorm_fourierInv_defect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierGaugeDefect3D.eLpNorm_fourierInv_defect

/-- info: 'MathlibExt.Analysis.Scattering.FourierGaugeDefect3D.exists_potential_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierGaugeDefect3D.exists_potential_residual

/-- info: 'MathlibExt.Analysis.Scattering.FourierGaugeDefect3D.le_eN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierGaugeDefect3D.le_eN

/-- info: 'MathlibExt.Analysis.Scattering.FourierGaugeDefect3D.continuous_phi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierGaugeDefect3D.continuous_phi

/-- info: 'MathlibExt.Analysis.Scattering.FourierGaugeDefect3D.str_eq_phi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierGaugeDefect3D.str_eq_phi

/-- info: 'MathlibExt.Analysis.Scattering.FourierGaugeDefect3D.norm_phi_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierGaugeDefect3D.norm_phi_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.FourierGaugeDefect3D.exists_gauge_approx_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierGaugeDefect3D.exists_gauge_approx_smooth
