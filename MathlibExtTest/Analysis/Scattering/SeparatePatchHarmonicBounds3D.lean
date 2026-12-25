/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D

/-! Axiom checks for `SeparatePatchHarmonicBounds3D` (separate-patch adjacent-face stability, rungs SS4-SS5). -/


/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.abs_le_of_harmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.abs_le_of_harmonic

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.abs_pd_le_norm_fderiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.abs_pd_le_norm_fderiv

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.abs_radK_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.abs_radK_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.continuous_radK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.continuous_radK

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.exists_lipschitz_radK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.exists_lipschitz_radK

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.fderiv_apply_eq_sum_pd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.fderiv_apply_eq_sum_pd

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.gradC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.gradC

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.gradC_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.gradC_nonneg

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.harmonicOnNhd_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.harmonicOnNhd_of

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.harmonic_mean_radK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.harmonic_mean_radK

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.harmonic_mean_radK'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.harmonic_mean_radK'

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.integrable_radK_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.integrable_radK_mul

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.integrable_radK_sub_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.integrable_radK_sub_mul

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.integral_abs_le_sqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.integral_abs_le_sqrt

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.integral_radK_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.integral_radK_eq

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.norm_fderiv_le_of_harmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.norm_fderiv_le_of_harmonic

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.norm_fderiv_le_of_harmonic_sup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.norm_fderiv_le_of_harmonic_sup

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.norm_iteratedFDeriv_le_of_harmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.norm_iteratedFDeriv_le_of_harmonic

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.norm_iteratedFDeriv_succ_le_sum_pd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.norm_iteratedFDeriv_succ_le_sum_pd

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.radInt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.radInt

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.radInt_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.radInt_pos

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.radK_eq_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.radK_eq_comp

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.radK_eq_zero_of_far' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.radK_eq_zero_of_far

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.radK_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.radK_le_one

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.radLip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.radLip

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.radLip_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.radLip_nonneg

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.unitVol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.unitVol

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.unitVol_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.unitVol_nonneg

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.volume_real_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D.volume_real_closedBall
