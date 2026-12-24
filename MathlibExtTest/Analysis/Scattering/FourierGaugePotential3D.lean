/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FourierGaugePotential3D

/-!
# Axiom Verification for `FourierGaugePotential3D` (AH79B rung 4c-1)
-/

/-- info: 'MathlibExt.Analysis.Scattering.FourierGaugePotential3D.fderiv_fourierInv_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierGaugePotential3D.fderiv_fourierInv_apply

/-- info: 'MathlibExt.Analysis.Scattering.FourierGaugePotential3D.integrable_pow_mul_of_le_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierGaugePotential3D.integrable_pow_mul_of_le_inv

/-- info: 'MathlibExt.Analysis.Scattering.FourierGaugePotential3D.fourier_facts_of_compactSupport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierGaugePotential3D.fourier_facts_of_compactSupport

/-- info: 'MathlibExt.Analysis.Scattering.FourierGaugePotential3D.sum_gaugeSym_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierGaugePotential3D.sum_gaugeSym_mul

/-- info: 'MathlibExt.Analysis.Scattering.FourierGaugePotential3D.wv_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierGaugePotential3D.wv_eq

/-- info: 'MathlibExt.Analysis.Scattering.FourierGaugePotential3D.norm_wv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierGaugePotential3D.norm_wv_le

/-- info: 'MathlibExt.Analysis.Scattering.FourierGaugePotential3D.integrable_pow_mul_qv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierGaugePotential3D.integrable_pow_mul_qv

/-- info: 'MathlibExt.Analysis.Scattering.FourierGaugePotential3D.contDiff_Vc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierGaugePotential3D.contDiff_Vc

/-- info: 'MathlibExt.Analysis.Scattering.FourierGaugePotential3D.tendsto_Vc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierGaugePotential3D.tendsto_Vc

/-- info: 'MathlibExt.Analysis.Scattering.FourierGaugePotential3D.fderiv_Vc_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierGaugePotential3D.fderiv_Vc_apply

/-- info: 'MathlibExt.Analysis.Scattering.FourierGaugePotential3D.symTr_fderiv_Vc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierGaugePotential3D.symTr_fderiv_Vc

/-- info: 'MathlibExt.Analysis.Scattering.FourierGaugePotential3D.fderiv_fderiv_eq_zero_of_killing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierGaugePotential3D.fderiv_fderiv_eq_zero_of_killing

/-- info: 'MathlibExt.Analysis.Scattering.FourierGaugePotential3D.eq_zero_of_fderiv_fderiv_eq_zero_ray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierGaugePotential3D.eq_zero_of_fderiv_fderiv_eq_zero_ray

/-- info: 'MathlibExt.Analysis.Scattering.FourierGaugePotential3D.eq_zero_off_box_of_killing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierGaugePotential3D.eq_zero_off_box_of_killing

/-- info: 'MathlibExt.Analysis.Scattering.FourierGaugePotential3D.exists_potential_of_fourierGauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierGaugePotential3D.exists_potential_of_fourierGauge

/-- info: 'MathlibExt.Analysis.Scattering.FourierGaugePotential3D.isGaugeField_of_fourierGauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FourierGaugePotential3D.isGaugeField_of_fourierGauge

