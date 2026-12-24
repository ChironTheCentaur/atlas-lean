/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GluedDomainAlessandrini3D

/-!
# Axiom Verification for `GluedDomainAlessandrini3D` (`AH91-F` rung 2)
-/

set_option autoImplicit false

namespace MathlibExtTest.Analysis.Scattering.GluedDomainAlessandrini3D

open MathlibExt.Analysis.Scattering.GluedDomainAlessandrini3D

/-- info: 'MathlibExt.Analysis.Scattering.GluedDomainAlessandrini3D.cgo_fin_quasimode_exists_pot_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms cgo_fin_quasimode_exists_pot_3D

/-- info: 'MathlibExt.Analysis.Scattering.GluedDomainAlessandrini3D.schrodFormDom_embH1Dom_eq_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms schrodFormDom_embH1Dom_eq_inner

/-- info: 'MathlibExt.Analysis.Scattering.GluedDomainAlessandrini3D.exists_correction_of_wellPosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_correction_of_wellPosed

/-- info: 'MathlibExt.Analysis.Scattering.GluedDomainAlessandrini3D.alessandrini_estimate_schrod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms alessandrini_estimate_schrod

/-- info: 'MathlibExt.Analysis.Scattering.GluedDomainAlessandrini3D.norm_integral_pair_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_integral_pair_le

/-- info: 'MathlibExt.Analysis.Scattering.GluedDomainAlessandrini3D.integral_norm_sq_cgoFinWave_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integral_norm_sq_cgoFinWave_le

/-- info: 'MathlibExt.Analysis.Scattering.GluedDomainAlessandrini3D.integral_exp_eq_zero_of_hasEqualWeakH1DtNDom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integral_exp_eq_zero_of_hasEqualWeakH1DtNDom

/-- info: 'MathlibExt.Analysis.Scattering.GluedDomainAlessandrini3D.memLp_real_of_gluedRegular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms memLp_real_of_gluedRegular

/-- info: 'MathlibExt.Analysis.Scattering.GluedDomainAlessandrini3D.hasEqualWeakH1DtNDom_of_gluedSchrodData_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hasEqualWeakH1DtNDom_of_gluedSchrodData_eq

/-- info: 'MathlibExt.Analysis.Scattering.GluedDomainAlessandrini3D.fourier_contrastExt_eq_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fourier_contrastExt_eq_integral

/-- info: 'MathlibExt.Analysis.Scattering.GluedDomainAlessandrini3D.alessandriniFourierOnGlued_of_weakDtN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms alessandriniFourierOnGlued_of_weakDtN

/-- info: 'MathlibExt.Analysis.Scattering.GluedDomainAlessandrini3D.fullDataStepReg_of_weakDtN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fullDataStepReg_of_weakDtN

/-- info: 'MathlibExt.Analysis.Scattering.GluedDomainAlessandrini3D.fullDataStepReg_gluedWeakInterface' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fullDataStepReg_gluedWeakInterface

end MathlibExtTest.Analysis.Scattering.GluedDomainAlessandrini3D
