/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScalarGaugeSymbol3D

/-!
# Axiom Verification for `ScalarGaugeSymbol3D` (AH79B rung 6)
-/

/-- info: 'MathlibExt.Analysis.Scattering.ScalarGaugeSymbol3D.scl_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ScalarGaugeSymbol3D.scl_eq

/-- info: 'MathlibExt.Analysis.Scattering.ScalarGaugeSymbol3D.sq_mul_scl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ScalarGaugeSymbol3D.sq_mul_scl

/-- info: 'MathlibExt.Analysis.Scattering.ScalarGaugeSymbol3D.norm_scl_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ScalarGaugeSymbol3D.norm_scl_le

/-- info: 'MathlibExt.Analysis.Scattering.ScalarGaugeSymbol3D.continuousAt_scl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ScalarGaugeSymbol3D.continuousAt_scl

/-- info: 'MathlibExt.Analysis.Scattering.ScalarGaugeSymbol3D.aestronglyMeasurable_scl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ScalarGaugeSymbol3D.aestronglyMeasurable_scl

/-- info: 'MathlibExt.Analysis.Scattering.ScalarGaugeSymbol3D.coord_eq_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ScalarGaugeSymbol3D.coord_eq_inner

/-- info: 'MathlibExt.Analysis.Scattering.ScalarGaugeSymbol3D.fderiv2_fourierInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ScalarGaugeSymbol3D.fderiv2_fourierInv

/-- info: 'MathlibExt.Analysis.Scattering.ScalarGaugeSymbol3D.eq_zero_of_affine_ray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ScalarGaugeSymbol3D.eq_zero_of_affine_ray

/-- info: 'MathlibExt.Analysis.Scattering.ScalarGaugeSymbol3D.integrable_pow_mul_scl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ScalarGaugeSymbol3D.integrable_pow_mul_scl

/-- info: 'MathlibExt.Analysis.Scattering.ScalarGaugeSymbol3D.fderiv2_scl_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ScalarGaugeSymbol3D.fderiv2_scl_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.ScalarGaugeSymbol3D.fourierInv_scl_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ScalarGaugeSymbol3D.fourierInv_scl_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.ScalarGaugeSymbol3D.conj_fourier_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ScalarGaugeSymbol3D.conj_fourier_real

/-- info: 'MathlibExt.Analysis.Scattering.ScalarGaugeSymbol3D.conj_scl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ScalarGaugeSymbol3D.conj_scl

/-- info: 'MathlibExt.Analysis.Scattering.ScalarGaugeSymbol3D.conj_fourierInv_scl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ScalarGaugeSymbol3D.conj_fourierInv_scl

/-- info: 'MathlibExt.Analysis.Scattering.ScalarGaugeSymbol3D.exists_scalar_part' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ScalarGaugeSymbol3D.exists_scalar_part
