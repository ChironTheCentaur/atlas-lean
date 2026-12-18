/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex

/-!
# Weyl representation of the damped 2D Green function, complex `α`: API checks

Every theorem of `DampedGreenAngularSpectrum2DComplex` uses only the standard axioms.
-/

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.rate2C_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.rate2C_sq

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.rate2C_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.rate2C_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.re_rate2C_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.re_rate2C_sq

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.re_rate2C_sq_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.re_rate2C_sq_ge

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.re_rate2C_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.re_rate2C_ge

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.re_rate2C_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.re_rate2C_pos

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.rate2C_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.rate2C_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.differentiableAt_rate2C' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.differentiableAt_rate2C

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.abs_le_norm_pt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.abs_le_norm_pt

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.abs_le_norm_pt'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.abs_le_norm_pt'

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.norm_dampedGreen2D_pt_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.norm_dampedGreen2D_pt_le

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.integrable_exp_neg_mul_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.integrable_exp_neg_mul_norm

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.integrable_expAbsBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.integrable_expAbsBound

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.angularSpectrum2DC_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.angularSpectrum2DC_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.measurable_dampedGreen2D_pt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.measurable_dampedGreen2D_pt

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.differentiableAt_fourier_dampedGreen2D_pt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.differentiableAt_fourier_dampedGreen2D_pt

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.differentiableAt_angularSpectrum2DC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.differentiableAt_angularSpectrum2DC

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.fourier_dampedGreen2D_ptC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.fourier_dampedGreen2D_ptC

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.integrable_dampedGreen2D_ptC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.integrable_dampedGreen2D_ptC

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.continuous_dampedGreen2D_ptC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.continuous_dampedGreen2D_ptC

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.norm_angularSpectrum2DC_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.norm_angularSpectrum2DC_le

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.integrable_angularSpectrum2DC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.integrable_angularSpectrum2DC

/--
info: 'MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.dampedGreen2D_pt_eq_integral_angularSpectrum2DC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex.dampedGreen2D_pt_eq_integral_angularSpectrum2DC
