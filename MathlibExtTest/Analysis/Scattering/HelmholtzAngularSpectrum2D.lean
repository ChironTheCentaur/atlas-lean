/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D

/-!
# Weyl representation of the outgoing 2D Green function: API checks

Every theorem of `HelmholtzAngularSpectrum2D` uses only the standard axioms.
-/

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.rate02_re' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.rate02_re

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.rate02_im' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.rate02_im

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.rate02_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.rate02_sq

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.norm_rate02' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.norm_rate02

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.rate02_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.rate02_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.quadric2_im' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.quadric2_im

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.quadric2_re' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.quadric2_re

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.rate2C_re_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.rate2C_re_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.rate2C_im_nonpos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.rate2C_im_nonpos

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.norm_rate2C_sub_rate02_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.norm_rate2C_sub_rate02_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.tendsto_rate2C' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.tendsto_rate2C

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.abs_le_norm_quadric2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.abs_le_norm_quadric2

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.norm_rate2C_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.norm_rate2C_ge

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.re_rate2C_ge_rate02' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.re_rate2C_ge_rate02

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.norm_angularSpectrum2DC_le_helmholtzBound2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.norm_angularSpectrum2DC_le_helmholtzBound2D

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.norm_angularSpectrum02' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.norm_angularSpectrum02

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.ae_ne_ewald2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.ae_ne_ewald2

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.helmholtzBound2D_eq_radial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.helmholtzBound2D_eq_radial

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.integrableOn_inv_sqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.integrableOn_inv_sqrt

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.integrableOn_radial0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.integrableOn_radial0

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.integrable_helmholtzBound2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.integrable_helmholtzBound2D

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.integrable_angularSpectrum02' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.integrable_angularSpectrum02

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.tendsto_angularSpectrum2DC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.tendsto_angularSpectrum2DC

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.green2D_pt_eq_integral_angularSpectrum02' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D.green2D_pt_eq_integral_angularSpectrum02
