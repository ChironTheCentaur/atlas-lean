/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D

/-!
# Weak `∂` of the Cauchy transform is the Beurling transform: API Checks

Verifies every theorem of `MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D` and confirms
they depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.BukhgeimCauchyBeurling2D

open MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.beurlingTrunc_comp_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.beurlingTrunc_comp_add

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.beurlingTransform_comp_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.beurlingTransform_comp_add

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.polar_integrand_dz_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.polar_integrand_dz_eq

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.hasDerivAt_exp_neg_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.hasDerivAt_exp_neg_two

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.exp_neg_two_pi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.exp_neg_two_pi

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.integral_exp_neg_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.integral_exp_neg_two

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.integral_exp_mul_angular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.integral_exp_mul_angular

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.integral_radial_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.integral_radial_exp

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.integrable_dz_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.integrable_dz_div

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.integral_dz_div_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.integral_dz_div_sub

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.conj_fourier_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.conj_fourier_conj

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.integrable_fourier_of_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.integrable_fourier_of_smooth

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.integral_beurlingTransform_mul_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.integral_beurlingTransform_mul_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.integral_beurlingTransform_mul_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.integral_beurlingTransform_mul_comm

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.integral_beurlingTransform_mul_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.integral_beurlingTransform_mul_eq

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.integral_cauchyKernel_mul_dz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.integral_cauchyKernel_mul_dz

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.memLp_indicator_disc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.memLp_indicator_disc

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.integral_dbarInv_mul_dz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.integral_dbarInv_mul_dz

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.eLpNorm_beurlingTransform_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.eLpNorm_beurlingTransform_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.memLp_beurlingTransform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.memLp_beurlingTransform

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.dbarInv_weakDerivs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.dbarInv_weakDerivs

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.memLp_indicator_of_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.memLp_indicator_of_bound

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.dbarInv_weakDerivs_of_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D.dbarInv_weakDerivs_of_bound

end MathlibExtTest.Analysis.Scattering.BukhgeimCauchyBeurling2D
