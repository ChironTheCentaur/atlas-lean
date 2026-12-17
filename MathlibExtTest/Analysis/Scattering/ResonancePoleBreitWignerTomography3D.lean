/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D

/-!
# Resonance Poles and Breit–Wigner Tomography: API Checks

Verifies every theorem of `MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D` and confirms each depends only on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.ResonancePoleBreitWignerTomography3D

open MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.pole_re' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pole_re

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.pole_im' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pole_im

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.pole_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pole_eq

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.pole_im_neg_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pole_im_neg_iff

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.normSq_sub_pole' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normSq_sub_pole

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.denom_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms denom_pos

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.sub_pole_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sub_pole_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.lorentz_eq_normSq_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lorentz_eq_normSq_inv

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.lorentz_center' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lorentz_center

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.lorentz_le_center' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lorentz_le_center

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.lorentz_lt_center' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lorentz_lt_center

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.lorentz_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lorentz_pos

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.lorentz_add_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lorentz_add_half

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.lorentz_sub_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lorentz_sub_half

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.lorentz_half_le_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lorentz_half_le_iff

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.pole_sub_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pole_sub_conj

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.sMatrix_eq_one_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sMatrix_eq_one_sub

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.norm_sMatrix_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sMatrix_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.sMatrix_conj_pole' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sMatrix_conj_pole

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.tAmp_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tAmp_eq

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.normSq_tAmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normSq_tAmp

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.normSq_tAmp_center' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normSq_tAmp_center

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.normSq_tAmp_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normSq_tAmp_le_one

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.crossSection_breitWigner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crossSection_breitWigner

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.crossSection_le_unitarity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crossSection_le_unitarity

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.crossSection_center' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crossSection_center

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.slope_quadratic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms slope_quadratic

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.coef_quadratic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coef_quadratic

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.inv_lorentz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inv_lorentz

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.recCoefs_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms recCoefs_exact

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.recover_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms recover_exact

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.params_unique_of_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms params_unique_of_three

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.two_samples_not_enough' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_samples_not_enough

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.poleOfTwo_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms poleOfTwo_eq

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.residueOfTwo_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms residueOfTwo_eq

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.pole_recovered_from_tAmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pole_recovered_from_tAmp

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.reducedCross_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reducedCross_eq

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.crossSection_recover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crossSection_recover

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.continuous_coefA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_coefA

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.continuous_coefB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_coefB

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.continuous_coefC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_coefC

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.continuousAt_inv3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuousAt_inv3

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.continuousAt_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuousAt_recovery

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.recovery_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms recovery_stable

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.abs_inv_sub_inv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_inv_sub_inv_le

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.coefA_eq_weights' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coefA_eq_weights

/--
info: 'MathlibExt.Analysis.Scattering.ResonancePoleBreitWignerTomography3D.abs_coefA_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_coefA_sub_le

end MathlibExtTest.Analysis.Scattering.ResonancePoleBreitWignerTomography3D
