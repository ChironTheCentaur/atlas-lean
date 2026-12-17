/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.PhaselessHolographicTomography3D

/-!
# Phaseless Holographic 3D Tomography: API & Axiom Checks

Verifies the theorems of `MathlibExt.Analysis.Scattering.PhaselessHolographicTomography3D` and
confirms they depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.PhaselessHolographicTomography3D

open MathlibExt.Analysis.Scattering.PhaselessHolographicTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.PhaselessHolographicTomography3D.isPrimitiveRoot_refRoot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isPrimitiveRoot_refRoot

/--
info: 'MathlibExt.Analysis.Scattering.PhaselessHolographicTomography3D.norm_refRoot_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_refRoot_pow

/--
info: 'MathlibExt.Analysis.Scattering.PhaselessHolographicTomography3D.refRoot_pow_eq_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms refRoot_pow_eq_exp

/--
info: 'MathlibExt.Analysis.Scattering.PhaselessHolographicTomography3D.sum_geom_fin_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_geom_fin_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.PhaselessHolographicTomography3D.sum_refRoot_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_refRoot_pow

/--
info: 'MathlibExt.Analysis.Scattering.PhaselessHolographicTomography3D.sum_refRoot_pow_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_refRoot_pow_sq

/--
info: 'MathlibExt.Analysis.Scattering.PhaselessHolographicTomography3D.ofReal_holoIntensity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ofReal_holoIntensity

/--
info: 'MathlibExt.Analysis.Scattering.PhaselessHolographicTomography3D.holoIntensity_mul_refRoot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms holoIntensity_mul_refRoot

/--
info: 'MathlibExt.Analysis.Scattering.PhaselessHolographicTomography3D.holoDemod_holoIntensity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms holoDemod_holoIntensity

/--
info: 'MathlibExt.Analysis.Scattering.PhaselessHolographicTomography3D.holoDemod_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms holoDemod_sub

/--
info: 'MathlibExt.Analysis.Scattering.PhaselessHolographicTomography3D.norm_holoDemod_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_holoDemod_le

/--
info: 'MathlibExt.Analysis.Scattering.PhaselessHolographicTomography3D.norm_holoDemod_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_holoDemod_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.PhaselessHolographicTomography3D.refRoot_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms refRoot_two

/--
info: 'MathlibExt.Analysis.Scattering.PhaselessHolographicTomography3D.two_references_not_enough' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_references_not_enough

/--
info: 'MathlibExt.Analysis.Scattering.PhaselessHolographicTomography3D.circle_chords_orth_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms circle_chords_orth_core

/--
info: 'MathlibExt.Analysis.Scattering.PhaselessHolographicTomography3D.eq_of_holoIntensity_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_holoIntensity_three

/--
info: 'MathlibExt.Analysis.Scattering.PhaselessHolographicTomography3D.holoDemodFun_sub_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms holoDemodFun_sub_eq

/--
info: 'MathlibExt.Analysis.Scattering.PhaselessHolographicTomography3D.exists_phaseless_L2_estimate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_phaseless_L2_estimate

/--
info: 'MathlibExt.Analysis.Scattering.PhaselessHolographicTomography3D.phaseless_helmholtz3D_doublyTruncated_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phaseless_helmholtz3D_doublyTruncated_rate

/--
info: 'MathlibExt.Analysis.Scattering.PhaselessHolographicTomography3D.phaseless_bandlimited_L2_holder_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phaseless_bandlimited_L2_holder_stability

/--
info: 'MathlibExt.Analysis.Scattering.PhaselessHolographicTomography3D.norm_farFieldAmplitude3D_sub_born_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farFieldAmplitude3D_sub_born_le

/--
info: 'MathlibExt.Analysis.Scattering.PhaselessHolographicTomography3D.exists_smooth_phaseless_holography_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_smooth_phaseless_holography_witness

end MathlibExtTest.Analysis.Scattering.PhaselessHolographicTomography3D
