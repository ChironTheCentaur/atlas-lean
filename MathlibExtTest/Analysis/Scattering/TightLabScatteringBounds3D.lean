/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.TightLabScatteringBounds3D

/-!
# Tests and axiom guards for `TightLabScatteringBounds3D` (AH9)
-/

@[expose] public section

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.TightLabScatteringBounds3D

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBounds3D.abs_deriv_smoothTransition_le_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_deriv_smoothTransition_le_three

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBounds3D.abs_deriv_deriv_smoothTransition_le_sixty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_deriv_deriv_smoothTransition_le_sixty

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBounds3D.explicitResolventBound_le_tightElem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms explicitResolventBound_le_tightElem

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBounds3D.tightElemResolventBound3D_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tightElemResolventBound3D_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBounds3D.lintegral_eNorm_helmholtzGreen3D_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_eNorm_helmholtzGreen3D_ball

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBounds3D.norm_helmholtzVolumeBilin_lInf_le_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_helmholtzVolumeBilin_lInf_le_tight

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBounds3D.isUnit_and_norm_lsResolvent_le_tight_nearPassive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_and_norm_lsResolvent_le_tight_nearPassive

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBounds3D.isUnit_and_norm_lsResolvent_le_tight_nearDamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_and_norm_lsResolvent_le_tight_nearDamped

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBounds3D.norm_farField_sub_born_sub_le_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farField_sub_born_sub_le_tight

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBounds3D.tight_highFreq_born_sobolev_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tight_highFreq_born_sobolev_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBounds3D.tight_schrodinger_optFreq_holder_collapse_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tight_schrodinger_optFreq_holder_collapse_3D

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBounds3D.lab_benchmark_k10_delta1e3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lab_benchmark_k10_delta1e3

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBounds3D.lab_benchmark_k20_delta1e3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lab_benchmark_k20_delta1e3

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBounds3D.lab_benchmark_schrodinger_delta1e3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lab_benchmark_schrodinger_delta1e3

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBounds3D.tight_lab_scattering_bounds_3D_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tight_lab_scattering_bounds_3D_capstone
