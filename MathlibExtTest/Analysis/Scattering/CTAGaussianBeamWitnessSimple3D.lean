/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamWitnessSimple3D

set_option autoImplicit false

/-! # Tests for `CTAGaussianBeamWitnessSimple3D`

Axiom guards for the main results.
-/

open MathlibExt.Analysis.Scattering.CTAGaussianBeamWitnessSimple3D
open MathlibExt.Analysis.Scattering.NonVacuousDKSUAnisotropicCalderon3D

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamWitnessSimple3D.traj_hasDerivAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms traj_hasDerivAt

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamWitnessSimple3D.bracket_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bracket_pos

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamWitnessSimple3D.bracket_zero_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bracket_zero_ge

/--
info: 'MathlibExt.Analysis.Scattering.NonVacuousDKSUAnisotropicCalderon3D.boundedHypConfFactor_vecField_boundedContDiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boundedHypConfFactor_vecField_boundedContDiff

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamWitnessSimple3D.boundedHypConfFactor_hasSimpleExitSegments' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boundedHypConfFactor_hasSimpleExitSegments

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamWitnessSimple3D.dksu_curved_witness_calderon_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dksu_curved_witness_calderon_3D

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamWitnessSimple3D.dksu_curved_witness_nonvacuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dksu_curved_witness_nonvacuous
