/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCrossWitness3D

set_option autoImplicit false

/-! # Tests for `CTAGaussianBeamSelfCrossWitness3D`

Axiom guards for the self-crossing cone-lens witness and the capstone run on it.
-/

open MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCrossWitness3D

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCrossWitness3D.coneMu_contDiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCrossWitness3D.coneMu_contDiff

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCrossWitness3D.coneMu_eq_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCrossWitness3D.coneMu_eq_log

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCrossWitness3D.d2_coneFactor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCrossWitness3D.d2_coneFactor

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCrossWitness3D.gaussCurv2D_coneFactor_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCrossWitness3D.gaussCurv2D_coneFactor_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCrossWitness3D.coneFactor_vecField_boundedContDiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCrossWitness3D.coneFactor_vecField_boundedContDiff

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCrossWitness3D.cone_traj_hasDerivAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCrossWitness3D.cone_traj_hasDerivAt

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCrossWitness3D.cone_far' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCrossWitness3D.cone_far

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCrossWitness3D.coneFactor_uniform_escape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCrossWitness3D.coneFactor_uniform_escape

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCrossWitness3D.coneFactor_nonTrappingExit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCrossWitness3D.coneFactor_nonTrappingExit

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCrossWitness3D.coneFactor_convex_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCrossWitness3D.coneFactor_convex_square

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCrossWitness3D.coneGeod_hasDerivAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCrossWitness3D.coneGeod_hasDerivAt

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCrossWitness3D.coneFactor_selfCrossing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCrossWitness3D.coneFactor_selfCrossing

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCrossWitness3D.coneFactor_flow_hypotheses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCrossWitness3D.coneFactor_flow_hypotheses

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCrossWitness3D.dksu_curved_selfcross_witness_calderon_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCrossWitness3D.dksu_curved_selfcross_witness_calderon_3D

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCrossWitness3D.dksu_curved_selfcross_witness_nonvacuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAGaussianBeamSelfCrossWitness3D.dksu_curved_selfcross_witness_nonvacuous
