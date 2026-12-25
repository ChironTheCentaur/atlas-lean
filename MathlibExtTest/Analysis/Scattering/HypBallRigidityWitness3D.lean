/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HypBallRigidityWitness3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.HypBallRigidityWitness3D

/--
info: 'MathlibExt.Analysis.Scattering.HypBallRigidityWitness3D.isCometric_cometricH' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isCometric_cometricH

/--
info: 'MathlibExt.Analysis.Scattering.HypBallRigidityWitness3D.metricCLMH_comp_cometricH' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms metricCLMH_comp_cometricH

/--
info: 'MathlibExt.Analysis.Scattering.HypBallRigidityWitness3D.metricMat_zero_one' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms metricMat_zero_one

/--
info: 'MathlibExt.Analysis.Scattering.HypBallRigidityWitness3D.hyp_ball_rigidity_witness' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hyp_ball_rigidity_witness

/--
info: 'MathlibExt.Analysis.Scattering.HypBallRigidityWitness3D.local_boundary_rigidity_hyperbolic_ball_nonvacuous' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms local_boundary_rigidity_hyperbolic_ball_nonvacuous
