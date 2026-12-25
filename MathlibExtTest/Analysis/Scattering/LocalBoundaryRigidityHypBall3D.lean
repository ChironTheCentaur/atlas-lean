/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LocalBoundaryRigidityHypBall3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.LocalBoundaryRigidityHypBall3D

/--
info: 'MathlibExt.Analysis.Scattering.LocalBoundaryRigidityHypBall3D.matrix_eq_exp_of_mulVec' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms matrix_eq_exp_of_mulVec

/--
info: 'MathlibExt.Analysis.Scattering.LocalBoundaryRigidityHypBall3D.gaugedTensorH_eq_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gaugedTensorH_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.LocalBoundaryRigidityHypBall3D.hypGauge_eq_self' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hypGauge_eq_self

/--
info: 'MathlibExt.Analysis.Scattering.LocalBoundaryRigidityHypBall3D.gauge_confined_hyp' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gauge_confined_hyp

/--
info: 'MathlibExt.Analysis.Scattering.LocalBoundaryRigidityHypBall3D.gaugedTensorH_cutGauge_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gaugedTensorH_cutGauge_eq

/--
info: 'MathlibExt.Analysis.Scattering.LocalBoundaryRigidityHypBall3D.local_boundary_rigidity_hyperbolic_ball' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms local_boundary_rigidity_hyperbolic_ball

/--
info: 'MathlibExt.Analysis.Scattering.LocalBoundaryRigidityHypBall3D.gaugeSmallnessHypBall' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gaugeSmallnessHypBall

/--
info: 'MathlibExt.Analysis.Scattering.LocalBoundaryRigidityHypBall3D.local_boundary_rigidity_hyperbolic_ball_of_noConj' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms local_boundary_rigidity_hyperbolic_ball_of_noConj
