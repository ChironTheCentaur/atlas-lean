/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LocalBoundaryRigidityHypBallFinal3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.LocalBoundaryRigidityHypBallFinal3D

/--
info: 'MathlibExt.Analysis.Scattering.LocalBoundaryRigidityHypBallFinal3D.noConjugateNearHyp_hyp' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms noConjugateNearHyp_hyp

/--
info: 'MathlibExt.Analysis.Scattering.LocalBoundaryRigidityHypBallFinal3D.local_boundary_rigidity_hyperbolic_ball_final' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms local_boundary_rigidity_hyperbolic_ball_final

/--
info: 'MathlibExt.Analysis.Scattering.LocalBoundaryRigidityHypBallFinal3D.local_boundary_rigidity_hyperbolic_ball_final_nonvacuous' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms local_boundary_rigidity_hyperbolic_ball_final_nonvacuous
