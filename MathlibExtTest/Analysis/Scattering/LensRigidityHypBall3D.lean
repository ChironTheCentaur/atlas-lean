/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LensRigidityHypBall3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.LensRigidityHypBall3D

/--
info: 'MathlibExt.Analysis.Scattering.LensRigidityHypBall3D.riemDist_eq_of_sameLensData_hyp' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms riemDist_eq_of_sameLensData_hyp

/--
info: 'MathlibExt.Analysis.Scattering.LensRigidityHypBall3D.sameLensData_of_riemDist_eq_hyp' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sameLensData_of_riemDist_eq_hyp

/--
info: 'MathlibExt.Analysis.Scattering.LensRigidityHypBall3D.local_lens_rigidity_hyperbolic_ball' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms local_lens_rigidity_hyperbolic_ball

/--
info: 'MathlibExt.Analysis.Scattering.LensRigidityHypBall3D.local_lens_rigidity_hyperbolic_ball_nonvacuous' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms local_lens_rigidity_hyperbolic_ball_nonvacuous
