/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalFlatWitness3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.ConformalMukhometov3D

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.flat_expPolar_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms flat_expPolar_eq

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.noConjugatePointsOn_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noConjugatePointsOn_flat

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.ball_eq_setOf_sq_sub_sq_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ball_eq_setOf_sq_sub_sq_neg

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.closure_openCube_subset_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms closure_openCube_subset_ball

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.ball_subset_openCube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ball_subset_openCube

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.flat_ball_isRigidityInstance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms flat_ball_isRigidityInstance

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.mukhometov_conformal_rigidity_3D_flat_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mukhometov_conformal_rigidity_3D_flat_ball
