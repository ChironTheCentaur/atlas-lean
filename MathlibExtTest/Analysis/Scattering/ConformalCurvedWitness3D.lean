/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalCurvedWitness3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.ConformalMukhometov3D

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.isStrictlyConvexBoundary_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isStrictlyConvexBoundary_ball

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.isNonTrapping_of_small_gradient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isNonTrapping_of_small_gradient

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.bowl_isStrictlyConvexBoundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bowl_isStrictlyConvexBoundary

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.bowl_isNonTrapping' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bowl_isNonTrapping

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.bowl_geodesic_curved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bowl_geodesic_curved

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.mukhometov_conformal_rigidity_3D_curved_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mukhometov_conformal_rigidity_3D_curved_ball
