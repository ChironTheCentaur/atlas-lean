/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalSimpleFromConvex3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.ConformalMukhometov3D

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.isPolarConvexOn_of_strictlyConvex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isPolarConvexOn_of_strictlyConvex

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.isNonTrappingOn_of_isNonTrapping' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isNonTrappingOn_of_isNonTrapping

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.isSimpleOn_of_strictlyConvex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isSimpleOn_of_strictlyConvex

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.isStrictlyConvexBoundary_flat_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isStrictlyConvexBoundary_flat_ball

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMukhometov3D.mukhometov_conformal_rigidity_3D_noConjugatePoints' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mukhometov_conformal_rigidity_3D_noConjugatePoints
