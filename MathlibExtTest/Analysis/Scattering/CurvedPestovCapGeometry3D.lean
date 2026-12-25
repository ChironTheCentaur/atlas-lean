/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovCapGeometry3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.CurvedPestovCapGeometry3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovCapGeometry3D.contDiff_capFactor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_capFactor

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovCapGeometry3D.fderiv_capFactor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_capFactor

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovCapGeometry3D.convexFoliation_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms convexFoliation_cap

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovCapGeometry3D.strictlyConvexOver_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms strictlyConvexOver_cap
