/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoundaryRigidityGlobal3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.BoundaryRigidityGlobal3D

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryRigidityGlobal3D.shiftC_apply_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shiftC_apply_ne

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryRigidityGlobal3D.isCometric_shiftM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isCometric_shiftM

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryRigidityGlobal3D.riemDist_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms riemDist_shift

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryRigidityGlobal3D.shift_apply_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shift_apply_zero

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryRigidityGlobal3D.shift_apply_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shift_apply_ne

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryRigidityGlobal3D.exists_isometry_of_riemDist_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_isometry_of_riemDist_eq
