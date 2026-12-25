/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoundaryRigidityExample3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.BoundaryRigidityExample3D

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryRigidityExample3D.shiftC_apply_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shiftC_apply_zero

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryRigidityExample3D.contDiff_shearS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contDiff_shearS

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryRigidityExample3D.fderiv_shearS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_shearS

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryRigidityExample3D.isSimplyConnected_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isSimplyConnected_ball

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryRigidityExample3D.exists_nontrivial_instance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_nontrivial_instance
