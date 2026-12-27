/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.DisjointPatchStability3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

/-! Test twin of `DisjointPatchStability3D`: the statement, re-applied, and its axioms. -/

example : UnboundedMagPatchStabV2 :=
  MathlibExt.Analysis.Scattering.DisjointPatchStability3D.unboundedMagPatchStabV2

/--
info: 'MathlibExt.Analysis.Scattering.DisjointPatchStability3D.unboundedMagPatchStabV2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DisjointPatchStability3D.unboundedMagPatchStabV2
