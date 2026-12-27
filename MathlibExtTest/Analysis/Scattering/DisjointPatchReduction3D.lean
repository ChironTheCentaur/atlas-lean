/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.DisjointPatchReduction3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

/-! Test twin of `DisjointPatchReduction3D`: the reduction, re-applied, and its axioms. -/

example (hA : UnboundedMagStabThmA) : UnboundedMagPatchStabV2 :=
  MathlibExt.Analysis.Scattering.DisjointPatchReduction3D.patchStabV2_of_thmA hA

/--
info: 'MathlibExt.Analysis.Scattering.DisjointPatchReduction3D.patchStabV2_of_thmA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DisjointPatchReduction3D.patchStabV2_of_thmA

/--
info: 'MathlibExt.Analysis.Scattering.DisjointPatchReduction3D.pass_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DisjointPatchReduction3D.pass_two
