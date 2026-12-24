/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SlabFaceAssembly3D

open MathlibExt.Analysis.Scattering.SlabFaceAssembly3D

/--
info: 'MathlibExt.Analysis.Scattering.SlabFaceAssembly3D.exists_slab_rep_face_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_slab_rep_face_bound

/--
info: 'MathlibExt.Analysis.Scattering.SlabFaceAssembly3D.norm_patchTest_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_patchTest_le

/--
info: 'MathlibExt.Analysis.Scattering.SlabFaceAssembly3D.slabRepConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms slabRepConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.SlabFaceAssembly3D.contDiff_patchTest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_patchTest

/--
info: 'MathlibExt.Analysis.Scattering.SlabFaceAssembly3D.patchTest_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms patchTest_eq_zero
