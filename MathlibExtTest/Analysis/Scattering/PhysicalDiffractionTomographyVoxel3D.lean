/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyVoxel3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyVoxel3D`

Axiom hygiene checks: every theorem depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.PhysicalDiffractionTomographyVoxel3D

open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyVoxel3D

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyVoxel3D.physical_born_branch_voxelClass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_born_branch_voxelClass

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyVoxel3D.physical_born_branch_voxelClass_of_ewald' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_born_branch_voxelClass_of_ewald

end MathlibExtTest.Analysis.Scattering.PhysicalDiffractionTomographyVoxel3D
