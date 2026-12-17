/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyGeneric3D

/-!
# Axiom-Hygiene Tests for `PhysicalDiffractionTomographyGeneric3D`

Verifies that every theorem of the active-media (non-passive) physical capstone
module depends solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.PhysicalDiffractionTomographyGeneric3D

open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyGeneric3D

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyGeneric3D.multiAngle_forwardMap_eq_of_small' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiAngle_forwardMap_eq_of_small

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyGeneric3D.physical_born_branch_generic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_born_branch_generic

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyGeneric3D.physical_diffraction_tomography_3D_generic_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_diffraction_tomography_3D_generic_L2

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyGeneric3D.physical_planeWave_uniqueness_3D_band_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_planeWave_uniqueness_3D_band_L2

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyGeneric3D.physical_born_branch_voxelClass_generic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_born_branch_voxelClass_generic

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyGeneric3D.physical_born_branch_voxelClass_of_ewald_generic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_born_branch_voxelClass_of_ewald_generic

end MathlibExtTest.Analysis.Scattering.PhysicalDiffractionTomographyGeneric3D
