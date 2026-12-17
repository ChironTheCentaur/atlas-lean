/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D`

Axiom hygiene checks for the physical 3D diffraction tomography capstone.
-/

namespace MathlibExtTest.Analysis.Scattering.PhysicalDiffractionTomography3D

open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D.isPassiveL2_lInfToSupportedL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isPassiveL2_lInfToSupportedL2

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D.totalField_eq_add_of_isUnit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms totalField_eq_add_of_isUnit

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D.eq_totalField_of_isUnit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_totalField_of_isUnit

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D.totalField_distributional_pde_of_isUnit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms totalField_distributional_pde_of_isUnit

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D.multiAngle_totalField_eq_totalField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiAngle_totalField_eq_totalField

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D.multiAngle_forwardMap_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiAngle_forwardMap_eq

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D.physical_diffraction_tomography_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_diffraction_tomography_3D

end MathlibExtTest.Analysis.Scattering.PhysicalDiffractionTomography3D
