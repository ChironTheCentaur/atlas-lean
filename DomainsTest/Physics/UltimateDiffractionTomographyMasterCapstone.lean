/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import Domains.Physics.UltimateDiffractionTomographyMasterCapstone

/-!
# Verification Tests for `Domains.Physics.UltimateDiffractionTomographyMasterCapstone`
-/

open Domains.Physics.UltimateDiffractionTomographyMasterCapstone

/--
info: 'Domains.Physics.UltimateDiffractionTomographyMasterCapstone.dampedSommerfeld_and_exteriorLimitingAbsorption_3D_package' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dampedSommerfeld_and_exteriorLimitingAbsorption_3D_package

/--
info: 'Domains.Physics.UltimateDiffractionTomographyMasterCapstone.absorbingStabilityBall_and_zeroHypTwoPhase_package' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms absorbingStabilityBall_and_zeroHypTwoPhase_package

/--
info: 'Domains.Physics.UltimateDiffractionTomographyMasterCapstone.nonlinearOpticalTheorem_reciprocity_and_noInvisibility_3D_package' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonlinearOpticalTheorem_reciprocity_and_noInvisibility_3D_package

/--
info: 'Domains.Physics.UltimateDiffractionTomographyMasterCapstone.exists_zeroHyp_twoPhase_undamped_witness_with_optical_reciprocity_extinction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_zeroHyp_twoPhase_undamped_witness_with_optical_reciprocity_extinction

/--
info: 'Domains.Physics.UltimateDiffractionTomographyMasterCapstone.atlas_ultimate_diffractionTomography_master_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms atlas_ultimate_diffractionTomography_master_capstone
