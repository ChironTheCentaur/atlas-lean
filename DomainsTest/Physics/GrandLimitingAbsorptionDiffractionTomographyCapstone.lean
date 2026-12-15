/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import Domains.Physics.GrandLimitingAbsorptionDiffractionTomographyCapstone

/-!
# Tests for `Domains.Physics.GrandLimitingAbsorptionDiffractionTomographyCapstone`
-/

open Domains.Physics.GrandLimitingAbsorptionDiffractionTomographyCapstone

/--
info: 'Domains.Physics.GrandLimitingAbsorptionDiffractionTomographyCapstone.twoViewBlindCone_spatialArray_zeroHyp_package' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoViewBlindCone_spatialArray_zeroHyp_package

/--
info: 'Domains.Physics.GrandLimitingAbsorptionDiffractionTomographyCapstone.limitingAbsorption_and_dampingAnnealing_3D_package' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms limitingAbsorption_and_dampingAnnealing_3D_package

/--
info: 'Domains.Physics.GrandLimitingAbsorptionDiffractionTomographyCapstone.multiAngle_limitingAbsorption_and_twoPhase_package' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiAngle_limitingAbsorption_and_twoPhase_package

/--
info: 'Domains.Physics.GrandLimitingAbsorptionDiffractionTomographyCapstone.crnt_highDim_gac_to_twoPhase_undamped_helmholtz3D_tracking' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crnt_highDim_gac_to_twoPhase_undamped_helmholtz3D_tracking

/--
info: 'Domains.Physics.GrandLimitingAbsorptionDiffractionTomographyCapstone.atlas_grand_limitingAbsorption_diffractionTomography_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms atlas_grand_limitingAbsorption_diffractionTomography_capstone
