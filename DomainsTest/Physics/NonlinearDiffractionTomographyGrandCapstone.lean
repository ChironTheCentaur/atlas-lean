/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import Domains.Physics.NonlinearDiffractionTomographyGrandCapstone

/-!
# Tests for `Domains.Physics.NonlinearDiffractionTomographyGrandCapstone`

Axiom hygiene and regression checks for the all-dimension live CRNT-coupled hybrid Born–CGO
tomography theorems and the ultimate ATLAS six-pillars × closed-form nonlinear diffraction
tomography grand capstone.
-/

namespace DomainsTest.Physics.NonlinearDiffractionTomographyGrandCapstone

open Domains.Physics.NonlinearDiffractionTomographyGrandCapstone

/--
info: 'Domains.Physics.NonlinearDiffractionTomographyGrandCapstone.cube_subset_closedBall_sqrtD' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cube_subset_closedBall_sqrtD

/--
info: 'Domains.Physics.NonlinearDiffractionTomographyGrandCapstone.continuous_gladstoneDaleContrastLInfND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_gladstoneDaleContrastLInfND

/--
info: 'Domains.Physics.NonlinearDiffractionTomographyGrandCapstone.dynamicHybridNDTracking_of_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dynamicHybridNDTracking_of_tendsto

/--
info: 'Domains.Physics.NonlinearDiffractionTomographyGrandCapstone.crnt_highDim_gac_to_hybridND_tomography' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crnt_highDim_gac_to_hybridND_tomography

/--
info: 'Domains.Physics.NonlinearDiffractionTomographyGrandCapstone.crnt_finrank_le_four_to_hybridND_tomography' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crnt_finrank_le_four_to_hybridND_tomography

/--
info: 'Domains.Physics.NonlinearDiffractionTomographyGrandCapstone.complete_nonlinear_diffraction_tomography_spine_bundle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms complete_nonlinear_diffraction_tomography_spine_bundle

/--
info: 'Domains.Physics.NonlinearDiffractionTomographyGrandCapstone.atlas_six_pillars_closedForm_nonlinear_diffraction_tomography_grand_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms atlas_six_pillars_closedForm_nonlinear_diffraction_tomography_grand_capstone

end DomainsTest.Physics.NonlinearDiffractionTomographyGrandCapstone
