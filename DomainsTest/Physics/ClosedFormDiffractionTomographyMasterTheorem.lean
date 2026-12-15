/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import Domains.Physics.ClosedFormDiffractionTomographyMasterTheorem

/-!
# Axiom-Hygiene Tests for `Domains.Physics.ClosedFormDiffractionTomographyMasterTheorem`

Verifies that all five flagship theorems of the Track A Step 18 crown-jewel `Domains/Physics/`
Master Theorem depend solely on the three standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

namespace DomainsTest.Physics.ClosedFormDiffractionTomographyMasterTheorem

open Domains.Physics.ClosedFormDiffractionTomographyMasterTheorem

/--
info: 'Domains.Physics.ClosedFormDiffractionTomographyMasterTheorem.exists_twoStageDFTGaussNewtonBasin_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_twoStageDFTGaussNewtonBasin_ND

/--
info: 'Domains.Physics.ClosedFormDiffractionTomographyMasterTheorem.closedForm_diffraction_tomography_complete_algorithmic_pipeline_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms closedForm_diffraction_tomography_complete_algorithmic_pipeline_ND

/--
info: 'Domains.Physics.ClosedFormDiffractionTomographyMasterTheorem.dynamicTwoStageDFTGaussNewtonTracking_of_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dynamicTwoStageDFTGaussNewtonTracking_of_tendsto

/--
info: 'Domains.Physics.ClosedFormDiffractionTomographyMasterTheorem.crnt_gac_to_twoStage_dft_gaussNewton_of_fup_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crnt_gac_to_twoStage_dft_gaussNewton_of_fup_ND

/--
info: 'Domains.Physics.ClosedFormDiffractionTomographyMasterTheorem.crnt_highDim_gac_to_twoStage_dft_gaussNewton_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crnt_highDim_gac_to_twoStage_dft_gaussNewton_ND

/--
info: 'Domains.Physics.ClosedFormDiffractionTomographyMasterTheorem.atlas_closedForm_nonlinear_diffraction_tomography_master_theorem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms atlas_closedForm_nonlinear_diffraction_tomography_master_theorem

end DomainsTest.Physics.ClosedFormDiffractionTomographyMasterTheorem
