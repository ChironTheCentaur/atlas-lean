/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import Domains.Physics.FullyDiscreteAdaptiveDiffractionTomographyCapstone

/-!
# Axiom-Hygiene Tests for `Domains.Physics.FullyDiscreteAdaptiveDiffractionTomographyCapstone`

Verifies that all six flagship theorems of Track A Step 23 depend solely on the three standard
Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace DomainsTest.Physics.FullyDiscreteAdaptiveDiffractionTomographyCapstone

open Domains.Physics.FullyDiscreteAdaptiveDiffractionTomographyCapstone

/--
info: 'Domains.Physics.FullyDiscreteAdaptiveDiffractionTomographyCapstone.exists_adaptiveTwoStageGalerkinBasin_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_adaptiveTwoStageGalerkinBasin_ND

/--
info: 'Domains.Physics.FullyDiscreteAdaptiveDiffractionTomographyCapstone.fullyDiscrete_adaptive_diffraction_tomography_pipeline_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fullyDiscrete_adaptive_diffraction_tomography_pipeline_ND

/--
info: 'Domains.Physics.FullyDiscreteAdaptiveDiffractionTomographyCapstone.dynamicAdaptiveGalerkinTracking_of_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dynamicAdaptiveGalerkinTracking_of_tendsto

/--
info: 'Domains.Physics.FullyDiscreteAdaptiveDiffractionTomographyCapstone.crnt_gac_to_adaptive_galerkin_of_fup_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crnt_gac_to_adaptive_galerkin_of_fup_ND

/--
info: 'Domains.Physics.FullyDiscreteAdaptiveDiffractionTomographyCapstone.crnt_highDim_gac_to_adaptive_galerkin_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crnt_highDim_gac_to_adaptive_galerkin_ND

/--
info: 'Domains.Physics.FullyDiscreteAdaptiveDiffractionTomographyCapstone.atlas_fullyDiscrete_adaptive_diffraction_tomography_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms atlas_fullyDiscrete_adaptive_diffraction_tomography_capstone

end DomainsTest.Physics.FullyDiscreteAdaptiveDiffractionTomographyCapstone
