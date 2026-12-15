/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.AdaptiveStage2DiscrepancyStoppingND

/-!
# Axiom-Hygiene Tests for `AdaptiveStage2DiscrepancyStoppingND`

Verifies that all seven flagship theorems of Track A Step 26 (two-sided local bi-Lipschitz
equivalence, observable multi-scale Morozov discrepancy stopping, 100% oracle-free Stage 1 + Stage 2
limited-aperture & full-sphere tomography in `∀ d ≥ 3`, and literal 3D outgoing Helmholtz PDE +
Cohen FUP instantiation) depend solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.AdaptiveStage2DiscrepancyStoppingND

open MathlibExt.Analysis.Scattering.AdaptiveStage2DiscrepancyStoppingND

/--
info: 'MathlibExt.Analysis.Scattering.AdaptiveStage2DiscrepancyStoppingND.forwardMap_twoSided_biLipschitz_of_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms forwardMap_twoSided_biLipschitz_of_bounds

/--
info: 'MathlibExt.Analysis.Scattering.AdaptiveStage2DiscrepancyStoppingND.exists_galerkin_and_biLipschitz_basin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_galerkin_and_biLipschitz_basin

/--
info: 'MathlibExt.Analysis.Scattering.AdaptiveStage2DiscrepancyStoppingND.morozovDiscrepancy_terminates_and_optimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms morozovDiscrepancy_terminates_and_optimal

/--
info: 'MathlibExt.Analysis.Scattering.AdaptiveStage2DiscrepancyStoppingND.oracleFree_patchTwoStage_morozov_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms oracleFree_patchTwoStage_morozov_ND

/--
info: 'MathlibExt.Analysis.Scattering.AdaptiveStage2DiscrepancyStoppingND.oracleFree_fullSphereTwoStage_morozov_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms oracleFree_fullSphereTwoStage_morozov_ND

/--
info: 'MathlibExt.Analysis.Scattering.AdaptiveStage2DiscrepancyStoppingND.helmholtz3D_oracleFree_patchMorozov_recon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz3D_oracleFree_patchMorozov_recon

/--
info: 'MathlibExt.Analysis.Scattering.AdaptiveStage2DiscrepancyStoppingND.helmholtz3D_fup_oracleFree_patchMorozov_superResolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz3D_fup_oracleFree_patchMorozov_superResolution

end MathlibExtTest.Analysis.Scattering.AdaptiveStage2DiscrepancyStoppingND
