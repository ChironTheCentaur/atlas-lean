/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.FullyDiscreteLimitedApertureAdaptiveReconND

/-!
# Axiom-Hygiene Tests for `FullyDiscreteLimitedApertureAdaptiveReconND`

Verifies that all six flagship theorems of Track A Step 24 (100% limited-aperture, integral-free,
measurability-free, regularity-blind Stage 1 → 100% finite-dimensional `Ring.inverse`-free Galerkin
Stage 2 in `∀ d ≥ 3`) depend solely on the three standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.FullyDiscreteLimitedApertureAdaptiveReconND

open MathlibExt.Analysis.Scattering.FullyDiscreteLimitedApertureAdaptiveReconND

/--
info: 'MathlibExt.Analysis.Scattering.FullyDiscreteLimitedApertureAdaptiveReconND.patchAdaptiveLepskii_total_samples_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms patchAdaptiveLepskii_total_samples_le

/--
info: 'MathlibExt.Analysis.Scattering.FullyDiscreteLimitedApertureAdaptiveReconND.patchAdaptiveCandidateReconND_error_decomposition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms patchAdaptiveCandidateReconND_error_decomposition

/--
info: 'MathlibExt.Analysis.Scattering.FullyDiscreteLimitedApertureAdaptiveReconND.patchAdaptiveLepskiiClosedFormReconND_oracle_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms patchAdaptiveLepskiiClosedFormReconND_oracle_rate

/--
info: 'MathlibExt.Analysis.Scattering.FullyDiscreteLimitedApertureAdaptiveReconND.patchAdaptiveLepskiiClosedFormReconND_tendsto_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms patchAdaptiveLepskiiClosedFormReconND_tendsto_zero

/--
info: 'MathlibExt.Analysis.Scattering.FullyDiscreteLimitedApertureAdaptiveReconND.twoStage_patchAdaptiveLepskii_to_finiteDimGalerkin_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoStage_patchAdaptiveLepskii_to_finiteDimGalerkin_ND

/--
info: 'MathlibExt.Analysis.Scattering.FullyDiscreteLimitedApertureAdaptiveReconND.twoStage_patchAdaptiveLepskii_optimal_linear_floor_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoStage_patchAdaptiveLepskii_optimal_linear_floor_ND

end MathlibExtTest.Analysis.Scattering.FullyDiscreteLimitedApertureAdaptiveReconND
