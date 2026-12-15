/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.FullyDiscreteFiniteSumReconND

/-!
# Axiom-Hygiene Tests for `FullyDiscreteFiniteSumReconND` (Track A Step 20)

Verifies that all core theorems of the 100% integral-free, measurability-free finite-sum closed-form
nonlinear diffraction tomography reconstructor, polylogarithmic total sample complexity, end-to-end
two-stage Banach Gauss–Newton refinement, and constructive smooth arbitrary-amplitude periodic
Sobolev witness (`∀ d ≥ 3`) depend solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.FullyDiscreteFiniteSumReconND

open MathlibExt.Analysis.Scattering.FullyDiscreteFiniteSumReconND

/-- info: 'MathlibExt.Analysis.Scattering.FullyDiscreteFiniteSumReconND.memLp_two_fullyDiscreteSynthFunND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms memLp_two_fullyDiscreteSynthFunND

/-- info: 'MathlibExt.Analysis.Scattering.FullyDiscreteFiniteSumReconND.mFourierCoeff_torusContrastExtL2ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mFourierCoeff_torusContrastExtL2ND

/-- info: 'MathlibExt.Analysis.Scattering.FullyDiscreteFiniteSumReconND.norm_fullyDiscreteSynthL2ND_sub_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_fullyDiscreteSynthL2ND_sub_sq

/-- info: 'MathlibExt.Analysis.Scattering.FullyDiscreteFiniteSumReconND.norm_fullyDiscreteSynthL2ND_cube_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_fullyDiscreteSynthL2ND_cube_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.FullyDiscreteFiniteSumReconND.fullyDiscrete_total_measurement_complexity_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fullyDiscrete_total_measurement_complexity_le

/-- info: 'MathlibExt.Analysis.Scattering.FullyDiscreteFiniteSumReconND.fullyDiscreteClosedFormReconND_log_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fullyDiscreteClosedFormReconND_log_rate

/-- info: 'MathlibExt.Analysis.Scattering.FullyDiscreteFiniteSumReconND.twoStage_fullyDiscrete_to_gaussNewton_endToEnd_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms twoStage_fullyDiscrete_to_gaussNewton_endToEnd_ND

/-- info: 'MathlibExt.Analysis.Scattering.FullyDiscreteFiniteSumReconND.exists_smooth_periodicSobolev_witness_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_smooth_periodicSobolev_witness_ND

end MathlibExtTest.Analysis.Scattering.FullyDiscreteFiniteSumReconND
