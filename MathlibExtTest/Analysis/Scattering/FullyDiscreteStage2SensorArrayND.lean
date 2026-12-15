/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.FullyDiscreteStage2SensorArrayND

/-!
# Axiom-Hygiene Tests for `FullyDiscreteStage2SensorArrayND`

Verifies that all eight flagship theorems of Track A Step 27 (exact `L^∞(X)` scattered-source
identification, discrete Stage-2 sensor array bounds, regularity-blind Stage-2 Lepskii minimax
rates, and triple-adaptive 100% finite-array-in → finite-dim-out literal 3D outgoing Helmholtz
tomography) depend solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.FullyDiscreteStage2SensorArrayND

open MathlibExt.Analysis.Scattering.FullyDiscreteStage2SensorArrayND

/--
info: 'MathlibExt.Analysis.Scattering.FullyDiscreteStage2SensorArrayND.contrastExtL2ND_effectiveSourceLInfND_eq_scatteredSourceOpND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contrastExtL2ND_effectiveSourceLInfND_eq_scatteredSourceOpND

/--
info: 'MathlibExt.Analysis.Scattering.FullyDiscreteStage2SensorArrayND.norm_stage2SensorSynthND_sub_forwardMap_ND_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_stage2SensorSynthND_sub_forwardMap_ND_le

/--
info: 'MathlibExt.Analysis.Scattering.FullyDiscreteStage2SensorArrayND.norm_stage2SensorSynthND_sub_forwardMap_3D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_stage2SensorSynthND_sub_forwardMap_3D_le

/--
info: 'MathlibExt.Analysis.Scattering.FullyDiscreteStage2SensorArrayND.stage2LepskiiSensorSynthND_oracle_rate_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stage2LepskiiSensorSynthND_oracle_rate_ND

/--
info: 'MathlibExt.Analysis.Scattering.FullyDiscreteStage2SensorArrayND.stage2LepskiiSensorSynthND_oracle_rate_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stage2LepskiiSensorSynthND_oracle_rate_3D

/--
info: 'MathlibExt.Analysis.Scattering.FullyDiscreteStage2SensorArrayND.finiteArray_oracleFree_patchMorozov_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms finiteArray_oracleFree_patchMorozov_ND

/--
info: 'MathlibExt.Analysis.Scattering.FullyDiscreteStage2SensorArrayND.helmholtz3D_finiteArray_oracleFree_patchMorozov_recon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz3D_finiteArray_oracleFree_patchMorozov_recon

/--
info: 'MathlibExt.Analysis.Scattering.FullyDiscreteStage2SensorArrayND.helmholtz3D_tripleAdaptive_finiteArray_recon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz3D_tripleAdaptive_finiteArray_recon

end MathlibExtTest.Analysis.Scattering.FullyDiscreteStage2SensorArrayND
