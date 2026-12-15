/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SpatialArrayMultiFrequencyContinuationND

/-!
# Verification Tests for Spatial-Array Multi-Frequency Beyond-Born Continuation (Step 35)

Verifies standard-axiom hygiene (`[propext, Classical.choice, Quot.sound]`) across all flagship
theorems in `MathlibExt.Analysis.Scattering.SpatialArrayMultiFrequencyContinuationND`.
-/

namespace MathlibExtTest.Analysis.Scattering.SpatialArrayMultiFrequencyContinuationND

open MathlibExt.Analysis.Scattering.SpatialArrayMultiFrequencyContinuationND

/-- info: 'MathlibExt.Analysis.Scattering.SpatialArrayMultiFrequencyContinuationND.norm_rieszVolumeBilinND_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_rieszVolumeBilinND_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.SpatialArrayMultiFrequencyContinuationND.norm_rieszMaskedMeasBilinND_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_rieszMaskedMeasBilinND_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.SpatialArrayMultiFrequencyContinuationND.continuousOnSystem_multiAngleRieszND_freqScale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms continuousOnSystem_multiAngleRieszND_freqScale

/-- info: 'MathlibExt.Analysis.Scattering.SpatialArrayMultiFrequencyContinuationND.exists_lowFreq_bornBall_entry_rieszND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_lowFreq_bornBall_entry_rieszND

/-- info: 'MathlibExt.Analysis.Scattering.SpatialArrayMultiFrequencyContinuationND.rieszND_vacuum_to_highFreq_beyondBorn_continuation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rieszND_vacuum_to_highFreq_beyondBorn_continuation

/-- info: 'MathlibExt.Analysis.Scattering.SpatialArrayMultiFrequencyContinuationND.spatialArray_multiFreq_beyondBorn_continuation_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms spatialArray_multiFreq_beyondBorn_continuation_ND

/-- info: 'MathlibExt.Analysis.Scattering.SpatialArrayMultiFrequencyContinuationND.helmholtz3D_spatialArray_multiFreq_beyondBorn_continuation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms helmholtz3D_spatialArray_multiFreq_beyondBorn_continuation

end MathlibExtTest.Analysis.Scattering.SpatialArrayMultiFrequencyContinuationND
