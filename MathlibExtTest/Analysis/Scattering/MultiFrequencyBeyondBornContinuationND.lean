/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.MultiFrequencyBeyondBornContinuationND

/-!
# Verification Tests for Multi-Frequency Beyond-Born Continuation & 3D Helmholtz Entry (Step 34)

Verifies standard-axiom purity (`[propext, Classical.choice, Quot.sound]`) across all flagship
theorems in `MathlibExt.Analysis.Scattering.MultiFrequencyBeyondBornContinuationND`.
-/

namespace MathlibExtTest.Analysis.Scattering.MultiFrequencyBeyondBornContinuationND

open MathlibExt.Analysis.Scattering.MultiFrequencyBeyondBornContinuationND

/-- info: 'MathlibExt.Analysis.Scattering.MultiFrequencyBeyondBornContinuationND.exists_joint_beyondBorn_dbim_tube_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_joint_beyondBorn_dbim_tube_transfer

/-- info: 'MathlibExt.Analysis.Scattering.MultiFrequencyBeyondBornContinuationND.exists_compact_multiFreq_path_dbim_tube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_compact_multiFreq_path_dbim_tube

/-- info: 'MathlibExt.Analysis.Scattering.MultiFrequencyBeyondBornContinuationND.multiFreqHomotopyDbimChain_noisy_zero_accumulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms multiFreqHomotopyDbimChain_noisy_zero_accumulation

/-- info: 'MathlibExt.Analysis.Scattering.MultiFrequencyBeyondBornContinuationND.multiFreqHomotopyDbimChain_clean_doubly_exponential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms multiFreqHomotopyDbimChain_clean_doubly_exponential

/-- info: 'MathlibExt.Analysis.Scattering.MultiFrequencyBeyondBornContinuationND.continuousOnSystem_multiAngleHelmholtz3D_freqScale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms continuousOnSystem_multiAngleHelmholtz3D_freqScale

/-- info: 'MathlibExt.Analysis.Scattering.MultiFrequencyBeyondBornContinuationND.exists_lowFreq_bornBall_entry_helmholtz3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_lowFreq_bornBall_entry_helmholtz3D

/-- info: 'MathlibExt.Analysis.Scattering.MultiFrequencyBeyondBornContinuationND.helmholtz3D_vacuum_to_highFreq_beyondBorn_continuation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms helmholtz3D_vacuum_to_highFreq_beyondBorn_continuation

/-- info: 'MathlibExt.Analysis.Scattering.MultiFrequencyBeyondBornContinuationND.exists_multiFreq_bornToBeyondBorn_witness_gt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_multiFreq_bornToBeyondBorn_witness_gt

end MathlibExtTest.Analysis.Scattering.MultiFrequencyBeyondBornContinuationND
