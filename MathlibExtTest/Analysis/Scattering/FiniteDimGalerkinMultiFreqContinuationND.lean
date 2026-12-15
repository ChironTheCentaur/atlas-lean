/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.FiniteDimGalerkinMultiFreqContinuationND

/-!
# Axiom Verification Tests for `FiniteDimGalerkinMultiFreqContinuationND`

Verifies that all main theorems in Track A Step 37 depend exclusively on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.FiniteDimGalerkinMultiFreqContinuationND

/--
info: 'MathlibExt.Analysis.Scattering.FiniteDimGalerkinMultiFreqContinuationND.exists_joint_beyondBorn_galerkin_tube_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.FiniteDimGalerkinMultiFreqContinuationND.exists_joint_beyondBorn_galerkin_tube_transfer

/--
info: 'MathlibExt.Analysis.Scattering.FiniteDimGalerkinMultiFreqContinuationND.exists_compact_multiFreq_galerkin_tube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.FiniteDimGalerkinMultiFreqContinuationND.exists_compact_multiFreq_galerkin_tube

/--
info: 'MathlibExt.Analysis.Scattering.FiniteDimGalerkinMultiFreqContinuationND.galerkinMultiFreqDbimChain_noisy_zero_accumulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.FiniteDimGalerkinMultiFreqContinuationND.galerkinMultiFreqDbimChain_noisy_zero_accumulation

/--
info: 'MathlibExt.Analysis.Scattering.FiniteDimGalerkinMultiFreqContinuationND.abstract_vacuum_to_highFreq_galerkin_continuation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.FiniteDimGalerkinMultiFreqContinuationND.abstract_vacuum_to_highFreq_galerkin_continuation

/--
info: 'MathlibExt.Analysis.Scattering.FiniteDimGalerkinMultiFreqContinuationND.rieszND_vacuum_to_highFreq_galerkin_continuation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.FiniteDimGalerkinMultiFreqContinuationND.rieszND_vacuum_to_highFreq_galerkin_continuation

/--
info: 'MathlibExt.Analysis.Scattering.FiniteDimGalerkinMultiFreqContinuationND.spatialArray_galerkin_multiFreq_beyondBorn_continuation_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.FiniteDimGalerkinMultiFreqContinuationND.spatialArray_galerkin_multiFreq_beyondBorn_continuation_ND

/--
info: 'MathlibExt.Analysis.Scattering.FiniteDimGalerkinMultiFreqContinuationND.helmholtz3D_vacuum_to_highFreq_galerkin_continuation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.FiniteDimGalerkinMultiFreqContinuationND.helmholtz3D_vacuum_to_highFreq_galerkin_continuation

/--
info: 'MathlibExt.Analysis.Scattering.FiniteDimGalerkinMultiFreqContinuationND.helmholtz3D_spatialArray_galerkin_multiFreq_beyondBorn_continuation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.FiniteDimGalerkinMultiFreqContinuationND.helmholtz3D_spatialArray_galerkin_multiFreq_beyondBorn_continuation

end MathlibExtTest.Analysis.Scattering.FiniteDimGalerkinMultiFreqContinuationND
