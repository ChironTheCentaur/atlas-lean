/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.AdaptiveMultiFreqDiscrepancyContinuationND

/-!
# Tests for `MathlibExt.Analysis.Scattering.AdaptiveMultiFreqDiscrepancyContinuationND`
-/

open MathlibExt.Analysis.Scattering.AdaptiveMultiFreqDiscrepancyContinuationND

/--
info: 'MathlibExt.Analysis.Scattering.AdaptiveMultiFreqDiscrepancyContinuationND.proj_galerkinMultiFreqDbimChain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proj_galerkinMultiFreqDbimChain

/--
info: 'MathlibExt.Analysis.Scattering.AdaptiveMultiFreqDiscrepancyContinuationND.multiFreqMorozov_soundness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiFreqMorozov_soundness

/--
info: 'MathlibExt.Analysis.Scattering.AdaptiveMultiFreqDiscrepancyContinuationND.multiFreqMorozov_terminates_and_optimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiFreqMorozov_terminates_and_optimal

/--
info: 'MathlibExt.Analysis.Scattering.AdaptiveMultiFreqDiscrepancyContinuationND.abstract_vacuum_oracleFree_multiFreq_morozov' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abstract_vacuum_oracleFree_multiFreq_morozov

/--
info: 'MathlibExt.Analysis.Scattering.AdaptiveMultiFreqDiscrepancyContinuationND.multiFreqBalancedOrder_error_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiFreqBalancedOrder_error_le

/--
info: 'MathlibExt.Analysis.Scattering.AdaptiveMultiFreqDiscrepancyContinuationND.spatialArray_oracleFree_multiFreq_beyondBorn_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spatialArray_oracleFree_multiFreq_beyondBorn_ND

/--
info: 'MathlibExt.Analysis.Scattering.AdaptiveMultiFreqDiscrepancyContinuationND.helmholtz3D_spatialArray_oracleFree_multiFreq_beyondBorn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz3D_spatialArray_oracleFree_multiFreq_beyondBorn
