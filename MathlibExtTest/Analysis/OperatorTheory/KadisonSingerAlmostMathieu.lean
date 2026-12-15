/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.OperatorTheory.KadisonSingerAlmostMathieu

/-!
# Kadison–Singer × Almost Mathieu Spectral Bridge: API & Axiom Checks

Verifies the headline theorems of `MathlibExt.Analysis.OperatorTheory.KadisonSingerAlmostMathieu`
and confirms they depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.OperatorTheory.KadisonSingerAlmostMathieu

open MathlibExt.Analysis.OperatorTheory.KadisonSingerAlmostMathieu

/--
info: 'MathlibExt.Analysis.OperatorTheory.KadisonSingerAlmostMathieu.paving_selfAdjoint_zeroDiag_scaled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms paving_selfAdjoint_zeroDiag_scaled

/--
info: 'MathlibExt.Analysis.OperatorTheory.KadisonSingerAlmostMathieu.isPureDiagonalState_ultrafilterDiagState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isPureDiagonalState_ultrafilterDiagState

/--
info: 'MathlibExt.Analysis.OperatorTheory.KadisonSingerAlmostMathieu.eq_ultrafilterPureState_of_extends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_ultrafilterPureState_of_extends

/--
info: 'MathlibExt.Analysis.OperatorTheory.KadisonSingerAlmostMathieu.pureState_almostMathieu_kinetic_annihilation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pureState_almostMathieu_kinetic_annihilation

/--
info: 'MathlibExt.Analysis.OperatorTheory.KadisonSingerAlmostMathieu.resolvent_unitSiteVec_diag_eq_neg_greenDiag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms resolvent_unitSiteVec_diag_eq_neg_greenDiag

/--
info: 'MathlibExt.Analysis.OperatorTheory.KadisonSingerAlmostMathieu.greenDiag_im_ge_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms greenDiag_im_ge_uniform

/--
info: 'MathlibExt.Analysis.OperatorTheory.KadisonSingerAlmostMathieu.ultrafilterPureState_almostMathieu_resolvent_herglotz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ultrafilterPureState_almostMathieu_resolvent_herglotz

/--
info: 'MathlibExt.Analysis.OperatorTheory.KadisonSingerAlmostMathieu.dense_realResolventSet_almostMathieu' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dense_realResolventSet_almostMathieu

/--
info: 'MathlibExt.Analysis.OperatorTheory.KadisonSingerAlmostMathieu.kadisonSinger_almostMathieu_spectral_bridge_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kadisonSinger_almostMathieu_spectral_bridge_capstone

/--
info: 'MathlibExt.Analysis.OperatorTheory.KadisonSingerAlmostMathieu.kadisonSinger_critical_almostMathieu_fullMeasure_paving' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kadisonSinger_critical_almostMathieu_fullMeasure_paving

end MathlibExtTest.Analysis.OperatorTheory.KadisonSingerAlmostMathieu
