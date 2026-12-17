/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAPackSound

open SpherePackingDimensionFour.Capture

-- Statement pins: pack of an outer product, pack of a list of groups, digit read-off.
example (S : ℕ) (u v : Ix → ℚ) :
    mPk S (Matrix.vecMulVec u v) = pk (367 * S) u * pk S v := mPk_vecMulVec S u v

example (S K : ℕ) (hS : 0 < S) (gs : List Grp) (hg : gs.all (grpOK S K) = true) :
    ((grpsPk S K gs).val : ℚ) = mPk S (grpsM K gs) := grpsPk_val S K hS gs hg

example (S : ℕ) (hS : 0 < S) (M : Matrix Ix Ix ℚ) (β : ℕ)
    (hM : ∀ a b, IntLe (M a b) β) (hβ : β < 2 ^ (S - 1)) (N : NP)
    (hN : (N.val : ℚ) = mPk S M) (a b : Ix) :
    M a b = KPack.digZ S (367 * ixToNat a + ixToNat b)
      (N.1 + KPack.offs S (367 * 367) - N.2) := entry_digit S hS M β hM hβ N hN a b

/--
info: 'SpherePackingDimensionFour.Capture.pk_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.pk_add

/--
info: 'SpherePackingDimensionFour.Capture.pk_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.pk_smul

/--
info: 'SpherePackingDimensionFour.Capture.pk_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.pk_single

/--
info: 'SpherePackingDimensionFour.Capture.pk_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.pk_zero

/--
info: 'SpherePackingDimensionFour.Capture.mPk_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.mPk_add

/--
info: 'SpherePackingDimensionFour.Capture.mPk_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.mPk_smul

/--
info: 'SpherePackingDimensionFour.Capture.mPk_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.mPk_zero

/--
info: 'SpherePackingDimensionFour.Capture.mPk_list_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.mPk_list_sum

/--
info: 'SpherePackingDimensionFour.Capture.mPk_vecMulVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.mPk_vecMulVec

/--
info: 'SpherePackingDimensionFour.Capture.sum_ix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.sum_ix

/--
info: 'SpherePackingDimensionFour.Capture.two_BtabS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.two_BtabS

/--
info: 'SpherePackingDimensionFour.Capture.bz_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.bz_eq

/--
info: 'SpherePackingDimensionFour.Capture.cvAux_val' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.cvAux_val

/--
info: 'SpherePackingDimensionFour.Capture.cvP_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.cvP_eq

/--
info: 'SpherePackingDimensionFour.Capture.pk_e0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.pk_e0

/--
info: 'SpherePackingDimensionFour.Capture.pk_alV' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.pk_alV

/--
info: 'SpherePackingDimensionFour.Capture.pk_XvG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.pk_XvG

/--
info: 'SpherePackingDimensionFour.Capture.pk_cv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.pk_cv

/--
info: 'SpherePackingDimensionFour.Capture.VE.pkP_val' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.VE.pkP_val

/--
info: 'SpherePackingDimensionFour.Capture.VE.mulT_val' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.VE.mulT_val

/--
info: 'SpherePackingDimensionFour.Capture.IntLe.add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.IntLe.add

/--
info: 'SpherePackingDimensionFour.Capture.IntLe.mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.IntLe.mul

/--
info: 'SpherePackingDimensionFour.Capture.IntLe.zmul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.IntLe.zmul

/--
info: 'SpherePackingDimensionFour.Capture.IntLe.mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.IntLe.mono

/--
info: 'SpherePackingDimensionFour.Capture.intLe_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.intLe_single

/--
info: 'SpherePackingDimensionFour.Capture.xvG_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.xvG_single

/--
info: 'SpherePackingDimensionFour.Capture.VE.ev_intLe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.VE.ev_intLe

/--
info: 'SpherePackingDimensionFour.Capture.zc_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.zc_eq

/--
info: 'SpherePackingDimensionFour.Capture.grpW_val' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.grpW_val

/--
info: 'SpherePackingDimensionFour.Capture.grpWv_intLe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.grpWv_intLe

/--
info: 'SpherePackingDimensionFour.Capture.digZ_of_pk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.digZ_of_pk

/--
info: 'SpherePackingDimensionFour.Capture.pk_eq_sum_digits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.pk_eq_sum_digits

/--
info: 'SpherePackingDimensionFour.Capture.spread_val' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.spread_val

/--
info: 'SpherePackingDimensionFour.Capture.mPk_grpM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.mPk_grpM

/--
info: 'SpherePackingDimensionFour.Capture.grpPk_val' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.grpPk_val

/--
info: 'SpherePackingDimensionFour.Capture.grpsPk_val' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.grpsPk_val

/--
info: 'SpherePackingDimensionFour.Capture.grpM_intLe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.grpM_intLe

/--
info: 'SpherePackingDimensionFour.Capture.grpsM_intLe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.grpsM_intLe

/--
info: 'SpherePackingDimensionFour.Capture.sum_ix2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.sum_ix2

/--
info: 'SpherePackingDimensionFour.Capture.entry_digit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.entry_digit
