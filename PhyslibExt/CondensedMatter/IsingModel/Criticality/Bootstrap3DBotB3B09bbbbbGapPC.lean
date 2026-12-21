/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbbbbCore

/-!
# Tile-level gap boxes for `b3b_09bbbbb` (windows the parent `pcp037` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b3b_09bbbbb_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b3b_09bbbbb_m11 b3b_09bbbbb_m12 b3b_09bbbbb_m22
      b3b_09bbbbb_m11Col b3b_09bbbbb_m12Col b3b_09bbbbb_m22Col
      b3b_09bbbbb_hsI b3b_09bbbbb_hσI b3b_09bbbbb_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 10361 10368 26385 26400 20000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b3b_09bbbbb_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b3b_09bbbbb_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b3b_09bbbbb_m11 b3b_09bbbbb_m12 b3b_09bbbbb_m22
    b3b_09bbbbb_m11Col b3b_09bbbbb_m12Col b3b_09bbbbb_m22Col
    (by decide) (by decide) (by decide) b3b_09bbbbb_mat_ok
    b3b_09bbbbb_m11Col_ok b3b_09bbbbb_m12Col_ok b3b_09bbbbb_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b3b_09bbbbb_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b3b_09bbbbb_pPos b3b_09bbbbb_pNeg
      b3b_09bbbbb_pPosCol b3b_09bbbbb_pNegCol
      10361 10368 26385 26400 20000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 10361 10368 26385 26400 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_09bbbbb_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b3b_09bbbbb_δ0I.Mem s35_scale
      (((26385 + 26400 - (10361 + 10368) : ℤ) : ℝ) / ((2 * 20000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b3b_09bbbbb_hδI.Mem s35_scale
      (((26400 - 26385 + (10368 - 10361) : ℤ) : ℝ) / ((2 * 20000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b3b_09bbbbb_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b3b_09bbbbb_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b3b_09bbbbb_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b3b_09bbbbb_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b3b_09bbbbb_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b3b_09bbbbb_psi_ok
    b3b_09bbbbb_pPosCol_ok b3b_09bbbbb_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b3b_09bbbbb_ev0_g0_0 :
    b3b_09bbbbb_evBoxOk 0
      ⟨384, 385, 128, 23, 8, 1⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_ev0_g0_1 :
    b3b_09bbbbb_evBoxOk 0
      ⟨385, 386, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private def b3b_09bbbbb_ev0_g0_boxes : List EvenFastBox :=
  [⟨384, 385, 128, 23, 8, 1⟩, ⟨385, 386, 128, 23, 6, 1⟩]
private theorem b3b_09bbbbb_ev0_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b3b_09bbbbb_m11 b3b_09bbbbb_m12 b3b_09bbbbb_m22
      b3b_09bbbbb_m11Col b3b_09bbbbb_m12Col b3b_09bbbbb_m22Col
      b3b_09bbbbb_hsI b3b_09bbbbb_hσI b3b_09bbbbb_heI
      0 48 1 386 128 384 128 b3b_09bbbbb_ev0_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b3b_09bbbbb_ev0_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b3b_09bbbbb_ev0_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem b3b_09bbbbb_ev0_g0 :
    OnRect 10361 10368 26385 26400 20000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b3b_09bbbbb_alpha 48 1 0
        384 128 386 128) :=
  b3b_09bbbbb_gEvenSeg 0 384 128 (by decide) 386 128 (by decide)
    b3b_09bbbbb_ev0_g0_boxes rfl b3b_09bbbbb_ev0_g0_ok

private theorem b3b_09bbbbb_ev2_g0_0 :
    b3b_09bbbbb_evBoxOk 2
      ⟨384, 385, 128, 23, 8, 1⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_ev2_g0_1 :
    b3b_09bbbbb_evBoxOk 2
      ⟨385, 386, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private def b3b_09bbbbb_ev2_g0_boxes : List EvenFastBox :=
  [⟨384, 385, 128, 23, 8, 1⟩, ⟨385, 386, 128, 23, 5, 1⟩]
private theorem b3b_09bbbbb_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b3b_09bbbbb_m11 b3b_09bbbbb_m12 b3b_09bbbbb_m22
      b3b_09bbbbb_m11Col b3b_09bbbbb_m12Col b3b_09bbbbb_m22Col
      b3b_09bbbbb_hsI b3b_09bbbbb_hσI b3b_09bbbbb_heI
      2 48 1 386 128 384 128 b3b_09bbbbb_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b3b_09bbbbb_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b3b_09bbbbb_ev2_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem b3b_09bbbbb_ev2_g0 :
    OnRect 10361 10368 26385 26400 20000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b3b_09bbbbb_alpha 48 1 2
        384 128 386 128) :=
  b3b_09bbbbb_gEvenSeg 2 384 128 (by decide) 386 128 (by decide)
    b3b_09bbbbb_ev2_g0_boxes rfl b3b_09bbbbb_ev2_g0_ok

private theorem b3b_09bbbbb_ev2_g1_0 :
    b3b_09bbbbb_evBoxOk 2
      ⟨5371, 5379, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_ev2_g1_1 :
    b3b_09bbbbb_evBoxOk 2
      ⟨5379, 5387, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_ev2_g1_2 :
    b3b_09bbbbb_evBoxOk 2
      ⟨5387, 5395, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_ev2_g1_3 :
    b3b_09bbbbb_evBoxOk 2
      ⟨5395, 5403, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_ev2_g1_4 :
    b3b_09bbbbb_evBoxOk 2
      ⟨5403, 5411, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_ev2_g1_5 :
    b3b_09bbbbb_evBoxOk 2
      ⟨5411, 5419, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_ev2_g1_6 :
    b3b_09bbbbb_evBoxOk 2
      ⟨5419, 5427, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_ev2_g1_7 :
    b3b_09bbbbb_evBoxOk 2
      ⟨5427, 5435, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_ev2_g1_8 :
    b3b_09bbbbb_evBoxOk 2
      ⟨5435, 5443, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_ev2_g1_9 :
    b3b_09bbbbb_evBoxOk 2
      ⟨5443, 5451, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_ev2_g1_10 :
    b3b_09bbbbb_evBoxOk 2
      ⟨5451, 5459, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_ev2_g1_11 :
    b3b_09bbbbb_evBoxOk 2
      ⟨5459, 5467, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_ev2_g1_12 :
    b3b_09bbbbb_evBoxOk 2
      ⟨5467, 5475, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_ev2_g1_13 :
    b3b_09bbbbb_evBoxOk 2
      ⟨5475, 5483, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_ev2_g1_14 :
    b3b_09bbbbb_evBoxOk 2
      ⟨5483, 5491, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_ev2_g1_15 :
    b3b_09bbbbb_evBoxOk 2
      ⟨5491, 5499, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private def b3b_09bbbbb_ev2_g1_boxes : List EvenFastBox :=
  [⟨5371, 5379, 1024, 22, 7, 1⟩, ⟨5379, 5387, 1024, 22, 7, 1⟩, ⟨5387, 5395, 1024, 22, 7, 1⟩,
   ⟨5395, 5403, 1024, 22, 7, 1⟩, ⟨5403, 5411, 1024, 22, 7, 1⟩, ⟨5411, 5419, 1024, 22, 7, 1⟩,
   ⟨5419, 5427, 1024, 22, 7, 1⟩, ⟨5427, 5435, 1024, 22, 7, 1⟩, ⟨5435, 5443, 1024, 22, 7, 1⟩,
   ⟨5443, 5451, 1024, 22, 7, 1⟩, ⟨5451, 5459, 1024, 22, 7, 1⟩, ⟨5459, 5467, 1024, 22, 7, 1⟩,
   ⟨5467, 5475, 1024, 22, 7, 1⟩, ⟨5475, 5483, 1024, 22, 7, 1⟩, ⟨5483, 5491, 1024, 22, 7, 1⟩,
   ⟨5491, 5499, 1024, 22, 6, 1⟩]
private theorem b3b_09bbbbb_ev2_g1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b3b_09bbbbb_m11 b3b_09bbbbb_m12 b3b_09bbbbb_m22
      b3b_09bbbbb_m11Col b3b_09bbbbb_m12Col b3b_09bbbbb_m22Col
      b3b_09bbbbb_hsI b3b_09bbbbb_hσI b3b_09bbbbb_heI
      2 48 1 5499 1024 5371 1024 b3b_09bbbbb_ev2_g1_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b3b_09bbbbb_ev2_g1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b3b_09bbbbb_ev2_g1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b3b_09bbbbb_ev2_g1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) b3b_09bbbbb_ev2_g1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) b3b_09bbbbb_ev2_g1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) b3b_09bbbbb_ev2_g1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) b3b_09bbbbb_ev2_g1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) b3b_09bbbbb_ev2_g1_7 <|
  checkEvenSegFast_cons (by decide) (by decide) b3b_09bbbbb_ev2_g1_8 <|
  checkEvenSegFast_cons (by decide) (by decide) b3b_09bbbbb_ev2_g1_9 <|
  checkEvenSegFast_cons (by decide) (by decide) b3b_09bbbbb_ev2_g1_10 <|
  checkEvenSegFast_cons (by decide) (by decide) b3b_09bbbbb_ev2_g1_11 <|
  checkEvenSegFast_cons (by decide) (by decide) b3b_09bbbbb_ev2_g1_12 <|
  checkEvenSegFast_cons (by decide) (by decide) b3b_09bbbbb_ev2_g1_13 <|
  checkEvenSegFast_cons (by decide) (by decide) b3b_09bbbbb_ev2_g1_14 <|
  checkEvenSegFast_cons (by decide) (by decide) b3b_09bbbbb_ev2_g1_15 <|
  checkEvenSegFast_nil (by decide)

private theorem b3b_09bbbbb_ev2_g1 :
    OnRect 10361 10368 26385 26400 20000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b3b_09bbbbb_alpha 48 1 2
        5371 1024 5499 1024) :=
  b3b_09bbbbb_gEvenSeg 2 5371 1024 (by decide) 5499 1024 (by decide)
    b3b_09bbbbb_ev2_g1_boxes rfl b3b_09bbbbb_ev2_g1_ok

private theorem b3b_09bbbbb_ev6_g0_0 :
    b3b_09bbbbb_evBoxOk 6
      ⟨1792, 1793, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_ev6_g0_1 :
    b3b_09bbbbb_evBoxOk 6
      ⟨1793, 1795, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_ev6_g0_2 :
    b3b_09bbbbb_evBoxOk 6
      ⟨1795, 1796, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private def b3b_09bbbbb_ev6_g0_boxes : List EvenFastBox :=
  [⟨1792, 1793, 256, 25, 8, 1⟩, ⟨1793, 1795, 256, 21, 6, 1⟩, ⟨1795, 1796, 256, 25, 5, 1⟩]
private theorem b3b_09bbbbb_ev6_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b3b_09bbbbb_m11 b3b_09bbbbb_m12 b3b_09bbbbb_m22
      b3b_09bbbbb_m11Col b3b_09bbbbb_m12Col b3b_09bbbbb_m22Col
      b3b_09bbbbb_hsI b3b_09bbbbb_hσI b3b_09bbbbb_heI
      6 48 1 1796 256 1792 256 b3b_09bbbbb_ev6_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b3b_09bbbbb_ev6_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b3b_09bbbbb_ev6_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b3b_09bbbbb_ev6_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem b3b_09bbbbb_ev6_g0 :
    OnRect 10361 10368 26385 26400 20000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b3b_09bbbbb_alpha 48 1 6
        1792 256 1796 256) :=
  b3b_09bbbbb_gEvenSeg 6 1792 256 (by decide) 1796 256 (by decide)
    b3b_09bbbbb_ev6_g0_boxes rfl b3b_09bbbbb_ev6_g0_ok

private theorem b3b_09bbbbb_od0_g0_0 :
    b3b_09bbbbb_odBoxOk 0
      ⟨3072, 3075, 1024, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od0_g0_1 :
    b3b_09bbbbb_odBoxOk 0
      ⟨3075, 3081, 1024, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od0_g0_2 :
    b3b_09bbbbb_odBoxOk 0
      ⟨3081, 3093, 1024, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od0_g0_3 :
    b3b_09bbbbb_odBoxOk 0
      ⟨3093, 3117, 1024, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od0_g0_4 :
    b3b_09bbbbb_odBoxOk 0
      ⟨3117, 3120, 1024, 51, 7, 1, false⟩ = true := by
  decide +kernel
private def b3b_09bbbbb_od0_g0_boxes : List OddFastBox :=
  [⟨3072, 3075, 1024, 51, 16, 1, false⟩, ⟨3075, 3081, 1024, 51, 11, 1, false⟩,
   ⟨3081, 3093, 1024, 45, 10, 1, false⟩, ⟨3093, 3117, 1024, 45, 10, 1, false⟩,
   ⟨3117, 3120, 1024, 51, 7, 1, false⟩]
private theorem b3b_09bbbbb_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3b_09bbbbb_pPos b3b_09bbbbb_pNeg b3b_09bbbbb_pPosCol b3b_09bbbbb_pNegCol
      10361 10368 26385 26400 20000 0 48 1 3120 1024 3072 1024 b3b_09bbbbb_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od0_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od0_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od0_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od0_g0_4 <|
  checkOddSegFast_nil (by decide)

private theorem b3b_09bbbbb_od0_g0 :
    OnRect 10361 10368 26385 26400 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_09bbbbb_alpha 48 1 0
        3072 1024 3120 1024) :=
  b3b_09bbbbb_gOddSeg 0 3072 1024 (by decide) 3120 1024 (by decide)
    b3b_09bbbbb_od0_g0_boxes rfl b3b_09bbbbb_od0_g0_ok

private theorem b3b_09bbbbb_od1_g0_0 :
    b3b_09bbbbb_odBoxOk 1
      ⟨4096, 4105, 2048, 52, 20, 5, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_g0_1 :
    b3b_09bbbbb_odBoxOk 1
      ⟨4105, 4123, 2048, 46, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_g0_2 :
    b3b_09bbbbb_odBoxOk 1
      ⟨4123, 4159, 2048, 46, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_g0_3 :
    b3b_09bbbbb_odBoxOk 1
      ⟨4159, 4231, 2048, 46, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_g0_4 :
    b3b_09bbbbb_odBoxOk 1
      ⟨4231, 4303, 2048, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od1_g0_5 :
    b3b_09bbbbb_odBoxOk 1
      ⟨4303, 4384, 2048, 46, 12, 1, true⟩ = true := by
  decide +kernel
private def b3b_09bbbbb_od1_g0_boxes : List OddFastBox :=
  [⟨4096, 4105, 2048, 52, 20, 5, true⟩, ⟨4105, 4123, 2048, 46, 14, 1, true⟩,
   ⟨4123, 4159, 2048, 46, 14, 1, true⟩, ⟨4159, 4231, 2048, 46, 13, 4, true⟩,
   ⟨4231, 4303, 2048, 46, 13, 1, true⟩, ⟨4303, 4384, 2048, 46, 12, 1, true⟩]
private theorem b3b_09bbbbb_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3b_09bbbbb_pPos b3b_09bbbbb_pNeg b3b_09bbbbb_pPosCol b3b_09bbbbb_pNegCol
      10361 10368 26385 26400 20000 1 48 1 4384 2048 4096 2048 b3b_09bbbbb_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od1_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od1_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od1_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od1_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od1_g0_5 <|
  checkOddSegFast_nil (by decide)

private theorem b3b_09bbbbb_od1_g0 :
    OnRect 10361 10368 26385 26400 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_09bbbbb_alpha 48 1 1
        4096 2048 4384 2048) :=
  b3b_09bbbbb_gOddSeg 1 4096 2048 (by decide) 4384 2048 (by decide)
    b3b_09bbbbb_od1_g0_boxes rfl b3b_09bbbbb_od1_g0_ok

private theorem b3b_09bbbbb_od2_g0_0 :
    b3b_09bbbbb_odBoxOk 2
      ⟨3351, 3383, 1024, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_1 :
    b3b_09bbbbb_odBoxOk 2
      ⟨3383, 3415, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_2 :
    b3b_09bbbbb_odBoxOk 2
      ⟨3415, 3447, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_3 :
    b3b_09bbbbb_odBoxOk 2
      ⟨3447, 3479, 1024, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_4 :
    b3b_09bbbbb_odBoxOk 2
      ⟨3479, 3495, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_5 :
    b3b_09bbbbb_odBoxOk 2
      ⟨3495, 3511, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_6 :
    b3b_09bbbbb_odBoxOk 2
      ⟨3511, 3527, 1024, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_7 :
    b3b_09bbbbb_odBoxOk 2
      ⟨3527, 3543, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_8 :
    b3b_09bbbbb_odBoxOk 2
      ⟨3543, 3559, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_9 :
    b3b_09bbbbb_odBoxOk 2
      ⟨3559, 3575, 1024, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_10 :
    b3b_09bbbbb_odBoxOk 2
      ⟨3575, 3591, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_11 :
    b3b_09bbbbb_odBoxOk 2
      ⟨3591, 3599, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_12 :
    b3b_09bbbbb_odBoxOk 2
      ⟨3599, 3607, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_13 :
    b3b_09bbbbb_odBoxOk 2
      ⟨3607, 3615, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_14 :
    b3b_09bbbbb_odBoxOk 2
      ⟨3615, 3623, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_15 :
    b3b_09bbbbb_odBoxOk 2
      ⟨3623, 3639, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_16 :
    b3b_09bbbbb_odBoxOk 2
      ⟨3639, 3655, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_17 :
    b3b_09bbbbb_odBoxOk 2
      ⟨3655, 3671, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_18 :
    b3b_09bbbbb_odBoxOk 2
      ⟨3671, 3687, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_19 :
    b3b_09bbbbb_odBoxOk 2
      ⟨3687, 3703, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_20 :
    b3b_09bbbbb_odBoxOk 2
      ⟨3703, 3719, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_21 :
    b3b_09bbbbb_odBoxOk 2
      ⟨3719, 3735, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_22 :
    b3b_09bbbbb_odBoxOk 2
      ⟨3735, 3751, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_23 :
    b3b_09bbbbb_odBoxOk 2
      ⟨3751, 3783, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_24 :
    b3b_09bbbbb_odBoxOk 2
      ⟨3783, 3815, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_25 :
    b3b_09bbbbb_odBoxOk 2
      ⟨3815, 3847, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_26 :
    b3b_09bbbbb_odBoxOk 2
      ⟨3847, 3879, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_27 :
    b3b_09bbbbb_odBoxOk 2
      ⟨3879, 3911, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_28 :
    b3b_09bbbbb_odBoxOk 2
      ⟨3911, 3943, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_29 :
    b3b_09bbbbb_odBoxOk 2
      ⟨3943, 3975, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_30 :
    b3b_09bbbbb_odBoxOk 2
      ⟨3975, 4007, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_31 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4007, 4039, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_32 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4039, 4071, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_33 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4071, 4103, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_34 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4103, 4135, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_35 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4135, 4167, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_36 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4167, 4199, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_37 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4199, 4231, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_38 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4231, 4263, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_39 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4263, 4295, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_40 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4295, 4327, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_41 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4327, 4359, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_42 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4359, 4391, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_43 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4391, 4423, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_44 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4423, 4455, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_45 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4455, 4487, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_46 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4487, 4519, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_47 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4519, 4551, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_48 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4551, 4583, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_49 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4583, 4615, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_50 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4615, 4647, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_51 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4647, 4663, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_52 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4663, 4679, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_53 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4679, 4695, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_54 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4695, 4711, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_55 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4711, 4727, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_56 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4727, 4743, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_57 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4743, 4759, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_58 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4759, 4767, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_59 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4767, 4775, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_60 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4775, 4783, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_61 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4783, 4791, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_62 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4791, 4799, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_63 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4799, 4807, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_64 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4807, 4815, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_65 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4815, 4823, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_66 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4823, 4831, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_67 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4831, 4839, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_68 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4839, 4847, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_69 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4847, 4863, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_70 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4863, 4879, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_71 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4879, 4895, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_72 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4895, 4911, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_73 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4911, 4927, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_74 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4927, 4943, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_75 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4943, 4975, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_76 :
    b3b_09bbbbb_odBoxOk 2
      ⟨4975, 5007, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_77 :
    b3b_09bbbbb_odBoxOk 2
      ⟨5007, 5039, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_78 :
    b3b_09bbbbb_odBoxOk 2
      ⟨5039, 5071, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_79 :
    b3b_09bbbbb_odBoxOk 2
      ⟨5071, 5103, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od2_g0_80 :
    b3b_09bbbbb_odBoxOk 2
      ⟨5103, 5143, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def b3b_09bbbbb_od2_g0_boxes_c0 : List OddFastBox :=
  [⟨3351, 3383, 1024, 45, 11, 1, true⟩, ⟨3383, 3415, 1024, 45, 12, 1, true⟩,
   ⟨3415, 3447, 1024, 45, 13, 1, true⟩, ⟨3447, 3479, 1024, 45, 14, 1, true⟩,
   ⟨3479, 3495, 1024, 45, 13, 1, true⟩, ⟨3495, 3511, 1024, 45, 13, 1, true⟩,
   ⟨3511, 3527, 1024, 45, 14, 1, true⟩, ⟨3527, 3543, 1024, 45, 15, 1, true⟩,
   ⟨3543, 3559, 1024, 45, 15, 1, true⟩, ⟨3559, 3575, 1024, 45, 16, 1, true⟩,
   ⟨3575, 3591, 1024, 45, 15, 1, true⟩, ⟨3591, 3599, 1024, 45, 14, 1, false⟩,
   ⟨3599, 3607, 1024, 45, 13, 1, false⟩, ⟨3607, 3615, 1024, 45, 13, 1, false⟩,
   ⟨3615, 3623, 1024, 45, 13, 1, false⟩, ⟨3623, 3639, 1024, 45, 15, 1, false⟩,
   ⟨3639, 3655, 1024, 45, 13, 1, false⟩, ⟨3655, 3671, 1024, 45, 13, 1, false⟩,
   ⟨3671, 3687, 1024, 45, 13, 1, false⟩, ⟨3687, 3703, 1024, 45, 12, 1, false⟩,
   ⟨3703, 3719, 1024, 45, 12, 1, false⟩, ⟨3719, 3735, 1024, 45, 12, 1, false⟩,
   ⟨3735, 3751, 1024, 45, 11, 1, false⟩, ⟨3751, 3783, 1024, 45, 13, 1, false⟩,
   ⟨3783, 3815, 1024, 45, 13, 1, false⟩, ⟨3815, 3847, 1024, 45, 12, 1, false⟩,
   ⟨3847, 3879, 1024, 45, 12, 1, false⟩, ⟨3879, 3911, 1024, 45, 11, 1, false⟩,
   ⟨3911, 3943, 1024, 45, 11, 1, false⟩, ⟨3943, 3975, 1024, 45, 11, 1, false⟩,
   ⟨3975, 4007, 1024, 45, 11, 1, false⟩, ⟨4007, 4039, 1024, 45, 11, 1, false⟩,
   ⟨4039, 4071, 1024, 45, 11, 1, false⟩, ⟨4071, 4103, 1024, 45, 11, 1, false⟩,
   ⟨4103, 4135, 1024, 44, 11, 1, false⟩, ⟨4135, 4167, 1024, 44, 11, 1, false⟩,
   ⟨4167, 4199, 1024, 44, 11, 1, false⟩, ⟨4199, 4231, 1024, 44, 11, 1, false⟩,
   ⟨4231, 4263, 1024, 44, 11, 1, false⟩, ⟨4263, 4295, 1024, 44, 11, 1, false⟩,
   ⟨4295, 4327, 1024, 44, 11, 1, false⟩, ⟨4327, 4359, 1024, 44, 11, 1, false⟩,
   ⟨4359, 4391, 1024, 44, 11, 1, false⟩, ⟨4391, 4423, 1024, 44, 11, 1, false⟩,
   ⟨4423, 4455, 1024, 44, 11, 1, false⟩, ⟨4455, 4487, 1024, 44, 11, 1, false⟩,
   ⟨4487, 4519, 1024, 44, 11, 1, false⟩, ⟨4519, 4551, 1024, 44, 12, 1, false⟩,
   ⟨4551, 4583, 1024, 44, 12, 1, false⟩, ⟨4583, 4615, 1024, 44, 13, 1, false⟩,
   ⟨4615, 4647, 1024, 44, 13, 1, false⟩, ⟨4647, 4663, 1024, 44, 12, 1, false⟩,
   ⟨4663, 4679, 1024, 44, 12, 1, false⟩, ⟨4679, 4695, 1024, 44, 12, 1, false⟩,
   ⟨4695, 4711, 1024, 44, 13, 1, false⟩, ⟨4711, 4727, 1024, 44, 13, 1, false⟩,
   ⟨4727, 4743, 1024, 44, 13, 1, false⟩, ⟨4743, 4759, 1024, 44, 15, 1, false⟩,
   ⟨4759, 4767, 1024, 44, 13, 1, false⟩, ⟨4767, 4775, 1024, 44, 13, 1, false⟩]
private def b3b_09bbbbb_od2_g0_boxes_c1 : List OddFastBox :=
  [⟨4775, 4783, 1024, 44, 14, 1, false⟩, ⟨4783, 4791, 1024, 44, 14, 1, false⟩,
   ⟨4791, 4799, 1024, 44, 14, 1, false⟩, ⟨4799, 4807, 1024, 44, 14, 1, false⟩,
   ⟨4807, 4815, 1024, 44, 14, 1, false⟩, ⟨4815, 4823, 1024, 44, 14, 1, false⟩,
   ⟨4823, 4831, 1024, 44, 14, 1, false⟩, ⟨4831, 4839, 1024, 44, 13, 1, false⟩,
   ⟨4839, 4847, 1024, 44, 13, 1, false⟩, ⟨4847, 4863, 1024, 44, 15, 1, false⟩,
   ⟨4863, 4879, 1024, 44, 13, 1, false⟩, ⟨4879, 4895, 1024, 44, 13, 1, false⟩,
   ⟨4895, 4911, 1024, 44, 12, 1, false⟩, ⟨4911, 4927, 1024, 44, 12, 1, false⟩,
   ⟨4927, 4943, 1024, 44, 11, 1, false⟩, ⟨4943, 4975, 1024, 44, 13, 1, false⟩,
   ⟨4975, 5007, 1024, 44, 12, 1, false⟩, ⟨5007, 5039, 1024, 44, 11, 1, false⟩,
   ⟨5039, 5071, 1024, 44, 11, 1, false⟩, ⟨5071, 5103, 1024, 44, 11, 1, false⟩,
   ⟨5103, 5143, 1024, 44, 11, 1, false⟩]
private def b3b_09bbbbb_od2_g0_boxes : List OddFastBox :=
  b3b_09bbbbb_od2_g0_boxes_c0 ++ b3b_09bbbbb_od2_g0_boxes_c1
private theorem b3b_09bbbbb_od2_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      b3b_09bbbbb_pPos b3b_09bbbbb_pNeg b3b_09bbbbb_pPosCol b3b_09bbbbb_pNegCol
      10361 10368 26385 26400 20000 2 48 1 5143 1024
      4775 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3b_09bbbbb_pPos b3b_09bbbbb_pNeg b3b_09bbbbb_pPosCol b3b_09bbbbb_pNegCol
      10361 10368 26385 26400 20000 2 48 1 5143 1024
      3351 1024 (b3b_09bbbbb_od2_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_59 <|
  hr
private theorem b3b_09bbbbb_od2_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3b_09bbbbb_pPos b3b_09bbbbb_pNeg b3b_09bbbbb_pPosCol b3b_09bbbbb_pNegCol
      10361 10368 26385 26400 20000 2 48 1 5143 1024
      4775 1024 b3b_09bbbbb_od2_g0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od2_g0_80 <|
  checkOddSegFast_nil (by decide)
private theorem b3b_09bbbbb_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3b_09bbbbb_pPos b3b_09bbbbb_pNeg b3b_09bbbbb_pPosCol b3b_09bbbbb_pNegCol
      10361 10368 26385 26400 20000 2 48 1 5143 1024
      3351 1024 b3b_09bbbbb_od2_g0_boxes = true :=
  b3b_09bbbbb_od2_g0_ok_s0 <|
  b3b_09bbbbb_od2_g0_ok_last

private theorem b3b_09bbbbb_od2_g0 :
    OnRect 10361 10368 26385 26400 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_09bbbbb_alpha 48 1 2
        3351 1024 5143 1024) :=
  b3b_09bbbbb_gOddSeg 2 3351 1024 (by decide) 5143 1024 (by decide)
    b3b_09bbbbb_od2_g0_boxes rfl b3b_09bbbbb_od2_g0_ok

private theorem b3b_09bbbbb_od3_g0_0 :
    b3b_09bbbbb_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_1 :
    b3b_09bbbbb_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_2 :
    b3b_09bbbbb_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_3 :
    b3b_09bbbbb_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_4 :
    b3b_09bbbbb_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_5 :
    b3b_09bbbbb_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_6 :
    b3b_09bbbbb_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_7 :
    b3b_09bbbbb_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_8 :
    b3b_09bbbbb_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_9 :
    b3b_09bbbbb_odBoxOk 3
      ⟨137, 138, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_10 :
    b3b_09bbbbb_odBoxOk 3
      ⟨138, 139, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_11 :
    b3b_09bbbbb_odBoxOk 3
      ⟨139, 140, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_12 :
    b3b_09bbbbb_odBoxOk 3
      ⟨280, 281, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_13 :
    b3b_09bbbbb_odBoxOk 3
      ⟨281, 282, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_14 :
    b3b_09bbbbb_odBoxOk 3
      ⟨282, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_15 :
    b3b_09bbbbb_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_16 :
    b3b_09bbbbb_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_17 :
    b3b_09bbbbb_odBoxOk 3
      ⟨285, 286, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_18 :
    b3b_09bbbbb_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_19 :
    b3b_09bbbbb_odBoxOk 3
      ⟨287, 288, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_20 :
    b3b_09bbbbb_odBoxOk 3
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_21 :
    b3b_09bbbbb_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_22 :
    b3b_09bbbbb_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_23 :
    b3b_09bbbbb_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_24 :
    b3b_09bbbbb_odBoxOk 3
      ⟨580, 581, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_25 :
    b3b_09bbbbb_odBoxOk 3
      ⟨581, 582, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_26 :
    b3b_09bbbbb_odBoxOk 3
      ⟨582, 583, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_27 :
    b3b_09bbbbb_odBoxOk 3
      ⟨583, 584, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_28 :
    b3b_09bbbbb_odBoxOk 3
      ⟨584, 585, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_29 :
    b3b_09bbbbb_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_30 :
    b3b_09bbbbb_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_31 :
    b3b_09bbbbb_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_32 :
    b3b_09bbbbb_odBoxOk 3
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_33 :
    b3b_09bbbbb_odBoxOk 3
      ⟨589, 590, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_34 :
    b3b_09bbbbb_odBoxOk 3
      ⟨590, 591, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_35 :
    b3b_09bbbbb_odBoxOk 3
      ⟨591, 592, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_36 :
    b3b_09bbbbb_odBoxOk 3
      ⟨592, 593, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_37 :
    b3b_09bbbbb_odBoxOk 3
      ⟨593, 594, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_38 :
    b3b_09bbbbb_odBoxOk 3
      ⟨297, 298, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_39 :
    b3b_09bbbbb_odBoxOk 3
      ⟨298, 299, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_40 :
    b3b_09bbbbb_odBoxOk 3
      ⟨299, 300, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_41 :
    b3b_09bbbbb_odBoxOk 3
      ⟨300, 301, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_42 :
    b3b_09bbbbb_odBoxOk 3
      ⟨301, 302, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_43 :
    b3b_09bbbbb_odBoxOk 3
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_44 :
    b3b_09bbbbb_odBoxOk 3
      ⟨303, 304, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_45 :
    b3b_09bbbbb_odBoxOk 3
      ⟨304, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_46 :
    b3b_09bbbbb_odBoxOk 3
      ⟨305, 306, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_47 :
    b3b_09bbbbb_odBoxOk 3
      ⟨306, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_48 :
    b3b_09bbbbb_odBoxOk 3
      ⟨307, 308, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_49 :
    b3b_09bbbbb_odBoxOk 3
      ⟨154, 155, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_50 :
    b3b_09bbbbb_odBoxOk 3
      ⟨155, 156, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_51 :
    b3b_09bbbbb_odBoxOk 3
      ⟨156, 157, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_52 :
    b3b_09bbbbb_odBoxOk 3
      ⟨157, 158, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_53 :
    b3b_09bbbbb_odBoxOk 3
      ⟨158, 159, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_54 :
    b3b_09bbbbb_odBoxOk 3
      ⟨159, 160, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_55 :
    b3b_09bbbbb_odBoxOk 3
      ⟨160, 161, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_56 :
    b3b_09bbbbb_odBoxOk 3
      ⟨161, 162, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_57 :
    b3b_09bbbbb_odBoxOk 3
      ⟨162, 163, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_58 :
    b3b_09bbbbb_odBoxOk 3
      ⟨163, 164, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od3_g0_59 :
    b3b_09bbbbb_odBoxOk 3
      ⟨328, 331, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private def b3b_09bbbbb_od3_g0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 12, 1, true⟩, ⟨129, 130, 32, 44, 12, 1, true⟩,
   ⟨130, 131, 32, 44, 12, 1, true⟩, ⟨131, 132, 32, 44, 12, 1, true⟩,
   ⟨132, 133, 32, 44, 12, 1, true⟩, ⟨133, 134, 32, 44, 12, 1, true⟩,
   ⟨134, 135, 32, 44, 12, 1, true⟩, ⟨135, 136, 32, 44, 12, 1, true⟩,
   ⟨136, 137, 32, 44, 12, 1, true⟩, ⟨137, 138, 32, 44, 13, 1, true⟩,
   ⟨138, 139, 32, 44, 14, 1, true⟩, ⟨139, 140, 32, 44, 14, 1, true⟩,
   ⟨280, 281, 64, 44, 12, 1, true⟩, ⟨281, 282, 64, 44, 12, 1, true⟩,
   ⟨282, 283, 64, 44, 13, 1, true⟩, ⟨283, 284, 64, 44, 13, 1, true⟩,
   ⟨284, 285, 64, 44, 13, 1, true⟩, ⟨285, 286, 64, 44, 14, 1, true⟩,
   ⟨286, 287, 64, 44, 14, 1, true⟩, ⟨287, 288, 64, 44, 15, 1, true⟩,
   ⟨576, 577, 128, 44, 14, 1, false⟩, ⟨577, 578, 128, 44, 14, 1, false⟩,
   ⟨578, 579, 128, 44, 14, 1, false⟩, ⟨579, 580, 128, 44, 14, 1, false⟩,
   ⟨580, 581, 128, 44, 15, 1, false⟩, ⟨581, 582, 128, 44, 15, 1, false⟩,
   ⟨582, 583, 128, 44, 15, 1, false⟩, ⟨583, 584, 128, 44, 15, 1, false⟩,
   ⟨584, 585, 128, 44, 15, 1, false⟩, ⟨585, 586, 128, 44, 14, 1, false⟩,
   ⟨586, 587, 128, 44, 14, 1, false⟩, ⟨587, 588, 128, 44, 14, 1, false⟩,
   ⟨588, 589, 128, 44, 14, 1, false⟩, ⟨589, 590, 128, 44, 14, 1, false⟩,
   ⟨590, 591, 128, 44, 14, 1, false⟩, ⟨591, 592, 128, 44, 13, 1, false⟩,
   ⟨592, 593, 128, 44, 13, 1, false⟩, ⟨593, 594, 128, 44, 13, 1, false⟩,
   ⟨297, 298, 64, 44, 15, 1, false⟩, ⟨298, 299, 64, 44, 14, 1, false⟩,
   ⟨299, 300, 64, 44, 13, 1, false⟩, ⟨300, 301, 64, 44, 13, 1, false⟩,
   ⟨301, 302, 64, 44, 13, 1, false⟩, ⟨302, 303, 64, 44, 12, 1, false⟩,
   ⟨303, 304, 64, 44, 12, 1, false⟩, ⟨304, 305, 64, 44, 12, 1, false⟩,
   ⟨305, 306, 64, 44, 12, 1, false⟩, ⟨306, 307, 64, 44, 12, 1, false⟩,
   ⟨307, 308, 64, 44, 12, 1, false⟩, ⟨154, 155, 32, 44, 14, 1, false⟩,
   ⟨155, 156, 32, 44, 12, 1, false⟩, ⟨156, 157, 32, 44, 12, 1, false⟩,
   ⟨157, 158, 32, 44, 12, 1, false⟩, ⟨158, 159, 32, 44, 12, 1, false⟩,
   ⟨159, 160, 32, 44, 11, 1, false⟩, ⟨160, 161, 32, 43, 11, 1, false⟩,
   ⟨161, 162, 32, 43, 11, 1, false⟩, ⟨162, 163, 32, 43, 11, 1, false⟩,
   ⟨163, 164, 32, 43, 10, 1, false⟩, ⟨328, 331, 64, 43, 11, 1, false⟩]
private theorem b3b_09bbbbb_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3b_09bbbbb_pPos b3b_09bbbbb_pNeg b3b_09bbbbb_pPosCol b3b_09bbbbb_pNegCol
      10361 10368 26385 26400 20000 3 48 1 331 64 128 32 b3b_09bbbbb_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od3_g0_59 <|
  checkOddSegFast_nil (by decide)

private theorem b3b_09bbbbb_od3_g0 :
    OnRect 10361 10368 26385 26400 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_09bbbbb_alpha 48 1 3
        128 32 331 64) :=
  b3b_09bbbbb_gOddSeg 3 128 32 (by decide) 331 64 (by decide)
    b3b_09bbbbb_od3_g0_boxes rfl b3b_09bbbbb_od3_g0_ok

private theorem b3b_09bbbbb_od4_g0_0 :
    b3b_09bbbbb_odBoxOk 4
      ⟨3017, 3036, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_g0_1 :
    b3b_09bbbbb_odBoxOk 4
      ⟨6072, 6091, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_g0_2 :
    b3b_09bbbbb_odBoxOk 4
      ⟨6091, 6110, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_g0_3 :
    b3b_09bbbbb_odBoxOk 4
      ⟨6110, 6129, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_g0_4 :
    b3b_09bbbbb_odBoxOk 4
      ⟨6129, 6148, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_g0_5 :
    b3b_09bbbbb_odBoxOk 4
      ⟨12296, 12315, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_g0_6 :
    b3b_09bbbbb_odBoxOk 4
      ⟨12315, 12334, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_g0_7 :
    b3b_09bbbbb_odBoxOk 4
      ⟨12334, 12353, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_g0_8 :
    b3b_09bbbbb_odBoxOk 4
      ⟨12353, 12372, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_g0_9 :
    b3b_09bbbbb_odBoxOk 4
      ⟨12372, 12391, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_g0_10 :
    b3b_09bbbbb_odBoxOk 4
      ⟨12391, 12410, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_g0_11 :
    b3b_09bbbbb_odBoxOk 4
      ⟨12410, 12429, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_g0_12 :
    b3b_09bbbbb_odBoxOk 4
      ⟨12429, 12467, 2048, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_g0_13 :
    b3b_09bbbbb_odBoxOk 4
      ⟨12467, 12505, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_g0_14 :
    b3b_09bbbbb_odBoxOk 4
      ⟨12505, 12543, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_g0_15 :
    b3b_09bbbbb_odBoxOk 4
      ⟨12543, 12581, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_g0_16 :
    b3b_09bbbbb_odBoxOk 4
      ⟨12581, 12657, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_g0_17 :
    b3b_09bbbbb_odBoxOk 4
      ⟨12657, 12676, 2048, 42, 9, 1, false⟩ = true := by
  decide +kernel
private def b3b_09bbbbb_od4_g0_boxes : List OddFastBox :=
  [⟨3017, 3036, 512, 43, 12, 1, false⟩, ⟨6072, 6091, 1024, 43, 11, 1, false⟩,
   ⟨6091, 6110, 1024, 43, 11, 1, false⟩, ⟨6110, 6129, 1024, 43, 12, 1, false⟩,
   ⟨6129, 6148, 1024, 43, 13, 1, false⟩, ⟨12296, 12315, 2048, 42, 12, 1, false⟩,
   ⟨12315, 12334, 2048, 42, 13, 1, false⟩, ⟨12334, 12353, 2048, 42, 13, 1, false⟩,
   ⟨12353, 12372, 2048, 42, 13, 1, false⟩, ⟨12372, 12391, 2048, 42, 13, 1, false⟩,
   ⟨12391, 12410, 2048, 42, 13, 1, false⟩, ⟨12410, 12429, 2048, 42, 13, 1, false⟩,
   ⟨12429, 12467, 2048, 42, 15, 1, false⟩, ⟨12467, 12505, 2048, 42, 12, 1, false⟩,
   ⟨12505, 12543, 2048, 42, 11, 1, false⟩, ⟨12543, 12581, 2048, 42, 11, 1, false⟩,
   ⟨12581, 12657, 2048, 42, 12, 1, false⟩, ⟨12657, 12676, 2048, 42, 9, 1, false⟩]
private theorem b3b_09bbbbb_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3b_09bbbbb_pPos b3b_09bbbbb_pNeg b3b_09bbbbb_pPosCol b3b_09bbbbb_pNegCol
      10361 10368 26385 26400 20000 4 48 1 12676 2048 3017 512 b3b_09bbbbb_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od4_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od4_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od4_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od4_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od4_g0_17 <|
  checkOddSegFast_nil (by decide)

private theorem b3b_09bbbbb_od4_g0 :
    OnRect 10361 10368 26385 26400 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_09bbbbb_alpha 48 1 4
        3017 512 12676 2048) :=
  b3b_09bbbbb_gOddSeg 4 3017 512 (by decide) 12676 2048 (by decide)
    b3b_09bbbbb_od4_g0_boxes rfl b3b_09bbbbb_od4_g0_ok

private theorem b3b_09bbbbb_od6_g0_0 :
    b3b_09bbbbb_odBoxOk 6
      ⟨3753, 3767, 512, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_g0_1 :
    b3b_09bbbbb_odBoxOk 6
      ⟨3767, 3781, 512, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_g0_2 :
    b3b_09bbbbb_odBoxOk 6
      ⟨3781, 3788, 512, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_g0_3 :
    b3b_09bbbbb_odBoxOk 6
      ⟨3788, 3795, 512, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_g0_4 :
    b3b_09bbbbb_odBoxOk 6
      ⟨3795, 3802, 512, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_g0_5 :
    b3b_09bbbbb_odBoxOk 6
      ⟨3802, 3809, 512, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_g0_6 :
    b3b_09bbbbb_odBoxOk 6
      ⟨3809, 3816, 512, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_g0_7 :
    b3b_09bbbbb_odBoxOk 6
      ⟨3816, 3823, 512, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_g0_8 :
    b3b_09bbbbb_odBoxOk 6
      ⟨3823, 3837, 512, 41, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_g0_9 :
    b3b_09bbbbb_odBoxOk 6
      ⟨3837, 3851, 512, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_g0_10 :
    b3b_09bbbbb_odBoxOk 6
      ⟨3851, 3865, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private def b3b_09bbbbb_od6_g0_boxes : List OddFastBox :=
  [⟨3753, 3767, 512, 41, 12, 1, true⟩, ⟨3767, 3781, 512, 41, 13, 1, true⟩,
   ⟨3781, 3788, 512, 41, 11, 1, true⟩, ⟨3788, 3795, 512, 41, 11, 1, true⟩,
   ⟨3795, 3802, 512, 41, 12, 1, true⟩, ⟨3802, 3809, 512, 41, 12, 1, true⟩,
   ⟨3809, 3816, 512, 41, 12, 1, true⟩, ⟨3816, 3823, 512, 41, 11, 1, true⟩,
   ⟨3823, 3837, 512, 41, 14, 1, true⟩, ⟨3837, 3851, 512, 41, 12, 1, true⟩,
   ⟨3851, 3865, 512, 41, 12, 1, false⟩]
private theorem b3b_09bbbbb_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3b_09bbbbb_pPos b3b_09bbbbb_pNeg b3b_09bbbbb_pPosCol b3b_09bbbbb_pNegCol
      10361 10368 26385 26400 20000 6 48 1 3865 512 3753 512 b3b_09bbbbb_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od6_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od6_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od6_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od6_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbbbb_od6_g0_10 <|
  checkOddSegFast_nil (by decide)

private theorem b3b_09bbbbb_od6_g0 :
    OnRect 10361 10368 26385 26400 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_09bbbbb_alpha 48 1 6
        3753 512 3865 512) :=
  b3b_09bbbbb_gOddSeg 6 3753 512 (by decide) 3865 512 (by decide)
    b3b_09bbbbb_od6_g0_boxes rfl b3b_09bbbbb_od6_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
