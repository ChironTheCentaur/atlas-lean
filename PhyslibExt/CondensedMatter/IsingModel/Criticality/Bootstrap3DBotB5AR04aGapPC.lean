/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR04aCore

/-!
# Tile-level gap boxes for `b5ar_04a` (windows the parent `pcp022` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b5ar_04a_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b5ar_04a_m11 b5ar_04a_m12 b5ar_04a_m22
      b5ar_04a_m11Col b5ar_04a_m12Col b5ar_04a_m22Col
      b5ar_04a_hsI b5ar_04a_hσI b5ar_04a_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 62124 62208 165680 165765 120000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b5ar_04a_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b5ar_04a_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b5ar_04a_m11 b5ar_04a_m12 b5ar_04a_m22
    b5ar_04a_m11Col b5ar_04a_m12Col b5ar_04a_m22Col
    (by decide) (by decide) (by decide) b5ar_04a_mat_ok
    b5ar_04a_m11Col_ok b5ar_04a_m12Col_ok b5ar_04a_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b5ar_04a_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b5ar_04a_pPos b5ar_04a_pNeg
      b5ar_04a_pPosCol b5ar_04a_pNegCol
      62124 62208 165680 165765 120000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 62124 62208 165680 165765 120000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5ar_04a_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b5ar_04a_δ0I.Mem s35_scale
      (((165680 + 165765 - (62124 + 62208) : ℤ) : ℝ) / ((2 * 120000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b5ar_04a_hδI.Mem s35_scale
      (((165765 - 165680 + (62208 - 62124) : ℤ) : ℝ) / ((2 * 120000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b5ar_04a_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b5ar_04a_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b5ar_04a_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b5ar_04a_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b5ar_04a_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b5ar_04a_psi_ok
    b5ar_04a_pPosCol_ok b5ar_04a_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b5ar_04a_ev0_g0_0 :
    b5ar_04a_evBoxOk 0
      ⟨192, 193, 64, 23, 7, 1⟩ = true := by
  decide +kernel
private def b5ar_04a_ev0_g0_boxes : List EvenFastBox :=
  [⟨192, 193, 64, 23, 7, 1⟩]
private theorem b5ar_04a_ev0_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b5ar_04a_m11 b5ar_04a_m12 b5ar_04a_m22
      b5ar_04a_m11Col b5ar_04a_m12Col b5ar_04a_m22Col
      b5ar_04a_hsI b5ar_04a_hσI b5ar_04a_heI
      0 48 1 193 64 192 64 b5ar_04a_ev0_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev0_g0_0 <|
  checkEvenSegFast_nil (by decide)

private theorem b5ar_04a_ev0_g0 :
    OnRect 62124 62208 165680 165765 120000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b5ar_04a_alpha 48 1 0
        192 64 193 64) :=
  b5ar_04a_gEvenSeg 0 192 64 (by decide) 193 64 (by decide)
    b5ar_04a_ev0_g0_boxes rfl b5ar_04a_ev0_g0_ok

private theorem b5ar_04a_ev2_g0_0 :
    b5ar_04a_evBoxOk 2
      ⟨768, 769, 256, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev2_g0_1 :
    b5ar_04a_evBoxOk 2
      ⟨769, 771, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev2_g0_2 :
    b5ar_04a_evBoxOk 2
      ⟨771, 772, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private def b5ar_04a_ev2_g0_boxes : List EvenFastBox :=
  [⟨768, 769, 256, 27, 9, 1⟩, ⟨769, 771, 256, 23, 7, 1⟩, ⟨771, 772, 256, 27, 7, 1⟩]
private theorem b5ar_04a_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b5ar_04a_m11 b5ar_04a_m12 b5ar_04a_m22
      b5ar_04a_m11Col b5ar_04a_m12Col b5ar_04a_m22Col
      b5ar_04a_hsI b5ar_04a_hσI b5ar_04a_heI
      2 48 1 772 256 768 256 b5ar_04a_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev2_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev2_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem b5ar_04a_ev2_g0 :
    OnRect 62124 62208 165680 165765 120000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b5ar_04a_alpha 48 1 2
        768 256 772 256) :=
  b5ar_04a_gEvenSeg 2 768 256 (by decide) 772 256 (by decide)
    b5ar_04a_ev2_g0_boxes rfl b5ar_04a_ev2_g0_ok

private theorem b5ar_04a_ev2_g1_0 :
    b5ar_04a_evBoxOk 2
      ⟨11084, 11101, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev2_g1_1 :
    b5ar_04a_evBoxOk 2
      ⟨11101, 11118, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev2_g1_2 :
    b5ar_04a_evBoxOk 2
      ⟨11118, 11135, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev2_g1_3 :
    b5ar_04a_evBoxOk 2
      ⟨11135, 11152, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev2_g1_4 :
    b5ar_04a_evBoxOk 2
      ⟨11152, 11169, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev2_g1_5 :
    b5ar_04a_evBoxOk 2
      ⟨11169, 11186, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev2_g1_6 :
    b5ar_04a_evBoxOk 2
      ⟨11186, 11203, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev2_g1_7 :
    b5ar_04a_evBoxOk 2
      ⟨11203, 11220, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev2_g1_8 :
    b5ar_04a_evBoxOk 2
      ⟨11220, 11237, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev2_g1_9 :
    b5ar_04a_evBoxOk 2
      ⟨11237, 11254, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev2_g1_10 :
    b5ar_04a_evBoxOk 2
      ⟨11254, 11271, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev2_g1_11 :
    b5ar_04a_evBoxOk 2
      ⟨11271, 11288, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev2_g1_12 :
    b5ar_04a_evBoxOk 2
      ⟨11288, 11305, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev2_g1_13 :
    b5ar_04a_evBoxOk 2
      ⟨11305, 11322, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev2_g1_14 :
    b5ar_04a_evBoxOk 2
      ⟨11322, 11339, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev2_g1_15 :
    b5ar_04a_evBoxOk 2
      ⟨11339, 11356, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev2_g1_16 :
    b5ar_04a_evBoxOk 2
      ⟨11356, 11373, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev2_g1_17 :
    b5ar_04a_evBoxOk 2
      ⟨11373, 11390, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev2_g1_18 :
    b5ar_04a_evBoxOk 2
      ⟨11390, 11407, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev2_g1_19 :
    b5ar_04a_evBoxOk 2
      ⟨11407, 11424, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev2_g1_20 :
    b5ar_04a_evBoxOk 2
      ⟨11424, 11441, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev2_g1_21 :
    b5ar_04a_evBoxOk 2
      ⟨11441, 11458, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev2_g1_22 :
    b5ar_04a_evBoxOk 2
      ⟨11458, 11475, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev2_g1_23 :
    b5ar_04a_evBoxOk 2
      ⟨11475, 11492, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev2_g1_24 :
    b5ar_04a_evBoxOk 2
      ⟨11492, 11509, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev2_g1_25 :
    b5ar_04a_evBoxOk 2
      ⟨11509, 11526, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev2_g1_26 :
    b5ar_04a_evBoxOk 2
      ⟨11526, 11543, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev2_g1_27 :
    b5ar_04a_evBoxOk 2
      ⟨11543, 11560, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev2_g1_28 :
    b5ar_04a_evBoxOk 2
      ⟨11560, 11577, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev2_g1_29 :
    b5ar_04a_evBoxOk 2
      ⟨11577, 11594, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev2_g1_30 :
    b5ar_04a_evBoxOk 2
      ⟨11594, 11611, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev2_g1_31 :
    b5ar_04a_evBoxOk 2
      ⟨11611, 11628, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private def b5ar_04a_ev2_g1_boxes : List EvenFastBox :=
  [⟨11084, 11101, 2048, 22, 7, 1⟩, ⟨11101, 11118, 2048, 22, 7, 1⟩, ⟨11118, 11135, 2048, 22, 7, 1⟩,
   ⟨11135, 11152, 2048, 22, 7, 1⟩, ⟨11152, 11169, 2048, 22, 7, 1⟩, ⟨11169, 11186, 2048, 22, 7, 1⟩,
   ⟨11186, 11203, 2048, 22, 7, 1⟩, ⟨11203, 11220, 2048, 22, 7, 1⟩, ⟨11220, 11237, 2048, 22, 7, 1⟩,
   ⟨11237, 11254, 2048, 22, 7, 1⟩, ⟨11254, 11271, 2048, 22, 7, 1⟩, ⟨11271, 11288, 2048, 22, 7, 1⟩,
   ⟨11288, 11305, 2048, 22, 7, 1⟩, ⟨11305, 11322, 2048, 22, 7, 1⟩, ⟨11322, 11339, 2048, 22, 7, 1⟩,
   ⟨11339, 11356, 2048, 22, 7, 1⟩, ⟨11356, 11373, 2048, 22, 7, 1⟩, ⟨11373, 11390, 2048, 22, 7, 1⟩,
   ⟨11390, 11407, 2048, 22, 7, 1⟩, ⟨11407, 11424, 2048, 22, 7, 1⟩, ⟨11424, 11441, 2048, 22, 7, 1⟩,
   ⟨11441, 11458, 2048, 22, 7, 1⟩, ⟨11458, 11475, 2048, 22, 7, 1⟩, ⟨11475, 11492, 2048, 22, 7, 1⟩,
   ⟨11492, 11509, 2048, 22, 7, 1⟩, ⟨11509, 11526, 2048, 22, 7, 1⟩, ⟨11526, 11543, 2048, 22, 7, 1⟩,
   ⟨11543, 11560, 2048, 22, 7, 1⟩, ⟨11560, 11577, 2048, 22, 7, 1⟩, ⟨11577, 11594, 2048, 22, 7, 1⟩,
   ⟨11594, 11611, 2048, 22, 7, 1⟩, ⟨11611, 11628, 2048, 22, 7, 1⟩]
private theorem b5ar_04a_ev2_g1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b5ar_04a_m11 b5ar_04a_m12 b5ar_04a_m22
      b5ar_04a_m11Col b5ar_04a_m12Col b5ar_04a_m22Col
      b5ar_04a_hsI b5ar_04a_hσI b5ar_04a_heI
      2 48 1 11628 2048 11084 2048 b5ar_04a_ev2_g1_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev2_g1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev2_g1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev2_g1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev2_g1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev2_g1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev2_g1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev2_g1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev2_g1_7 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev2_g1_8 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev2_g1_9 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev2_g1_10 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev2_g1_11 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev2_g1_12 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev2_g1_13 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev2_g1_14 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev2_g1_15 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev2_g1_16 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev2_g1_17 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev2_g1_18 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev2_g1_19 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev2_g1_20 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev2_g1_21 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev2_g1_22 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev2_g1_23 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev2_g1_24 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev2_g1_25 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev2_g1_26 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev2_g1_27 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev2_g1_28 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev2_g1_29 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev2_g1_30 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev2_g1_31 <|
  checkEvenSegFast_nil (by decide)

private theorem b5ar_04a_ev2_g1 :
    OnRect 62124 62208 165680 165765 120000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b5ar_04a_alpha 48 1 2
        11084 2048 11628 2048) :=
  b5ar_04a_gEvenSeg 2 11084 2048 (by decide) 11628 2048 (by decide)
    b5ar_04a_ev2_g1_boxes rfl b5ar_04a_ev2_g1_ok

private theorem b5ar_04a_ev4_g0_0 :
    b5ar_04a_evBoxOk 4
      ⟨640, 641, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev4_g0_1 :
    b5ar_04a_evBoxOk 4
      ⟨641, 642, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private def b5ar_04a_ev4_g0_boxes : List EvenFastBox :=
  [⟨640, 641, 128, 22, 7, 1⟩, ⟨641, 642, 128, 22, 5, 1⟩]
private theorem b5ar_04a_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b5ar_04a_m11 b5ar_04a_m12 b5ar_04a_m22
      b5ar_04a_m11Col b5ar_04a_m12Col b5ar_04a_m22Col
      b5ar_04a_hsI b5ar_04a_hσI b5ar_04a_heI
      4 48 1 642 128 640 128 b5ar_04a_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev4_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem b5ar_04a_ev4_g0 :
    OnRect 62124 62208 165680 165765 120000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b5ar_04a_alpha 48 1 4
        640 128 642 128) :=
  b5ar_04a_gEvenSeg 4 640 128 (by decide) 642 128 (by decide)
    b5ar_04a_ev4_g0_boxes rfl b5ar_04a_ev4_g0_ok

private theorem b5ar_04a_ev4_g1_0 :
    b5ar_04a_evBoxOk 4
      ⟨2717, 2721, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev4_g1_1 :
    b5ar_04a_evBoxOk 4
      ⟨2721, 2725, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev4_g1_2 :
    b5ar_04a_evBoxOk 4
      ⟨2725, 2729, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev4_g1_3 :
    b5ar_04a_evBoxOk 4
      ⟨2729, 2733, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev4_g1_4 :
    b5ar_04a_evBoxOk 4
      ⟨2733, 2737, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev4_g1_5 :
    b5ar_04a_evBoxOk 4
      ⟨2737, 2741, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev4_g1_6 :
    b5ar_04a_evBoxOk 4
      ⟨2741, 2745, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev4_g1_7 :
    b5ar_04a_evBoxOk 4
      ⟨2745, 2749, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private def b5ar_04a_ev4_g1_boxes : List EvenFastBox :=
  [⟨2717, 2721, 512, 22, 6, 1⟩, ⟨2721, 2725, 512, 22, 7, 1⟩, ⟨2725, 2729, 512, 22, 7, 1⟩,
   ⟨2729, 2733, 512, 22, 7, 1⟩, ⟨2733, 2737, 512, 22, 7, 1⟩, ⟨2737, 2741, 512, 22, 6, 1⟩,
   ⟨2741, 2745, 512, 22, 6, 1⟩, ⟨2745, 2749, 512, 22, 6, 1⟩]
private theorem b5ar_04a_ev4_g1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b5ar_04a_m11 b5ar_04a_m12 b5ar_04a_m22
      b5ar_04a_m11Col b5ar_04a_m12Col b5ar_04a_m22Col
      b5ar_04a_hsI b5ar_04a_hσI b5ar_04a_heI
      4 48 1 2749 512 2717 512 b5ar_04a_ev4_g1_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev4_g1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev4_g1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev4_g1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev4_g1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev4_g1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev4_g1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev4_g1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev4_g1_7 <|
  checkEvenSegFast_nil (by decide)

private theorem b5ar_04a_ev4_g1 :
    OnRect 62124 62208 165680 165765 120000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b5ar_04a_alpha 48 1 4
        2717 512 2749 512) :=
  b5ar_04a_gEvenSeg 4 2717 512 (by decide) 2749 512 (by decide)
    b5ar_04a_ev4_g1_boxes rfl b5ar_04a_ev4_g1_ok

private theorem b5ar_04a_ev6_g0_0 :
    b5ar_04a_evBoxOk 6
      ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_g0_1 :
    b5ar_04a_evBoxOk 6
      ⟨1793, 1795, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_g0_2 :
    b5ar_04a_evBoxOk 6
      ⟨1795, 1796, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private def b5ar_04a_ev6_g0_boxes : List EvenFastBox :=
  [⟨1792, 1793, 256, 25, 7, 1⟩, ⟨1793, 1795, 256, 21, 7, 1⟩, ⟨1795, 1796, 256, 25, 6, 1⟩]
private theorem b5ar_04a_ev6_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b5ar_04a_m11 b5ar_04a_m12 b5ar_04a_m22
      b5ar_04a_m11Col b5ar_04a_m12Col b5ar_04a_m22Col
      b5ar_04a_hsI b5ar_04a_hσI b5ar_04a_heI
      6 48 1 1796 256 1792 256 b5ar_04a_ev6_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev6_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev6_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev6_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem b5ar_04a_ev6_g0 :
    OnRect 62124 62208 165680 165765 120000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b5ar_04a_alpha 48 1 6
        1792 256 1796 256) :=
  b5ar_04a_gEvenSeg 6 1792 256 (by decide) 1796 256 (by decide)
    b5ar_04a_ev6_g0_boxes rfl b5ar_04a_ev6_g0_ok

private theorem b5ar_04a_ev6_g1_0 :
    b5ar_04a_evBoxOk 6
      ⟨2492, 2495, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_g1_1 :
    b5ar_04a_evBoxOk 6
      ⟨2495, 2498, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_g1_2 :
    b5ar_04a_evBoxOk 6
      ⟨2498, 2501, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_g1_3 :
    b5ar_04a_evBoxOk 6
      ⟨2501, 2504, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_g1_4 :
    b5ar_04a_evBoxOk 6
      ⟨2504, 2507, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_g1_5 :
    b5ar_04a_evBoxOk 6
      ⟨2507, 2510, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_g1_6 :
    b5ar_04a_evBoxOk 6
      ⟨2510, 2513, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04a_ev6_g1_7 :
    b5ar_04a_evBoxOk 6
      ⟨2513, 2516, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private def b5ar_04a_ev6_g1_boxes : List EvenFastBox :=
  [⟨2492, 2495, 256, 20, 6, 1⟩, ⟨2495, 2498, 256, 20, 6, 1⟩, ⟨2498, 2501, 256, 20, 6, 1⟩,
   ⟨2501, 2504, 256, 20, 6, 1⟩, ⟨2504, 2507, 256, 20, 6, 1⟩, ⟨2507, 2510, 256, 20, 6, 1⟩,
   ⟨2510, 2513, 256, 20, 6, 1⟩, ⟨2513, 2516, 256, 20, 6, 1⟩]
private theorem b5ar_04a_ev6_g1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b5ar_04a_m11 b5ar_04a_m12 b5ar_04a_m22
      b5ar_04a_m11Col b5ar_04a_m12Col b5ar_04a_m22Col
      b5ar_04a_hsI b5ar_04a_hσI b5ar_04a_heI
      6 48 1 2516 256 2492 256 b5ar_04a_ev6_g1_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev6_g1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev6_g1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev6_g1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev6_g1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev6_g1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev6_g1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev6_g1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04a_ev6_g1_7 <|
  checkEvenSegFast_nil (by decide)

private theorem b5ar_04a_ev6_g1 :
    OnRect 62124 62208 165680 165765 120000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b5ar_04a_alpha 48 1 6
        2492 256 2516 256) :=
  b5ar_04a_gEvenSeg 6 2492 256 (by decide) 2516 256 (by decide)
    b5ar_04a_ev6_g1_boxes rfl b5ar_04a_ev6_g1_ok

private theorem b5ar_04a_od0_g0_0 :
    b5ar_04a_odBoxOk 0
      ⟨384, 387, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od0_g0_1 :
    b5ar_04a_odBoxOk 0
      ⟨387, 390, 128, 45, 9, 1, false⟩ = true := by
  decide +kernel
private def b5ar_04a_od0_g0_boxes : List OddFastBox :=
  [⟨384, 387, 128, 45, 14, 1, false⟩, ⟨387, 390, 128, 45, 9, 1, false⟩]
private theorem b5ar_04a_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_04a_pPos b5ar_04a_pNeg b5ar_04a_pPosCol b5ar_04a_pNegCol
      62124 62208 165680 165765 120000 0 48 1 390 128 384 128 b5ar_04a_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od0_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b5ar_04a_od0_g0 :
    OnRect 62124 62208 165680 165765 120000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5ar_04a_alpha 48 1 0
        384 128 390 128) :=
  b5ar_04a_gOddSeg 0 384 128 (by decide) 390 128 (by decide)
    b5ar_04a_od0_g0_boxes rfl b5ar_04a_od0_g0_ok

private theorem b5ar_04a_od0_g1_0 :
    b5ar_04a_odBoxOk 0
      ⟨7567, 7599, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od0_g1_1 :
    b5ar_04a_odBoxOk 0
      ⟨7599, 7631, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od0_g1_2 :
    b5ar_04a_odBoxOk 0
      ⟨7631, 7647, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od0_g1_3 :
    b5ar_04a_odBoxOk 0
      ⟨7647, 7663, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od0_g1_4 :
    b5ar_04a_odBoxOk 0
      ⟨7663, 7679, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od0_g1_5 :
    b5ar_04a_odBoxOk 0
      ⟨7679, 7695, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od0_g1_6 :
    b5ar_04a_odBoxOk 0
      ⟨7695, 7711, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od0_g1_7 :
    b5ar_04a_odBoxOk 0
      ⟨7711, 7727, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od0_g1_8 :
    b5ar_04a_odBoxOk 0
      ⟨7727, 7743, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od0_g1_9 :
    b5ar_04a_odBoxOk 0
      ⟨7743, 7759, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od0_g1_10 :
    b5ar_04a_odBoxOk 0
      ⟨7759, 7775, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od0_g1_11 :
    b5ar_04a_odBoxOk 0
      ⟨7775, 7807, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od0_g1_12 :
    b5ar_04a_odBoxOk 0
      ⟨7807, 7823, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private def b5ar_04a_od0_g1_boxes : List OddFastBox :=
  [⟨7567, 7599, 1024, 41, 11, 1, false⟩, ⟨7599, 7631, 1024, 41, 12, 1, false⟩,
   ⟨7631, 7647, 1024, 41, 10, 1, false⟩, ⟨7647, 7663, 1024, 41, 10, 1, false⟩,
   ⟨7663, 7679, 1024, 41, 10, 1, false⟩, ⟨7679, 7695, 1024, 41, 10, 1, false⟩,
   ⟨7695, 7711, 1024, 41, 10, 1, false⟩, ⟨7711, 7727, 1024, 41, 10, 1, false⟩,
   ⟨7727, 7743, 1024, 41, 10, 1, false⟩, ⟨7743, 7759, 1024, 41, 10, 1, false⟩,
   ⟨7759, 7775, 1024, 41, 9, 1, false⟩, ⟨7775, 7807, 1024, 41, 13, 1, false⟩,
   ⟨7807, 7823, 1024, 41, 9, 1, false⟩]
private theorem b5ar_04a_od0_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_04a_pPos b5ar_04a_pNeg b5ar_04a_pPosCol b5ar_04a_pNegCol
      62124 62208 165680 165765 120000 0 48 1 7823 1024 7567 1024 b5ar_04a_od0_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od0_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od0_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od0_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od0_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od0_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od0_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od0_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od0_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od0_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od0_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od0_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od0_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od0_g1_12 <|
  checkOddSegFast_nil (by decide)

private theorem b5ar_04a_od0_g1 :
    OnRect 62124 62208 165680 165765 120000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5ar_04a_alpha 48 1 0
        7567 1024 7823 1024) :=
  b5ar_04a_gOddSeg 0 7567 1024 (by decide) 7823 1024 (by decide)
    b5ar_04a_od0_g1_boxes rfl b5ar_04a_od0_g1_ok

private theorem b5ar_04a_od1_g0_0 :
    b5ar_04a_odBoxOk 1
      ⟨128, 129, 64, 46, 15, 1, true⟩ = true := by
  decide +kernel
private def b5ar_04a_od1_g0_boxes : List OddFastBox :=
  [⟨128, 129, 64, 46, 15, 1, true⟩]
private theorem b5ar_04a_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_04a_pPos b5ar_04a_pNeg b5ar_04a_pPosCol b5ar_04a_pNegCol
      62124 62208 165680 165765 120000 1 48 1 129 64 128 64 b5ar_04a_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od1_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b5ar_04a_od1_g0 :
    OnRect 62124 62208 165680 165765 120000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5ar_04a_alpha 48 1 1
        128 64 129 64) :=
  b5ar_04a_gOddSeg 1 128 64 (by decide) 129 64 (by decide)
    b5ar_04a_od1_g0_boxes rfl b5ar_04a_od1_g0_ok

private theorem b5ar_04a_od2_g0_0 :
    b5ar_04a_odBoxOk 2
      ⟨3449, 3513, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_1 :
    b5ar_04a_odBoxOk 2
      ⟨3513, 3545, 1024, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_2 :
    b5ar_04a_odBoxOk 2
      ⟨3545, 3577, 1024, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_3 :
    b5ar_04a_odBoxOk 2
      ⟨3577, 3609, 1024, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_4 :
    b5ar_04a_odBoxOk 2
      ⟨3609, 3641, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_5 :
    b5ar_04a_odBoxOk 2
      ⟨3641, 3657, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_6 :
    b5ar_04a_odBoxOk 2
      ⟨3657, 3673, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_7 :
    b5ar_04a_odBoxOk 2
      ⟨3673, 3689, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_8 :
    b5ar_04a_odBoxOk 2
      ⟨3689, 3705, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_9 :
    b5ar_04a_odBoxOk 2
      ⟨3705, 3721, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_10 :
    b5ar_04a_odBoxOk 2
      ⟨3721, 3737, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_11 :
    b5ar_04a_odBoxOk 2
      ⟨3737, 3753, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_12 :
    b5ar_04a_odBoxOk 2
      ⟨3753, 3769, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_13 :
    b5ar_04a_odBoxOk 2
      ⟨3769, 3785, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_14 :
    b5ar_04a_odBoxOk 2
      ⟨3785, 3801, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_15 :
    b5ar_04a_odBoxOk 2
      ⟨3801, 3817, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_16 :
    b5ar_04a_odBoxOk 2
      ⟨3817, 3833, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_17 :
    b5ar_04a_odBoxOk 2
      ⟨3833, 3849, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_18 :
    b5ar_04a_odBoxOk 2
      ⟨3849, 3865, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_19 :
    b5ar_04a_odBoxOk 2
      ⟨3865, 3881, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_20 :
    b5ar_04a_odBoxOk 2
      ⟨3881, 3897, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_21 :
    b5ar_04a_odBoxOk 2
      ⟨3897, 3913, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_22 :
    b5ar_04a_odBoxOk 2
      ⟨3913, 3929, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_23 :
    b5ar_04a_odBoxOk 2
      ⟨3929, 3945, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_24 :
    b5ar_04a_odBoxOk 2
      ⟨3945, 3961, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_25 :
    b5ar_04a_odBoxOk 2
      ⟨3961, 3977, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_26 :
    b5ar_04a_odBoxOk 2
      ⟨3977, 3993, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_27 :
    b5ar_04a_odBoxOk 2
      ⟨3993, 4009, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_28 :
    b5ar_04a_odBoxOk 2
      ⟨4009, 4025, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_29 :
    b5ar_04a_odBoxOk 2
      ⟨4025, 4041, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_30 :
    b5ar_04a_odBoxOk 2
      ⟨4041, 4057, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_31 :
    b5ar_04a_odBoxOk 2
      ⟨4057, 4073, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_32 :
    b5ar_04a_odBoxOk 2
      ⟨4073, 4089, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_33 :
    b5ar_04a_odBoxOk 2
      ⟨4089, 4105, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_34 :
    b5ar_04a_odBoxOk 2
      ⟨4105, 4121, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_35 :
    b5ar_04a_odBoxOk 2
      ⟨4121, 4137, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_36 :
    b5ar_04a_odBoxOk 2
      ⟨4137, 4153, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_37 :
    b5ar_04a_odBoxOk 2
      ⟨4153, 4169, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_38 :
    b5ar_04a_odBoxOk 2
      ⟨4169, 4185, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_39 :
    b5ar_04a_odBoxOk 2
      ⟨4185, 4201, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_40 :
    b5ar_04a_odBoxOk 2
      ⟨4201, 4217, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_41 :
    b5ar_04a_odBoxOk 2
      ⟨4217, 4233, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_42 :
    b5ar_04a_odBoxOk 2
      ⟨4233, 4249, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_43 :
    b5ar_04a_odBoxOk 2
      ⟨4249, 4265, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_44 :
    b5ar_04a_odBoxOk 2
      ⟨4265, 4281, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_45 :
    b5ar_04a_odBoxOk 2
      ⟨4281, 4297, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_46 :
    b5ar_04a_odBoxOk 2
      ⟨4297, 4313, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_47 :
    b5ar_04a_odBoxOk 2
      ⟨4313, 4329, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_48 :
    b5ar_04a_odBoxOk 2
      ⟨4329, 4345, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_49 :
    b5ar_04a_odBoxOk 2
      ⟨4345, 4361, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_50 :
    b5ar_04a_odBoxOk 2
      ⟨4361, 4377, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_51 :
    b5ar_04a_odBoxOk 2
      ⟨4377, 4393, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_52 :
    b5ar_04a_odBoxOk 2
      ⟨4393, 4401, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_53 :
    b5ar_04a_odBoxOk 2
      ⟨4401, 4409, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_54 :
    b5ar_04a_odBoxOk 2
      ⟨4409, 4417, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_55 :
    b5ar_04a_odBoxOk 2
      ⟨4417, 4425, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_56 :
    b5ar_04a_odBoxOk 2
      ⟨4425, 4433, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_57 :
    b5ar_04a_odBoxOk 2
      ⟨4433, 4441, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_58 :
    b5ar_04a_odBoxOk 2
      ⟨4441, 4449, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_59 :
    b5ar_04a_odBoxOk 2
      ⟨4449, 4457, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_60 :
    b5ar_04a_odBoxOk 2
      ⟨4457, 4465, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_61 :
    b5ar_04a_odBoxOk 2
      ⟨4465, 4473, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_62 :
    b5ar_04a_odBoxOk 2
      ⟨4473, 4481, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_63 :
    b5ar_04a_odBoxOk 2
      ⟨4481, 4489, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_64 :
    b5ar_04a_odBoxOk 2
      ⟨4489, 4497, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_65 :
    b5ar_04a_odBoxOk 2
      ⟨4497, 4505, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_66 :
    b5ar_04a_odBoxOk 2
      ⟨4505, 4513, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_67 :
    b5ar_04a_odBoxOk 2
      ⟨4513, 4521, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_68 :
    b5ar_04a_odBoxOk 2
      ⟨4521, 4529, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_69 :
    b5ar_04a_odBoxOk 2
      ⟨4529, 4537, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_70 :
    b5ar_04a_odBoxOk 2
      ⟨4537, 4545, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_71 :
    b5ar_04a_odBoxOk 2
      ⟨4545, 4553, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_72 :
    b5ar_04a_odBoxOk 2
      ⟨4553, 4561, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_73 :
    b5ar_04a_odBoxOk 2
      ⟨4561, 4569, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_74 :
    b5ar_04a_odBoxOk 2
      ⟨4569, 4577, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_75 :
    b5ar_04a_odBoxOk 2
      ⟨4577, 4585, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_76 :
    b5ar_04a_odBoxOk 2
      ⟨4585, 4593, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_77 :
    b5ar_04a_odBoxOk 2
      ⟨4593, 4601, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_78 :
    b5ar_04a_odBoxOk 2
      ⟨4601, 4609, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_79 :
    b5ar_04a_odBoxOk 2
      ⟨4609, 4617, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_80 :
    b5ar_04a_odBoxOk 2
      ⟨4617, 4625, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_81 :
    b5ar_04a_odBoxOk 2
      ⟨4625, 4633, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_82 :
    b5ar_04a_odBoxOk 2
      ⟨4633, 4641, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_83 :
    b5ar_04a_odBoxOk 2
      ⟨4641, 4649, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_84 :
    b5ar_04a_odBoxOk 2
      ⟨4649, 4657, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_85 :
    b5ar_04a_odBoxOk 2
      ⟨4657, 4665, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_86 :
    b5ar_04a_odBoxOk 2
      ⟨4665, 4681, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_87 :
    b5ar_04a_odBoxOk 2
      ⟨4681, 4697, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_88 :
    b5ar_04a_odBoxOk 2
      ⟨4697, 4713, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_89 :
    b5ar_04a_odBoxOk 2
      ⟨4713, 4729, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_90 :
    b5ar_04a_odBoxOk 2
      ⟨4729, 4745, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_91 :
    b5ar_04a_odBoxOk 2
      ⟨4745, 4761, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_92 :
    b5ar_04a_odBoxOk 2
      ⟨4761, 4777, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_93 :
    b5ar_04a_odBoxOk 2
      ⟨4777, 4793, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_94 :
    b5ar_04a_odBoxOk 2
      ⟨4793, 4809, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_95 :
    b5ar_04a_odBoxOk 2
      ⟨4809, 4825, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_96 :
    b5ar_04a_odBoxOk 2
      ⟨4825, 4841, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_97 :
    b5ar_04a_odBoxOk 2
      ⟨4841, 4857, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_98 :
    b5ar_04a_odBoxOk 2
      ⟨4857, 4873, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_99 :
    b5ar_04a_odBoxOk 2
      ⟨4873, 4889, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_100 :
    b5ar_04a_odBoxOk 2
      ⟨4889, 4905, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_101 :
    b5ar_04a_odBoxOk 2
      ⟨4905, 4921, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_102 :
    b5ar_04a_odBoxOk 2
      ⟨4921, 4937, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_103 :
    b5ar_04a_odBoxOk 2
      ⟨4937, 4953, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_104 :
    b5ar_04a_odBoxOk 2
      ⟨4953, 4969, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_105 :
    b5ar_04a_odBoxOk 2
      ⟨4969, 4985, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_106 :
    b5ar_04a_odBoxOk 2
      ⟨4985, 5001, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_107 :
    b5ar_04a_odBoxOk 2
      ⟨5001, 5033, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_108 :
    b5ar_04a_odBoxOk 2
      ⟨5033, 5065, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_109 :
    b5ar_04a_odBoxOk 2
      ⟨5065, 5097, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_110 :
    b5ar_04a_odBoxOk 2
      ⟨5097, 5129, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_111 :
    b5ar_04a_odBoxOk 2
      ⟨5129, 5161, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_112 :
    b5ar_04a_odBoxOk 2
      ⟨5161, 5193, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_113 :
    b5ar_04a_odBoxOk 2
      ⟨5193, 5225, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_114 :
    b5ar_04a_odBoxOk 2
      ⟨5225, 5257, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_115 :
    b5ar_04a_odBoxOk 2
      ⟨5257, 5289, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_116 :
    b5ar_04a_odBoxOk 2
      ⟨5289, 5321, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_117 :
    b5ar_04a_odBoxOk 2
      ⟨5321, 5353, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_118 :
    b5ar_04a_odBoxOk 2
      ⟨5353, 5385, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_119 :
    b5ar_04a_odBoxOk 2
      ⟨5385, 5417, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_120 :
    b5ar_04a_odBoxOk 2
      ⟨5417, 5449, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_121 :
    b5ar_04a_odBoxOk 2
      ⟨5449, 5481, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_122 :
    b5ar_04a_odBoxOk 2
      ⟨5481, 5513, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_123 :
    b5ar_04a_odBoxOk 2
      ⟨5513, 5545, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_124 :
    b5ar_04a_odBoxOk 2
      ⟨5545, 5577, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_125 :
    b5ar_04a_odBoxOk 2
      ⟨5577, 5609, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_126 :
    b5ar_04a_odBoxOk 2
      ⟨5609, 5641, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_127 :
    b5ar_04a_odBoxOk 2
      ⟨5641, 5673, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_128 :
    b5ar_04a_odBoxOk 2
      ⟨5673, 5705, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_129 :
    b5ar_04a_odBoxOk 2
      ⟨5705, 5737, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_130 :
    b5ar_04a_odBoxOk 2
      ⟨5737, 5769, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_131 :
    b5ar_04a_odBoxOk 2
      ⟨5769, 5801, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_132 :
    b5ar_04a_odBoxOk 2
      ⟨5801, 5833, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_133 :
    b5ar_04a_odBoxOk 2
      ⟨5833, 5865, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_134 :
    b5ar_04a_odBoxOk 2
      ⟨5865, 5897, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_135 :
    b5ar_04a_odBoxOk 2
      ⟨5897, 5929, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_136 :
    b5ar_04a_odBoxOk 2
      ⟨5929, 5961, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_137 :
    b5ar_04a_odBoxOk 2
      ⟨5961, 5993, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_138 :
    b5ar_04a_odBoxOk 2
      ⟨5993, 6025, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_139 :
    b5ar_04a_odBoxOk 2
      ⟨6025, 6057, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_140 :
    b5ar_04a_odBoxOk 2
      ⟨6057, 6089, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_g0_141 :
    b5ar_04a_odBoxOk 2
      ⟨6089, 6137, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private def b5ar_04a_od2_g0_boxes_c0 : List OddFastBox :=
  [⟨3449, 3513, 1024, 45, 12, 1, true⟩, ⟨3513, 3545, 1024, 45, 11, 1, true⟩,
   ⟨3545, 3577, 1024, 45, 11, 1, true⟩, ⟨3577, 3609, 1024, 45, 11, 1, true⟩,
   ⟨3609, 3641, 1024, 45, 14, 1, false⟩, ⟨3641, 3657, 1024, 45, 11, 1, false⟩,
   ⟨3657, 3673, 1024, 45, 11, 1, false⟩, ⟨3673, 3689, 1024, 45, 11, 1, false⟩,
   ⟨3689, 3705, 1024, 45, 12, 1, false⟩, ⟨3705, 3721, 1024, 45, 12, 1, false⟩,
   ⟨3721, 3737, 1024, 45, 12, 1, false⟩, ⟨3737, 3753, 1024, 45, 12, 1, false⟩,
   ⟨3753, 3769, 1024, 45, 13, 1, false⟩, ⟨3769, 3785, 1024, 45, 13, 1, false⟩,
   ⟨3785, 3801, 1024, 45, 13, 1, false⟩, ⟨3801, 3817, 1024, 45, 13, 1, false⟩,
   ⟨3817, 3833, 1024, 45, 13, 1, false⟩, ⟨3833, 3849, 1024, 45, 13, 1, false⟩,
   ⟨3849, 3865, 1024, 45, 14, 1, false⟩, ⟨3865, 3881, 1024, 45, 14, 1, false⟩,
   ⟨3881, 3897, 1024, 45, 14, 1, false⟩, ⟨3897, 3913, 1024, 45, 14, 1, false⟩,
   ⟨3913, 3929, 1024, 45, 14, 1, false⟩, ⟨3929, 3945, 1024, 45, 14, 1, false⟩,
   ⟨3945, 3961, 1024, 45, 14, 1, false⟩, ⟨3961, 3977, 1024, 45, 14, 1, false⟩,
   ⟨3977, 3993, 1024, 45, 13, 1, false⟩, ⟨3993, 4009, 1024, 45, 13, 1, false⟩,
   ⟨4009, 4025, 1024, 45, 13, 1, false⟩, ⟨4025, 4041, 1024, 45, 13, 1, false⟩,
   ⟨4041, 4057, 1024, 45, 13, 1, false⟩, ⟨4057, 4073, 1024, 45, 13, 1, false⟩,
   ⟨4073, 4089, 1024, 45, 13, 1, false⟩, ⟨4089, 4105, 1024, 45, 13, 1, false⟩,
   ⟨4105, 4121, 1024, 44, 13, 1, false⟩, ⟨4121, 4137, 1024, 44, 13, 1, false⟩,
   ⟨4137, 4153, 1024, 44, 13, 1, false⟩, ⟨4153, 4169, 1024, 44, 13, 1, false⟩,
   ⟨4169, 4185, 1024, 44, 13, 1, false⟩, ⟨4185, 4201, 1024, 44, 13, 1, false⟩,
   ⟨4201, 4217, 1024, 44, 13, 1, false⟩, ⟨4217, 4233, 1024, 44, 13, 1, false⟩,
   ⟨4233, 4249, 1024, 44, 13, 1, false⟩, ⟨4249, 4265, 1024, 44, 13, 1, false⟩,
   ⟨4265, 4281, 1024, 44, 13, 1, false⟩, ⟨4281, 4297, 1024, 44, 13, 1, false⟩,
   ⟨4297, 4313, 1024, 44, 14, 1, false⟩, ⟨4313, 4329, 1024, 44, 14, 1, false⟩,
   ⟨4329, 4345, 1024, 44, 14, 1, false⟩, ⟨4345, 4361, 1024, 44, 15, 1, false⟩,
   ⟨4361, 4377, 1024, 44, 15, 1, false⟩, ⟨4377, 4393, 1024, 44, 16, 1, false⟩,
   ⟨4393, 4401, 1024, 44, 13, 1, false⟩, ⟨4401, 4409, 1024, 44, 13, 1, false⟩,
   ⟨4409, 4417, 1024, 44, 13, 1, false⟩, ⟨4417, 4425, 1024, 44, 13, 1, false⟩,
   ⟨4425, 4433, 1024, 44, 13, 1, false⟩, ⟨4433, 4441, 1024, 44, 13, 1, false⟩,
   ⟨4441, 4449, 1024, 44, 13, 1, false⟩, ⟨4449, 4457, 1024, 44, 13, 1, false⟩]
private def b5ar_04a_od2_g0_boxes_c1 : List OddFastBox :=
  [⟨4457, 4465, 1024, 44, 13, 1, false⟩, ⟨4465, 4473, 1024, 44, 13, 1, false⟩,
   ⟨4473, 4481, 1024, 44, 13, 1, false⟩, ⟨4481, 4489, 1024, 44, 13, 1, false⟩,
   ⟨4489, 4497, 1024, 44, 13, 1, false⟩, ⟨4497, 4505, 1024, 44, 14, 1, false⟩,
   ⟨4505, 4513, 1024, 44, 14, 1, false⟩, ⟨4513, 4521, 1024, 44, 14, 1, false⟩,
   ⟨4521, 4529, 1024, 44, 14, 1, false⟩, ⟨4529, 4537, 1024, 44, 14, 1, false⟩,
   ⟨4537, 4545, 1024, 44, 14, 1, false⟩, ⟨4545, 4553, 1024, 44, 14, 1, false⟩,
   ⟨4553, 4561, 1024, 44, 14, 1, false⟩, ⟨4561, 4569, 1024, 44, 13, 1, false⟩,
   ⟨4569, 4577, 1024, 44, 13, 1, false⟩, ⟨4577, 4585, 1024, 44, 13, 1, false⟩,
   ⟨4585, 4593, 1024, 44, 13, 1, false⟩, ⟨4593, 4601, 1024, 44, 13, 1, false⟩,
   ⟨4601, 4609, 1024, 44, 13, 1, false⟩, ⟨4609, 4617, 1024, 44, 13, 1, false⟩,
   ⟨4617, 4625, 1024, 44, 13, 1, false⟩, ⟨4625, 4633, 1024, 44, 13, 1, false⟩,
   ⟨4633, 4641, 1024, 44, 13, 1, false⟩, ⟨4641, 4649, 1024, 44, 13, 1, false⟩,
   ⟨4649, 4657, 1024, 44, 13, 1, false⟩, ⟨4657, 4665, 1024, 44, 13, 1, false⟩,
   ⟨4665, 4681, 1024, 44, 15, 1, false⟩, ⟨4681, 4697, 1024, 44, 14, 1, false⟩,
   ⟨4697, 4713, 1024, 44, 14, 1, false⟩, ⟨4713, 4729, 1024, 44, 13, 1, false⟩,
   ⟨4729, 4745, 1024, 44, 13, 1, false⟩, ⟨4745, 4761, 1024, 44, 13, 1, false⟩,
   ⟨4761, 4777, 1024, 44, 13, 1, false⟩, ⟨4777, 4793, 1024, 44, 13, 1, false⟩,
   ⟨4793, 4809, 1024, 44, 12, 1, false⟩, ⟨4809, 4825, 1024, 44, 12, 1, false⟩,
   ⟨4825, 4841, 1024, 44, 12, 1, false⟩, ⟨4841, 4857, 1024, 44, 12, 1, false⟩,
   ⟨4857, 4873, 1024, 44, 12, 1, false⟩, ⟨4873, 4889, 1024, 44, 11, 1, false⟩,
   ⟨4889, 4905, 1024, 44, 11, 1, false⟩, ⟨4905, 4921, 1024, 44, 11, 1, false⟩,
   ⟨4921, 4937, 1024, 44, 11, 1, false⟩, ⟨4937, 4953, 1024, 44, 11, 1, false⟩,
   ⟨4953, 4969, 1024, 44, 11, 1, false⟩, ⟨4969, 4985, 1024, 44, 11, 1, false⟩,
   ⟨4985, 5001, 1024, 44, 11, 1, false⟩, ⟨5001, 5033, 1024, 44, 14, 1, false⟩,
   ⟨5033, 5065, 1024, 44, 13, 1, false⟩, ⟨5065, 5097, 1024, 44, 13, 1, false⟩,
   ⟨5097, 5129, 1024, 44, 12, 1, false⟩, ⟨5129, 5161, 1024, 43, 12, 1, false⟩,
   ⟨5161, 5193, 1024, 43, 11, 1, false⟩, ⟨5193, 5225, 1024, 43, 11, 1, false⟩,
   ⟨5225, 5257, 1024, 43, 11, 1, false⟩, ⟨5257, 5289, 1024, 43, 11, 1, false⟩,
   ⟨5289, 5321, 1024, 43, 11, 1, false⟩, ⟨5321, 5353, 1024, 43, 11, 1, false⟩,
   ⟨5353, 5385, 1024, 43, 11, 1, false⟩, ⟨5385, 5417, 1024, 43, 11, 1, false⟩]
private def b5ar_04a_od2_g0_boxes_c2 : List OddFastBox :=
  [⟨5417, 5449, 1024, 43, 11, 1, false⟩, ⟨5449, 5481, 1024, 43, 11, 1, false⟩,
   ⟨5481, 5513, 1024, 43, 11, 1, false⟩, ⟨5513, 5545, 1024, 43, 10, 1, false⟩,
   ⟨5545, 5577, 1024, 43, 10, 1, false⟩, ⟨5577, 5609, 1024, 43, 10, 1, false⟩,
   ⟨5609, 5641, 1024, 43, 10, 1, false⟩, ⟨5641, 5673, 1024, 43, 10, 1, false⟩,
   ⟨5673, 5705, 1024, 43, 10, 1, false⟩, ⟨5705, 5737, 1024, 43, 10, 1, false⟩,
   ⟨5737, 5769, 1024, 43, 10, 1, false⟩, ⟨5769, 5801, 1024, 43, 10, 1, false⟩,
   ⟨5801, 5833, 1024, 43, 10, 1, false⟩, ⟨5833, 5865, 1024, 43, 9, 1, false⟩,
   ⟨5865, 5897, 1024, 43, 9, 1, false⟩, ⟨5897, 5929, 1024, 43, 9, 1, false⟩,
   ⟨5929, 5961, 1024, 43, 9, 1, false⟩, ⟨5961, 5993, 1024, 43, 9, 1, false⟩,
   ⟨5993, 6025, 1024, 43, 9, 1, false⟩, ⟨6025, 6057, 1024, 43, 9, 1, false⟩,
   ⟨6057, 6089, 1024, 43, 9, 1, false⟩, ⟨6089, 6137, 1024, 43, 11, 1, false⟩]
private def b5ar_04a_od2_g0_boxes : List OddFastBox :=
  b5ar_04a_od2_g0_boxes_c0 ++ b5ar_04a_od2_g0_boxes_c1 ++ b5ar_04a_od2_g0_boxes_c2
private theorem b5ar_04a_od2_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_04a_pPos b5ar_04a_pNeg b5ar_04a_pPosCol b5ar_04a_pNegCol
      62124 62208 165680 165765 120000 2 48 1 6137 1024
      4457 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_04a_pPos b5ar_04a_pNeg b5ar_04a_pPosCol b5ar_04a_pNegCol
      62124 62208 165680 165765 120000 2 48 1 6137 1024
      3449 1024 (b5ar_04a_od2_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_59 <|
  hr
private theorem b5ar_04a_od2_g0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_04a_pPos b5ar_04a_pNeg b5ar_04a_pPosCol b5ar_04a_pNegCol
      62124 62208 165680 165765 120000 2 48 1 6137 1024
      5417 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_04a_pPos b5ar_04a_pNeg b5ar_04a_pPosCol b5ar_04a_pNegCol
      62124 62208 165680 165765 120000 2 48 1 6137 1024
      4457 1024 (b5ar_04a_od2_g0_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_83 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_84 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_85 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_86 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_87 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_88 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_89 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_90 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_91 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_92 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_93 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_94 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_95 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_96 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_97 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_98 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_99 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_100 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_101 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_102 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_103 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_104 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_105 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_106 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_107 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_108 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_109 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_110 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_111 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_112 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_113 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_114 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_115 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_116 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_117 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_118 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_119 <|
  hr
private theorem b5ar_04a_od2_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_04a_pPos b5ar_04a_pNeg b5ar_04a_pPosCol b5ar_04a_pNegCol
      62124 62208 165680 165765 120000 2 48 1 6137 1024
      5417 1024 b5ar_04a_od2_g0_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_120 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_121 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_122 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_123 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_124 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_125 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_126 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_127 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_128 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_129 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_130 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_131 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_132 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_133 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_134 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_135 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_136 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_137 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_138 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_139 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_140 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od2_g0_141 <|
  checkOddSegFast_nil (by decide)
private theorem b5ar_04a_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_04a_pPos b5ar_04a_pNeg b5ar_04a_pPosCol b5ar_04a_pNegCol
      62124 62208 165680 165765 120000 2 48 1 6137 1024
      3449 1024 b5ar_04a_od2_g0_boxes = true :=
  b5ar_04a_od2_g0_ok_s0 <|
  b5ar_04a_od2_g0_ok_s1 <|
  b5ar_04a_od2_g0_ok_last

private theorem b5ar_04a_od2_g0 :
    OnRect 62124 62208 165680 165765 120000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5ar_04a_alpha 48 1 2
        3449 1024 6137 1024) :=
  b5ar_04a_gOddSeg 2 3449 1024 (by decide) 6137 1024 (by decide)
    b5ar_04a_od2_g0_boxes rfl b5ar_04a_od2_g0_ok

private theorem b5ar_04a_od3_g0_0 :
    b5ar_04a_odBoxOk 3
      ⟨128, 129, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_1 :
    b5ar_04a_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_2 :
    b5ar_04a_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_3 :
    b5ar_04a_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_4 :
    b5ar_04a_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_5 :
    b5ar_04a_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_6 :
    b5ar_04a_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_7 :
    b5ar_04a_odBoxOk 3
      ⟨135, 136, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_8 :
    b5ar_04a_odBoxOk 3
      ⟨136, 137, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_9 :
    b5ar_04a_odBoxOk 3
      ⟨137, 138, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_10 :
    b5ar_04a_odBoxOk 3
      ⟨138, 139, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_11 :
    b5ar_04a_odBoxOk 3
      ⟨139, 140, 32, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_12 :
    b5ar_04a_odBoxOk 3
      ⟨280, 281, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_13 :
    b5ar_04a_odBoxOk 3
      ⟨281, 282, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_14 :
    b5ar_04a_odBoxOk 3
      ⟨282, 283, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_15 :
    b5ar_04a_odBoxOk 3
      ⟨283, 284, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_16 :
    b5ar_04a_odBoxOk 3
      ⟨284, 285, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_17 :
    b5ar_04a_odBoxOk 3
      ⟨285, 286, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_18 :
    b5ar_04a_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_19 :
    b5ar_04a_odBoxOk 3
      ⟨287, 288, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_20 :
    b5ar_04a_odBoxOk 3
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_21 :
    b5ar_04a_odBoxOk 3
      ⟨289, 290, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_22 :
    b5ar_04a_odBoxOk 3
      ⟨290, 291, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_23 :
    b5ar_04a_odBoxOk 3
      ⟨291, 292, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_24 :
    b5ar_04a_odBoxOk 3
      ⟨292, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_25 :
    b5ar_04a_odBoxOk 3
      ⟨293, 294, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_26 :
    b5ar_04a_odBoxOk 3
      ⟨294, 295, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_27 :
    b5ar_04a_odBoxOk 3
      ⟨295, 296, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_28 :
    b5ar_04a_odBoxOk 3
      ⟨296, 297, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_29 :
    b5ar_04a_odBoxOk 3
      ⟨297, 298, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_30 :
    b5ar_04a_odBoxOk 3
      ⟨298, 299, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_31 :
    b5ar_04a_odBoxOk 3
      ⟨299, 300, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_32 :
    b5ar_04a_odBoxOk 3
      ⟨300, 301, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_33 :
    b5ar_04a_odBoxOk 3
      ⟨301, 302, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_34 :
    b5ar_04a_odBoxOk 3
      ⟨302, 303, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_35 :
    b5ar_04a_odBoxOk 3
      ⟨303, 304, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_36 :
    b5ar_04a_odBoxOk 3
      ⟨304, 305, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_37 :
    b5ar_04a_odBoxOk 3
      ⟨305, 306, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_38 :
    b5ar_04a_odBoxOk 3
      ⟨306, 307, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_39 :
    b5ar_04a_odBoxOk 3
      ⟨307, 308, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_40 :
    b5ar_04a_odBoxOk 3
      ⟨308, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_41 :
    b5ar_04a_odBoxOk 3
      ⟨309, 310, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_42 :
    b5ar_04a_odBoxOk 3
      ⟨310, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_43 :
    b5ar_04a_odBoxOk 3
      ⟨311, 312, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_44 :
    b5ar_04a_odBoxOk 3
      ⟨312, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_45 :
    b5ar_04a_odBoxOk 3
      ⟨313, 314, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_46 :
    b5ar_04a_odBoxOk 3
      ⟨314, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_47 :
    b5ar_04a_odBoxOk 3
      ⟨315, 316, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_48 :
    b5ar_04a_odBoxOk 3
      ⟨316, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_49 :
    b5ar_04a_odBoxOk 3
      ⟨317, 318, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_50 :
    b5ar_04a_odBoxOk 3
      ⟨318, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_51 :
    b5ar_04a_odBoxOk 3
      ⟨319, 320, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_52 :
    b5ar_04a_odBoxOk 3
      ⟨320, 321, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_53 :
    b5ar_04a_odBoxOk 3
      ⟨321, 322, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_54 :
    b5ar_04a_odBoxOk 3
      ⟨322, 323, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_55 :
    b5ar_04a_odBoxOk 3
      ⟨323, 324, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_56 :
    b5ar_04a_odBoxOk 3
      ⟨324, 325, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_57 :
    b5ar_04a_odBoxOk 3
      ⟨325, 327, 64, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_58 :
    b5ar_04a_odBoxOk 3
      ⟨327, 329, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_59 :
    b5ar_04a_odBoxOk 3
      ⟨329, 331, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_60 :
    b5ar_04a_odBoxOk 3
      ⟨331, 333, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_61 :
    b5ar_04a_odBoxOk 3
      ⟨333, 335, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_62 :
    b5ar_04a_odBoxOk 3
      ⟨335, 337, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_63 :
    b5ar_04a_odBoxOk 3
      ⟨337, 339, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_64 :
    b5ar_04a_odBoxOk 3
      ⟨339, 341, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_65 :
    b5ar_04a_odBoxOk 3
      ⟨341, 343, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_66 :
    b5ar_04a_odBoxOk 3
      ⟨343, 345, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_67 :
    b5ar_04a_odBoxOk 3
      ⟨345, 347, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od3_g0_68 :
    b5ar_04a_odBoxOk 3
      ⟨347, 350, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private def b5ar_04a_od3_g0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 13, 1, true⟩, ⟨129, 130, 32, 44, 13, 1, true⟩,
   ⟨130, 131, 32, 44, 12, 1, true⟩, ⟨131, 132, 32, 44, 12, 1, true⟩,
   ⟨132, 133, 32, 44, 12, 1, true⟩, ⟨133, 134, 32, 44, 12, 1, true⟩,
   ⟨134, 135, 32, 44, 13, 1, true⟩, ⟨135, 136, 32, 44, 13, 1, true⟩,
   ⟨136, 137, 32, 44, 14, 1, true⟩, ⟨137, 138, 32, 44, 14, 1, true⟩,
   ⟨138, 139, 32, 44, 15, 1, true⟩, ⟨139, 140, 32, 44, 16, 4, true⟩,
   ⟨280, 281, 64, 44, 12, 1, true⟩, ⟨281, 282, 64, 44, 12, 1, true⟩,
   ⟨282, 283, 64, 44, 12, 1, true⟩, ⟨283, 284, 64, 44, 12, 1, true⟩,
   ⟨284, 285, 64, 44, 12, 1, true⟩, ⟨285, 286, 64, 44, 12, 1, true⟩,
   ⟨286, 287, 64, 44, 13, 1, true⟩, ⟨287, 288, 64, 44, 13, 1, true⟩,
   ⟨288, 289, 64, 44, 13, 1, false⟩, ⟨289, 290, 64, 44, 13, 1, false⟩,
   ⟨290, 291, 64, 44, 13, 1, false⟩, ⟨291, 292, 64, 44, 13, 1, false⟩,
   ⟨292, 293, 64, 44, 13, 1, false⟩, ⟨293, 294, 64, 44, 13, 1, false⟩,
   ⟨294, 295, 64, 44, 13, 1, false⟩, ⟨295, 296, 64, 44, 13, 1, false⟩,
   ⟨296, 297, 64, 44, 13, 1, false⟩, ⟨297, 298, 64, 44, 13, 1, false⟩,
   ⟨298, 299, 64, 44, 13, 1, false⟩, ⟨299, 300, 64, 44, 13, 1, false⟩,
   ⟨300, 301, 64, 44, 13, 1, false⟩, ⟨301, 302, 64, 44, 13, 1, false⟩,
   ⟨302, 303, 64, 44, 13, 1, false⟩, ⟨303, 304, 64, 44, 13, 1, false⟩,
   ⟨304, 305, 64, 44, 13, 1, false⟩, ⟨305, 306, 64, 44, 13, 1, false⟩,
   ⟨306, 307, 64, 44, 13, 1, false⟩, ⟨307, 308, 64, 44, 13, 1, false⟩,
   ⟨308, 309, 64, 44, 12, 1, false⟩, ⟨309, 310, 64, 44, 12, 1, false⟩,
   ⟨310, 311, 64, 44, 12, 1, false⟩, ⟨311, 312, 64, 44, 12, 1, false⟩,
   ⟨312, 313, 64, 44, 12, 1, false⟩, ⟨313, 314, 64, 44, 12, 1, false⟩,
   ⟨314, 315, 64, 44, 12, 1, false⟩, ⟨315, 316, 64, 44, 12, 1, false⟩,
   ⟨316, 317, 64, 44, 12, 1, false⟩, ⟨317, 318, 64, 44, 12, 1, false⟩,
   ⟨318, 319, 64, 44, 12, 1, false⟩, ⟨319, 320, 64, 44, 12, 1, false⟩,
   ⟨320, 321, 64, 43, 12, 1, false⟩, ⟨321, 322, 64, 43, 12, 1, false⟩,
   ⟨322, 323, 64, 43, 12, 1, false⟩, ⟨323, 324, 64, 43, 12, 1, false⟩,
   ⟨324, 325, 64, 43, 12, 1, false⟩, ⟨325, 327, 64, 43, 15, 1, false⟩,
   ⟨327, 329, 64, 43, 13, 1, false⟩, ⟨329, 331, 64, 43, 12, 1, false⟩,
   ⟨331, 333, 64, 43, 12, 1, false⟩, ⟨333, 335, 64, 43, 12, 1, false⟩,
   ⟨335, 337, 64, 43, 11, 1, false⟩, ⟨337, 339, 64, 43, 11, 1, false⟩,
   ⟨339, 341, 64, 43, 10, 1, false⟩, ⟨341, 343, 64, 43, 10, 1, false⟩,
   ⟨343, 345, 64, 43, 10, 1, false⟩, ⟨345, 347, 64, 43, 10, 1, false⟩,
   ⟨347, 350, 64, 43, 10, 1, false⟩]
private theorem b5ar_04a_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_04a_pPos b5ar_04a_pNeg b5ar_04a_pPosCol b5ar_04a_pNegCol
      62124 62208 165680 165765 120000 3 48 1 350 64 128 32 b5ar_04a_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od3_g0_68 <|
  checkOddSegFast_nil (by decide)

private theorem b5ar_04a_od3_g0 :
    OnRect 62124 62208 165680 165765 120000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5ar_04a_alpha 48 1 3
        128 32 350 64) :=
  b5ar_04a_gOddSeg 3 128 32 (by decide) 350 64 (by decide)
    b5ar_04a_od3_g0_boxes rfl b5ar_04a_od3_g0_ok

private theorem b5ar_04a_od4_g0_0 :
    b5ar_04a_odBoxOk 4
      ⟨3047, 3059, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od4_g0_1 :
    b5ar_04a_odBoxOk 4
      ⟨3059, 3071, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od4_g0_2 :
    b5ar_04a_odBoxOk 4
      ⟨3071, 3083, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od4_g0_3 :
    b5ar_04a_odBoxOk 4
      ⟨3083, 3095, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od4_g0_4 :
    b5ar_04a_odBoxOk 4
      ⟨3095, 3107, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od4_g0_5 :
    b5ar_04a_odBoxOk 4
      ⟨3107, 3113, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od4_g0_6 :
    b5ar_04a_odBoxOk 4
      ⟨3113, 3119, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od4_g0_7 :
    b5ar_04a_odBoxOk 4
      ⟨3119, 3125, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od4_g0_8 :
    b5ar_04a_odBoxOk 4
      ⟨3125, 3131, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od4_g0_9 :
    b5ar_04a_odBoxOk 4
      ⟨3131, 3137, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od4_g0_10 :
    b5ar_04a_odBoxOk 4
      ⟨3137, 3143, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od4_g0_11 :
    b5ar_04a_odBoxOk 4
      ⟨3143, 3149, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od4_g0_12 :
    b5ar_04a_odBoxOk 4
      ⟨3149, 3155, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od4_g0_13 :
    b5ar_04a_odBoxOk 4
      ⟨3155, 3161, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od4_g0_14 :
    b5ar_04a_odBoxOk 4
      ⟨3161, 3167, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od4_g0_15 :
    b5ar_04a_odBoxOk 4
      ⟨3167, 3173, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od4_g0_16 :
    b5ar_04a_odBoxOk 4
      ⟨3173, 3179, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od4_g0_17 :
    b5ar_04a_odBoxOk 4
      ⟨3179, 3191, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od4_g0_18 :
    b5ar_04a_odBoxOk 4
      ⟨3191, 3203, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od4_g0_19 :
    b5ar_04a_odBoxOk 4
      ⟨3203, 3215, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od4_g0_20 :
    b5ar_04a_odBoxOk 4
      ⟨3215, 3227, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od4_g0_21 :
    b5ar_04a_odBoxOk 4
      ⟨3227, 3239, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private def b5ar_04a_od4_g0_boxes : List OddFastBox :=
  [⟨3047, 3059, 512, 43, 10, 1, false⟩, ⟨3059, 3071, 512, 43, 11, 1, false⟩,
   ⟨3071, 3083, 512, 43, 11, 1, false⟩, ⟨3083, 3095, 512, 42, 11, 1, false⟩,
   ⟨3095, 3107, 512, 42, 14, 1, false⟩, ⟨3107, 3113, 512, 42, 11, 1, false⟩,
   ⟨3113, 3119, 512, 42, 12, 1, false⟩, ⟨3119, 3125, 512, 42, 12, 1, false⟩,
   ⟨3125, 3131, 512, 42, 13, 1, false⟩, ⟨3131, 3137, 512, 42, 13, 1, false⟩,
   ⟨3137, 3143, 512, 42, 14, 1, false⟩, ⟨3143, 3149, 512, 42, 14, 1, false⟩,
   ⟨3149, 3155, 512, 42, 13, 1, false⟩, ⟨3155, 3161, 512, 42, 13, 1, false⟩,
   ⟨3161, 3167, 512, 42, 12, 1, false⟩, ⟨3167, 3173, 512, 42, 11, 1, false⟩,
   ⟨3173, 3179, 512, 42, 11, 1, false⟩, ⟨3179, 3191, 512, 42, 13, 1, false⟩,
   ⟨3191, 3203, 512, 42, 11, 1, false⟩, ⟨3203, 3215, 512, 42, 11, 1, false⟩,
   ⟨3215, 3227, 512, 42, 11, 1, false⟩, ⟨3227, 3239, 512, 42, 10, 1, false⟩]
private theorem b5ar_04a_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_04a_pPos b5ar_04a_pNeg b5ar_04a_pPosCol b5ar_04a_pNegCol
      62124 62208 165680 165765 120000 4 48 1 3239 512 3047 512 b5ar_04a_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od4_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od4_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od4_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od4_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od4_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od4_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od4_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od4_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od4_g0_21 <|
  checkOddSegFast_nil (by decide)

private theorem b5ar_04a_od4_g0 :
    OnRect 62124 62208 165680 165765 120000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5ar_04a_alpha 48 1 4
        3047 512 3239 512) :=
  b5ar_04a_gOddSeg 4 3047 512 (by decide) 3239 512 (by decide)
    b5ar_04a_od4_g0_boxes rfl b5ar_04a_od4_g0_ok

private theorem b5ar_04a_od5_g0_0 :
    b5ar_04a_odBoxOk 5
      ⟨199, 200, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_1 :
    b5ar_04a_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_2 :
    b5ar_04a_odBoxOk 5
      ⟨402, 403, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_3 :
    b5ar_04a_odBoxOk 5
      ⟨403, 404, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_4 :
    b5ar_04a_odBoxOk 5
      ⟨404, 405, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_5 :
    b5ar_04a_odBoxOk 5
      ⟨405, 406, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_6 :
    b5ar_04a_odBoxOk 5
      ⟨406, 407, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_7 :
    b5ar_04a_odBoxOk 5
      ⟨407, 408, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_8 :
    b5ar_04a_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_9 :
    b5ar_04a_odBoxOk 5
      ⟨409, 410, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_10 :
    b5ar_04a_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_11 :
    b5ar_04a_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_12 :
    b5ar_04a_odBoxOk 5
      ⟨412, 413, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_13 :
    b5ar_04a_odBoxOk 5
      ⟨413, 415, 64, 42, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_14 :
    b5ar_04a_odBoxOk 5
      ⟨415, 417, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_15 :
    b5ar_04a_odBoxOk 5
      ⟨417, 418, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_16 :
    b5ar_04a_odBoxOk 5
      ⟨209, 210, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_17 :
    b5ar_04a_odBoxOk 5
      ⟨210, 211, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_18 :
    b5ar_04a_odBoxOk 5
      ⟨211, 212, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_19 :
    b5ar_04a_odBoxOk 5
      ⟨212, 213, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_20 :
    b5ar_04a_odBoxOk 5
      ⟨213, 214, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_21 :
    b5ar_04a_odBoxOk 5
      ⟨214, 215, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_22 :
    b5ar_04a_odBoxOk 5
      ⟨215, 216, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_23 :
    b5ar_04a_odBoxOk 5
      ⟨216, 217, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_24 :
    b5ar_04a_odBoxOk 5
      ⟨217, 218, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_25 :
    b5ar_04a_odBoxOk 5
      ⟨218, 219, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_26 :
    b5ar_04a_odBoxOk 5
      ⟨219, 220, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_27 :
    b5ar_04a_odBoxOk 5
      ⟨220, 221, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_28 :
    b5ar_04a_odBoxOk 5
      ⟨221, 222, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_29 :
    b5ar_04a_odBoxOk 5
      ⟨444, 445, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_30 :
    b5ar_04a_odBoxOk 5
      ⟨445, 446, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_31 :
    b5ar_04a_odBoxOk 5
      ⟨446, 447, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_32 :
    b5ar_04a_odBoxOk 5
      ⟨447, 448, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_33 :
    b5ar_04a_odBoxOk 5
      ⟨448, 449, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_34 :
    b5ar_04a_odBoxOk 5
      ⟨449, 450, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_35 :
    b5ar_04a_odBoxOk 5
      ⟨450, 451, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_36 :
    b5ar_04a_odBoxOk 5
      ⟨451, 452, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_37 :
    b5ar_04a_odBoxOk 5
      ⟨452, 453, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_38 :
    b5ar_04a_odBoxOk 5
      ⟨453, 454, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_39 :
    b5ar_04a_odBoxOk 5
      ⟨454, 455, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_40 :
    b5ar_04a_odBoxOk 5
      ⟨455, 456, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_41 :
    b5ar_04a_odBoxOk 5
      ⟨456, 457, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_42 :
    b5ar_04a_odBoxOk 5
      ⟨457, 458, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_43 :
    b5ar_04a_odBoxOk 5
      ⟨458, 459, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_44 :
    b5ar_04a_odBoxOk 5
      ⟨459, 460, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_45 :
    b5ar_04a_odBoxOk 5
      ⟨460, 461, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_46 :
    b5ar_04a_odBoxOk 5
      ⟨461, 462, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_47 :
    b5ar_04a_odBoxOk 5
      ⟨462, 463, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_48 :
    b5ar_04a_odBoxOk 5
      ⟨463, 464, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_49 :
    b5ar_04a_odBoxOk 5
      ⟨464, 465, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_50 :
    b5ar_04a_odBoxOk 5
      ⟨465, 467, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_51 :
    b5ar_04a_odBoxOk 5
      ⟨467, 469, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_52 :
    b5ar_04a_odBoxOk 5
      ⟨469, 471, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od5_g0_53 :
    b5ar_04a_odBoxOk 5
      ⟨471, 473, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private def b5ar_04a_od5_g0_boxes : List OddFastBox :=
  [⟨199, 200, 32, 42, 12, 1, true⟩, ⟨200, 201, 32, 42, 12, 1, true⟩,
   ⟨402, 403, 64, 42, 11, 1, true⟩, ⟨403, 404, 64, 42, 12, 1, true⟩,
   ⟨404, 405, 64, 42, 12, 1, true⟩, ⟨405, 406, 64, 42, 12, 1, true⟩,
   ⟨406, 407, 64, 42, 12, 1, true⟩, ⟨407, 408, 64, 42, 12, 1, true⟩,
   ⟨408, 409, 64, 42, 12, 1, true⟩, ⟨409, 410, 64, 42, 12, 1, true⟩,
   ⟨410, 411, 64, 42, 12, 1, true⟩, ⟨411, 412, 64, 42, 12, 1, true⟩,
   ⟨412, 413, 64, 42, 11, 1, true⟩, ⟨413, 415, 64, 42, 15, 4, true⟩,
   ⟨415, 417, 64, 42, 13, 1, true⟩, ⟨417, 418, 64, 42, 11, 1, false⟩,
   ⟨209, 210, 32, 42, 14, 1, false⟩, ⟨210, 211, 32, 42, 12, 1, false⟩,
   ⟨211, 212, 32, 42, 12, 1, false⟩, ⟨212, 213, 32, 42, 12, 1, false⟩,
   ⟨213, 214, 32, 42, 12, 1, false⟩, ⟨214, 215, 32, 42, 12, 1, false⟩,
   ⟨215, 216, 32, 42, 12, 1, false⟩, ⟨216, 217, 32, 42, 12, 1, false⟩,
   ⟨217, 218, 32, 42, 12, 1, false⟩, ⟨218, 219, 32, 42, 12, 1, false⟩,
   ⟨219, 220, 32, 42, 12, 1, false⟩, ⟨220, 221, 32, 42, 12, 1, false⟩,
   ⟨221, 222, 32, 42, 14, 1, false⟩, ⟨444, 445, 64, 42, 11, 1, false⟩,
   ⟨445, 446, 64, 42, 11, 1, false⟩, ⟨446, 447, 64, 42, 11, 1, false⟩,
   ⟨447, 448, 64, 42, 12, 1, false⟩, ⟨448, 449, 64, 41, 12, 1, false⟩,
   ⟨449, 450, 64, 41, 12, 1, false⟩, ⟨450, 451, 64, 41, 12, 1, false⟩,
   ⟨451, 452, 64, 41, 12, 1, false⟩, ⟨452, 453, 64, 41, 13, 1, false⟩,
   ⟨453, 454, 64, 41, 13, 1, false⟩, ⟨454, 455, 64, 41, 14, 1, false⟩,
   ⟨455, 456, 64, 41, 14, 1, false⟩, ⟨456, 457, 64, 41, 14, 1, false⟩,
   ⟨457, 458, 64, 41, 14, 1, false⟩, ⟨458, 459, 64, 41, 13, 1, false⟩,
   ⟨459, 460, 64, 41, 12, 1, false⟩, ⟨460, 461, 64, 41, 12, 1, false⟩,
   ⟨461, 462, 64, 41, 12, 1, false⟩, ⟨462, 463, 64, 41, 12, 1, false⟩,
   ⟨463, 464, 64, 41, 11, 1, false⟩, ⟨464, 465, 64, 41, 11, 1, false⟩,
   ⟨465, 467, 64, 41, 13, 1, false⟩, ⟨467, 469, 64, 41, 12, 1, false⟩,
   ⟨469, 471, 64, 41, 11, 1, false⟩, ⟨471, 473, 64, 41, 10, 1, false⟩]
private theorem b5ar_04a_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_04a_pPos b5ar_04a_pNeg b5ar_04a_pPosCol b5ar_04a_pNegCol
      62124 62208 165680 165765 120000 5 48 1 473 64 199 32 b5ar_04a_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od5_g0_53 <|
  checkOddSegFast_nil (by decide)

private theorem b5ar_04a_od5_g0 :
    OnRect 62124 62208 165680 165765 120000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5ar_04a_alpha 48 1 5
        199 32 473 64) :=
  b5ar_04a_gOddSeg 5 199 32 (by decide) 473 64 (by decide)
    b5ar_04a_od5_g0_boxes rfl b5ar_04a_od5_g0_ok

private theorem b5ar_04a_od6_g0_0 :
    b5ar_04a_odBoxOk 6
      ⟨7685, 7704, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od6_g0_1 :
    b5ar_04a_odBoxOk 6
      ⟨7704, 7723, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od6_g0_2 :
    b5ar_04a_odBoxOk 6
      ⟨7723, 7742, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od6_g0_3 :
    b5ar_04a_odBoxOk 6
      ⟨7742, 7761, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od6_g0_4 :
    b5ar_04a_odBoxOk 6
      ⟨15522, 15541, 2048, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od6_g0_5 :
    b5ar_04a_odBoxOk 6
      ⟨15541, 15560, 2048, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od6_g0_6 :
    b5ar_04a_odBoxOk 6
      ⟨15560, 15579, 2048, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od6_g0_7 :
    b5ar_04a_odBoxOk 6
      ⟨15579, 15598, 2048, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od6_g0_8 :
    b5ar_04a_odBoxOk 6
      ⟨15598, 15617, 2048, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od6_g0_9 :
    b5ar_04a_odBoxOk 6
      ⟨15617, 15636, 2048, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od6_g0_10 :
    b5ar_04a_odBoxOk 6
      ⟨15636, 15655, 2048, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od6_g0_11 :
    b5ar_04a_odBoxOk 6
      ⟨15655, 15674, 2048, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od6_g0_12 :
    b5ar_04a_odBoxOk 6
      ⟨15674, 15693, 2048, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od6_g0_13 :
    b5ar_04a_odBoxOk 6
      ⟨15693, 15712, 2048, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od6_g0_14 :
    b5ar_04a_odBoxOk 6
      ⟨15712, 15731, 2048, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od6_g0_15 :
    b5ar_04a_odBoxOk 6
      ⟨15731, 15750, 2048, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od6_g0_16 :
    b5ar_04a_odBoxOk 6
      ⟨15750, 15769, 2048, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od6_g0_17 :
    b5ar_04a_odBoxOk 6
      ⟨15769, 15788, 2048, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od6_g0_18 :
    b5ar_04a_odBoxOk 6
      ⟨7894, 7913, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od6_g0_19 :
    b5ar_04a_odBoxOk 6
      ⟨7913, 7932, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od6_g0_20 :
    b5ar_04a_odBoxOk 6
      ⟨7932, 7951, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od6_g0_21 :
    b5ar_04a_odBoxOk 6
      ⟨7951, 7970, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od6_g0_22 :
    b5ar_04a_odBoxOk 6
      ⟨7970, 7989, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private def b5ar_04a_od6_g0_boxes : List OddFastBox :=
  [⟨7685, 7704, 1024, 41, 11, 1, false⟩, ⟨7704, 7723, 1024, 41, 11, 1, false⟩,
   ⟨7723, 7742, 1024, 41, 11, 1, false⟩, ⟨7742, 7761, 1024, 41, 13, 1, false⟩,
   ⟨15522, 15541, 2048, 41, 11, 1, false⟩, ⟨15541, 15560, 2048, 41, 11, 1, false⟩,
   ⟨15560, 15579, 2048, 41, 11, 1, false⟩, ⟨15579, 15598, 2048, 41, 12, 1, false⟩,
   ⟨15598, 15617, 2048, 41, 12, 1, false⟩, ⟨15617, 15636, 2048, 41, 13, 1, false⟩,
   ⟨15636, 15655, 2048, 41, 13, 1, false⟩, ⟨15655, 15674, 2048, 41, 13, 1, false⟩,
   ⟨15674, 15693, 2048, 41, 13, 1, false⟩, ⟨15693, 15712, 2048, 41, 13, 1, false⟩,
   ⟨15712, 15731, 2048, 41, 12, 1, false⟩, ⟨15731, 15750, 2048, 41, 12, 1, false⟩,
   ⟨15750, 15769, 2048, 41, 11, 1, false⟩, ⟨15769, 15788, 2048, 41, 11, 1, false⟩,
   ⟨7894, 7913, 1024, 41, 13, 1, false⟩, ⟨7913, 7932, 1024, 41, 11, 1, false⟩,
   ⟨7932, 7951, 1024, 41, 11, 1, false⟩, ⟨7951, 7970, 1024, 41, 11, 1, false⟩,
   ⟨7970, 7989, 1024, 41, 10, 1, false⟩]
private theorem b5ar_04a_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_04a_pPos b5ar_04a_pNeg b5ar_04a_pPosCol b5ar_04a_pNegCol
      62124 62208 165680 165765 120000 6 48 1 7989 1024 7685 1024 b5ar_04a_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od6_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od6_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od6_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od6_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od6_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od6_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od6_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od6_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od6_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od6_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od6_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od6_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od6_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od6_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od6_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od6_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od6_g0_22 <|
  checkOddSegFast_nil (by decide)

private theorem b5ar_04a_od6_g0 :
    OnRect 62124 62208 165680 165765 120000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5ar_04a_alpha 48 1 6
        7685 1024 7989 1024) :=
  b5ar_04a_gOddSeg 6 7685 1024 (by decide) 7989 1024 (by decide)
    b5ar_04a_od6_g0_boxes rfl b5ar_04a_od6_g0_ok

private theorem b5ar_04a_od7_g0_0 :
    b5ar_04a_odBoxOk 7
      ⟨8856, 8875, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od7_g0_1 :
    b5ar_04a_odBoxOk 7
      ⟨8875, 8894, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od7_g0_2 :
    b5ar_04a_odBoxOk 7
      ⟨8894, 8913, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od7_g0_3 :
    b5ar_04a_odBoxOk 7
      ⟨8913, 8932, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od7_g0_4 :
    b5ar_04a_odBoxOk 7
      ⟨8932, 8951, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od7_g0_5 :
    b5ar_04a_odBoxOk 7
      ⟨8951, 8970, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od7_g0_6 :
    b5ar_04a_odBoxOk 7
      ⟨8970, 8989, 1024, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od7_g0_7 :
    b5ar_04a_odBoxOk 7
      ⟨8989, 9008, 1024, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od7_g0_8 :
    b5ar_04a_odBoxOk 7
      ⟨9008, 9027, 1024, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od7_g0_9 :
    b5ar_04a_odBoxOk 7
      ⟨9027, 9046, 1024, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od7_g0_10 :
    b5ar_04a_odBoxOk 7
      ⟨9046, 9065, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od7_g0_11 :
    b5ar_04a_odBoxOk 7
      ⟨9065, 9084, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od7_g0_12 :
    b5ar_04a_odBoxOk 7
      ⟨9084, 9103, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od7_g0_13 :
    b5ar_04a_odBoxOk 7
      ⟨9103, 9122, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od7_g0_14 :
    b5ar_04a_odBoxOk 7
      ⟨9122, 9141, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od7_g0_15 :
    b5ar_04a_odBoxOk 7
      ⟨9141, 9160, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private def b5ar_04a_od7_g0_boxes : List OddFastBox :=
  [⟨8856, 8875, 1024, 40, 10, 1, false⟩, ⟨8875, 8894, 1024, 40, 10, 1, false⟩,
   ⟨8894, 8913, 1024, 40, 11, 1, false⟩, ⟨8913, 8932, 1024, 40, 11, 1, false⟩,
   ⟨8932, 8951, 1024, 40, 12, 1, false⟩, ⟨8951, 8970, 1024, 40, 12, 1, false⟩,
   ⟨8970, 8989, 1024, 40, 13, 1, false⟩, ⟨8989, 9008, 1024, 40, 14, 1, false⟩,
   ⟨9008, 9027, 1024, 40, 14, 1, false⟩, ⟨9027, 9046, 1024, 40, 13, 1, false⟩,
   ⟨9046, 9065, 1024, 40, 12, 1, false⟩, ⟨9065, 9084, 1024, 40, 12, 1, false⟩,
   ⟨9084, 9103, 1024, 40, 11, 1, false⟩, ⟨9103, 9122, 1024, 40, 11, 1, false⟩,
   ⟨9122, 9141, 1024, 40, 10, 1, false⟩, ⟨9141, 9160, 1024, 40, 10, 1, false⟩]
private theorem b5ar_04a_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_04a_pPos b5ar_04a_pNeg b5ar_04a_pPosCol b5ar_04a_pNegCol
      62124 62208 165680 165765 120000 7 48 1 9160 1024 8856 1024 b5ar_04a_od7_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od7_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od7_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od7_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od7_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od7_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od7_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od7_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od7_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od7_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od7_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od7_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od7_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od7_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od7_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od7_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od7_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem b5ar_04a_od7_g0 :
    OnRect 62124 62208 165680 165765 120000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5ar_04a_alpha 48 1 7
        8856 1024 9160 1024) :=
  b5ar_04a_gOddSeg 7 8856 1024 (by decide) 9160 1024 (by decide)
    b5ar_04a_od7_g0_boxes rfl b5ar_04a_od7_g0_ok

private theorem b5ar_04a_od8_g0_0 :
    b5ar_04a_odBoxOk 8
      ⟨2598, 2603, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od8_g0_1 :
    b5ar_04a_odBoxOk 8
      ⟨5206, 5211, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od8_g0_2 :
    b5ar_04a_odBoxOk 8
      ⟨5211, 5216, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od8_g0_3 :
    b5ar_04a_odBoxOk 8
      ⟨5216, 5221, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od8_g0_4 :
    b5ar_04a_odBoxOk 8
      ⟨5221, 5226, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od8_g0_5 :
    b5ar_04a_odBoxOk 8
      ⟨5226, 5231, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od8_g0_6 :
    b5ar_04a_odBoxOk 8
      ⟨5231, 5236, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od8_g0_7 :
    b5ar_04a_odBoxOk 8
      ⟨5236, 5241, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od8_g0_8 :
    b5ar_04a_odBoxOk 8
      ⟨5241, 5246, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od8_g0_9 :
    b5ar_04a_odBoxOk 8
      ⟨5246, 5251, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od8_g0_10 :
    b5ar_04a_odBoxOk 8
      ⟨5251, 5256, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od8_g0_11 :
    b5ar_04a_odBoxOk 8
      ⟨5256, 5261, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od8_g0_12 :
    b5ar_04a_odBoxOk 8
      ⟨5261, 5271, 512, 38, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od8_g0_13 :
    b5ar_04a_odBoxOk 8
      ⟨5271, 5276, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private def b5ar_04a_od8_g0_boxes : List OddFastBox :=
  [⟨2598, 2603, 256, 38, 11, 1, false⟩, ⟨5206, 5211, 512, 38, 10, 1, false⟩,
   ⟨5211, 5216, 512, 38, 11, 1, false⟩, ⟨5216, 5221, 512, 38, 11, 1, false⟩,
   ⟨5221, 5226, 512, 38, 11, 1, false⟩, ⟨5226, 5231, 512, 38, 11, 1, false⟩,
   ⟨5231, 5236, 512, 38, 11, 1, false⟩, ⟨5236, 5241, 512, 38, 11, 1, false⟩,
   ⟨5241, 5246, 512, 38, 11, 1, false⟩, ⟨5246, 5251, 512, 38, 11, 1, false⟩,
   ⟨5251, 5256, 512, 38, 11, 1, false⟩, ⟨5256, 5261, 512, 38, 11, 1, false⟩,
   ⟨5261, 5271, 512, 38, 15, 1, false⟩, ⟨5271, 5276, 512, 38, 9, 1, false⟩]
private theorem b5ar_04a_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_04a_pPos b5ar_04a_pNeg b5ar_04a_pPosCol b5ar_04a_pNegCol
      62124 62208 165680 165765 120000 8 48 1 5276 512 2598 256 b5ar_04a_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od8_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od8_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od8_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od8_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od8_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od8_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od8_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od8_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od8_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od8_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od8_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od8_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04a_od8_g0_13 <|
  checkOddSegFast_nil (by decide)

private theorem b5ar_04a_od8_g0 :
    OnRect 62124 62208 165680 165765 120000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5ar_04a_alpha 48 1 8
        2598 256 5276 512) :=
  b5ar_04a_gOddSeg 8 2598 256 (by decide) 5276 512 (by decide)
    b5ar_04a_od8_g0_boxes rfl b5ar_04a_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
