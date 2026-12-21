/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR04bCore

/-!
# Tile-level gap boxes for `b5ar_04b` (windows the parent `pcp022` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b5ar_04b_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b5ar_04b_m11 b5ar_04b_m12 b5ar_04b_m22
      b5ar_04b_m11Col b5ar_04b_m12Col b5ar_04b_m22Col
      b5ar_04b_hsI b5ar_04b_hσI b5ar_04b_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 62124 62208 165765 165850 120000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b5ar_04b_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b5ar_04b_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b5ar_04b_m11 b5ar_04b_m12 b5ar_04b_m22
    b5ar_04b_m11Col b5ar_04b_m12Col b5ar_04b_m22Col
    (by decide) (by decide) (by decide) b5ar_04b_mat_ok
    b5ar_04b_m11Col_ok b5ar_04b_m12Col_ok b5ar_04b_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b5ar_04b_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b5ar_04b_pPos b5ar_04b_pNeg
      b5ar_04b_pPosCol b5ar_04b_pNegCol
      62124 62208 165765 165850 120000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 62124 62208 165765 165850 120000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5ar_04b_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b5ar_04b_δ0I.Mem s35_scale
      (((165765 + 165850 - (62124 + 62208) : ℤ) : ℝ) / ((2 * 120000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b5ar_04b_hδI.Mem s35_scale
      (((165850 - 165765 + (62208 - 62124) : ℤ) : ℝ) / ((2 * 120000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b5ar_04b_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b5ar_04b_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b5ar_04b_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b5ar_04b_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b5ar_04b_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b5ar_04b_psi_ok
    b5ar_04b_pPosCol_ok b5ar_04b_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b5ar_04b_ev0_g0_0 :
    b5ar_04b_evBoxOk 0
      ⟨192, 193, 64, 23, 8, 1⟩ = true := by
  decide +kernel
private def b5ar_04b_ev0_g0_boxes : List EvenFastBox :=
  [⟨192, 193, 64, 23, 8, 1⟩]
private theorem b5ar_04b_ev0_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b5ar_04b_m11 b5ar_04b_m12 b5ar_04b_m22
      b5ar_04b_m11Col b5ar_04b_m12Col b5ar_04b_m22Col
      b5ar_04b_hsI b5ar_04b_hσI b5ar_04b_heI
      0 48 1 193 64 192 64 b5ar_04b_ev0_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev0_g0_0 <|
  checkEvenSegFast_nil (by decide)

private theorem b5ar_04b_ev0_g0 :
    OnRect 62124 62208 165765 165850 120000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b5ar_04b_alpha 48 1 0
        192 64 193 64) :=
  b5ar_04b_gEvenSeg 0 192 64 (by decide) 193 64 (by decide)
    b5ar_04b_ev0_g0_boxes rfl b5ar_04b_ev0_g0_ok

private theorem b5ar_04b_ev2_g0_0 :
    b5ar_04b_evBoxOk 2
      ⟨1536, 1537, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev2_g0_1 :
    b5ar_04b_evBoxOk 2
      ⟨1537, 1539, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev2_g0_2 :
    b5ar_04b_evBoxOk 2
      ⟨1539, 1543, 512, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev2_g0_3 :
    b5ar_04b_evBoxOk 2
      ⟨1543, 1544, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private def b5ar_04b_ev2_g0_boxes : List EvenFastBox :=
  [⟨1536, 1537, 512, 27, 8, 1⟩, ⟨1537, 1539, 512, 27, 8, 1⟩, ⟨1539, 1543, 512, 23, 7, 1⟩,
   ⟨1543, 1544, 512, 27, 7, 1⟩]
private theorem b5ar_04b_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b5ar_04b_m11 b5ar_04b_m12 b5ar_04b_m22
      b5ar_04b_m11Col b5ar_04b_m12Col b5ar_04b_m22Col
      b5ar_04b_hsI b5ar_04b_hσI b5ar_04b_heI
      2 48 1 1544 512 1536 512 b5ar_04b_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev2_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev2_g0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev2_g0_3 <|
  checkEvenSegFast_nil (by decide)

private theorem b5ar_04b_ev2_g0 :
    OnRect 62124 62208 165765 165850 120000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b5ar_04b_alpha 48 1 2
        1536 512 1544 512) :=
  b5ar_04b_gEvenSeg 2 1536 512 (by decide) 1544 512 (by decide)
    b5ar_04b_ev2_g0_boxes rfl b5ar_04b_ev2_g0_ok

private theorem b5ar_04b_ev2_g1_0 :
    b5ar_04b_evBoxOk 2
      ⟨11084, 11101, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev2_g1_1 :
    b5ar_04b_evBoxOk 2
      ⟨11101, 11118, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev2_g1_2 :
    b5ar_04b_evBoxOk 2
      ⟨11118, 11135, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev2_g1_3 :
    b5ar_04b_evBoxOk 2
      ⟨11135, 11152, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev2_g1_4 :
    b5ar_04b_evBoxOk 2
      ⟨11152, 11169, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev2_g1_5 :
    b5ar_04b_evBoxOk 2
      ⟨11169, 11186, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev2_g1_6 :
    b5ar_04b_evBoxOk 2
      ⟨11186, 11203, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev2_g1_7 :
    b5ar_04b_evBoxOk 2
      ⟨11203, 11220, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev2_g1_8 :
    b5ar_04b_evBoxOk 2
      ⟨11220, 11237, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev2_g1_9 :
    b5ar_04b_evBoxOk 2
      ⟨11237, 11254, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev2_g1_10 :
    b5ar_04b_evBoxOk 2
      ⟨11254, 11271, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev2_g1_11 :
    b5ar_04b_evBoxOk 2
      ⟨11271, 11288, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev2_g1_12 :
    b5ar_04b_evBoxOk 2
      ⟨11288, 11305, 2048, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev2_g1_13 :
    b5ar_04b_evBoxOk 2
      ⟨11305, 11322, 2048, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev2_g1_14 :
    b5ar_04b_evBoxOk 2
      ⟨11322, 11339, 2048, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev2_g1_15 :
    b5ar_04b_evBoxOk 2
      ⟨11339, 11356, 2048, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev2_g1_16 :
    b5ar_04b_evBoxOk 2
      ⟨11356, 11373, 2048, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev2_g1_17 :
    b5ar_04b_evBoxOk 2
      ⟨11373, 11390, 2048, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev2_g1_18 :
    b5ar_04b_evBoxOk 2
      ⟨11390, 11407, 2048, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev2_g1_19 :
    b5ar_04b_evBoxOk 2
      ⟨11407, 11424, 2048, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev2_g1_20 :
    b5ar_04b_evBoxOk 2
      ⟨11424, 11441, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev2_g1_21 :
    b5ar_04b_evBoxOk 2
      ⟨11441, 11458, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev2_g1_22 :
    b5ar_04b_evBoxOk 2
      ⟨11458, 11475, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev2_g1_23 :
    b5ar_04b_evBoxOk 2
      ⟨11475, 11492, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev2_g1_24 :
    b5ar_04b_evBoxOk 2
      ⟨11492, 11509, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev2_g1_25 :
    b5ar_04b_evBoxOk 2
      ⟨11509, 11526, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev2_g1_26 :
    b5ar_04b_evBoxOk 2
      ⟨11526, 11543, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev2_g1_27 :
    b5ar_04b_evBoxOk 2
      ⟨11543, 11560, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev2_g1_28 :
    b5ar_04b_evBoxOk 2
      ⟨11560, 11577, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev2_g1_29 :
    b5ar_04b_evBoxOk 2
      ⟨11577, 11594, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev2_g1_30 :
    b5ar_04b_evBoxOk 2
      ⟨11594, 11611, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev2_g1_31 :
    b5ar_04b_evBoxOk 2
      ⟨11611, 11628, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private def b5ar_04b_ev2_g1_boxes : List EvenFastBox :=
  [⟨11084, 11101, 2048, 22, 7, 1⟩, ⟨11101, 11118, 2048, 22, 7, 1⟩, ⟨11118, 11135, 2048, 22, 7, 1⟩,
   ⟨11135, 11152, 2048, 22, 7, 1⟩, ⟨11152, 11169, 2048, 22, 7, 1⟩, ⟨11169, 11186, 2048, 22, 7, 1⟩,
   ⟨11186, 11203, 2048, 22, 7, 1⟩, ⟨11203, 11220, 2048, 22, 7, 1⟩, ⟨11220, 11237, 2048, 22, 7, 1⟩,
   ⟨11237, 11254, 2048, 22, 7, 1⟩, ⟨11254, 11271, 2048, 22, 7, 1⟩, ⟨11271, 11288, 2048, 22, 7, 1⟩,
   ⟨11288, 11305, 2048, 22, 8, 1⟩, ⟨11305, 11322, 2048, 22, 8, 1⟩, ⟨11322, 11339, 2048, 22, 8, 1⟩,
   ⟨11339, 11356, 2048, 22, 8, 1⟩, ⟨11356, 11373, 2048, 22, 8, 1⟩, ⟨11373, 11390, 2048, 22, 8, 1⟩,
   ⟨11390, 11407, 2048, 22, 8, 1⟩, ⟨11407, 11424, 2048, 22, 8, 1⟩, ⟨11424, 11441, 2048, 22, 7, 1⟩,
   ⟨11441, 11458, 2048, 22, 7, 1⟩, ⟨11458, 11475, 2048, 22, 7, 1⟩, ⟨11475, 11492, 2048, 22, 7, 1⟩,
   ⟨11492, 11509, 2048, 22, 7, 1⟩, ⟨11509, 11526, 2048, 22, 7, 1⟩, ⟨11526, 11543, 2048, 22, 7, 1⟩,
   ⟨11543, 11560, 2048, 22, 7, 1⟩, ⟨11560, 11577, 2048, 22, 7, 1⟩, ⟨11577, 11594, 2048, 22, 7, 1⟩,
   ⟨11594, 11611, 2048, 22, 7, 1⟩, ⟨11611, 11628, 2048, 22, 7, 1⟩]
private theorem b5ar_04b_ev2_g1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b5ar_04b_m11 b5ar_04b_m12 b5ar_04b_m22
      b5ar_04b_m11Col b5ar_04b_m12Col b5ar_04b_m22Col
      b5ar_04b_hsI b5ar_04b_hσI b5ar_04b_heI
      2 48 1 11628 2048 11084 2048 b5ar_04b_ev2_g1_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev2_g1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev2_g1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev2_g1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev2_g1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev2_g1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev2_g1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev2_g1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev2_g1_7 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev2_g1_8 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev2_g1_9 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev2_g1_10 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev2_g1_11 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev2_g1_12 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev2_g1_13 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev2_g1_14 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev2_g1_15 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev2_g1_16 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev2_g1_17 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev2_g1_18 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev2_g1_19 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev2_g1_20 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev2_g1_21 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev2_g1_22 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev2_g1_23 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev2_g1_24 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev2_g1_25 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev2_g1_26 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev2_g1_27 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev2_g1_28 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev2_g1_29 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev2_g1_30 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev2_g1_31 <|
  checkEvenSegFast_nil (by decide)

private theorem b5ar_04b_ev2_g1 :
    OnRect 62124 62208 165765 165850 120000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b5ar_04b_alpha 48 1 2
        11084 2048 11628 2048) :=
  b5ar_04b_gEvenSeg 2 11084 2048 (by decide) 11628 2048 (by decide)
    b5ar_04b_ev2_g1_boxes rfl b5ar_04b_ev2_g1_ok

private theorem b5ar_04b_ev4_g0_0 :
    b5ar_04b_evBoxOk 4
      ⟨640, 641, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev4_g0_1 :
    b5ar_04b_evBoxOk 4
      ⟨641, 642, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private def b5ar_04b_ev4_g0_boxes : List EvenFastBox :=
  [⟨640, 641, 128, 22, 7, 1⟩, ⟨641, 642, 128, 22, 5, 1⟩]
private theorem b5ar_04b_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b5ar_04b_m11 b5ar_04b_m12 b5ar_04b_m22
      b5ar_04b_m11Col b5ar_04b_m12Col b5ar_04b_m22Col
      b5ar_04b_hsI b5ar_04b_hσI b5ar_04b_heI
      4 48 1 642 128 640 128 b5ar_04b_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev4_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem b5ar_04b_ev4_g0 :
    OnRect 62124 62208 165765 165850 120000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b5ar_04b_alpha 48 1 4
        640 128 642 128) :=
  b5ar_04b_gEvenSeg 4 640 128 (by decide) 642 128 (by decide)
    b5ar_04b_ev4_g0_boxes rfl b5ar_04b_ev4_g0_ok

private theorem b5ar_04b_ev4_g1_0 :
    b5ar_04b_evBoxOk 4
      ⟨2717, 2721, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev4_g1_1 :
    b5ar_04b_evBoxOk 4
      ⟨2721, 2725, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev4_g1_2 :
    b5ar_04b_evBoxOk 4
      ⟨2725, 2729, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev4_g1_3 :
    b5ar_04b_evBoxOk 4
      ⟨2729, 2733, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev4_g1_4 :
    b5ar_04b_evBoxOk 4
      ⟨2733, 2737, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev4_g1_5 :
    b5ar_04b_evBoxOk 4
      ⟨2737, 2741, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev4_g1_6 :
    b5ar_04b_evBoxOk 4
      ⟨2741, 2745, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev4_g1_7 :
    b5ar_04b_evBoxOk 4
      ⟨2745, 2749, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private def b5ar_04b_ev4_g1_boxes : List EvenFastBox :=
  [⟨2717, 2721, 512, 22, 7, 1⟩, ⟨2721, 2725, 512, 22, 7, 1⟩, ⟨2725, 2729, 512, 22, 7, 1⟩,
   ⟨2729, 2733, 512, 22, 7, 1⟩, ⟨2733, 2737, 512, 22, 7, 1⟩, ⟨2737, 2741, 512, 22, 7, 1⟩,
   ⟨2741, 2745, 512, 22, 6, 1⟩, ⟨2745, 2749, 512, 22, 6, 1⟩]
private theorem b5ar_04b_ev4_g1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b5ar_04b_m11 b5ar_04b_m12 b5ar_04b_m22
      b5ar_04b_m11Col b5ar_04b_m12Col b5ar_04b_m22Col
      b5ar_04b_hsI b5ar_04b_hσI b5ar_04b_heI
      4 48 1 2749 512 2717 512 b5ar_04b_ev4_g1_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev4_g1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev4_g1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev4_g1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev4_g1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev4_g1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev4_g1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev4_g1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev4_g1_7 <|
  checkEvenSegFast_nil (by decide)

private theorem b5ar_04b_ev4_g1 :
    OnRect 62124 62208 165765 165850 120000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b5ar_04b_alpha 48 1 4
        2717 512 2749 512) :=
  b5ar_04b_gEvenSeg 4 2717 512 (by decide) 2749 512 (by decide)
    b5ar_04b_ev4_g1_boxes rfl b5ar_04b_ev4_g1_ok

private theorem b5ar_04b_ev6_g0_0 :
    b5ar_04b_evBoxOk 6
      ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev6_g0_1 :
    b5ar_04b_evBoxOk 6
      ⟨1793, 1795, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev6_g0_2 :
    b5ar_04b_evBoxOk 6
      ⟨1795, 1796, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private def b5ar_04b_ev6_g0_boxes : List EvenFastBox :=
  [⟨1792, 1793, 256, 25, 7, 1⟩, ⟨1793, 1795, 256, 21, 7, 1⟩, ⟨1795, 1796, 256, 25, 6, 1⟩]
private theorem b5ar_04b_ev6_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b5ar_04b_m11 b5ar_04b_m12 b5ar_04b_m22
      b5ar_04b_m11Col b5ar_04b_m12Col b5ar_04b_m22Col
      b5ar_04b_hsI b5ar_04b_hσI b5ar_04b_heI
      6 48 1 1796 256 1792 256 b5ar_04b_ev6_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev6_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev6_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev6_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem b5ar_04b_ev6_g0 :
    OnRect 62124 62208 165765 165850 120000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b5ar_04b_alpha 48 1 6
        1792 256 1796 256) :=
  b5ar_04b_gEvenSeg 6 1792 256 (by decide) 1796 256 (by decide)
    b5ar_04b_ev6_g0_boxes rfl b5ar_04b_ev6_g0_ok

private theorem b5ar_04b_ev6_g1_0 :
    b5ar_04b_evBoxOk 6
      ⟨2492, 2495, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev6_g1_1 :
    b5ar_04b_evBoxOk 6
      ⟨2495, 2498, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev6_g1_2 :
    b5ar_04b_evBoxOk 6
      ⟨2498, 2501, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev6_g1_3 :
    b5ar_04b_evBoxOk 6
      ⟨2501, 2504, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev6_g1_4 :
    b5ar_04b_evBoxOk 6
      ⟨2504, 2507, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev6_g1_5 :
    b5ar_04b_evBoxOk 6
      ⟨2507, 2510, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev6_g1_6 :
    b5ar_04b_evBoxOk 6
      ⟨2510, 2513, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_04b_ev6_g1_7 :
    b5ar_04b_evBoxOk 6
      ⟨2513, 2516, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private def b5ar_04b_ev6_g1_boxes : List EvenFastBox :=
  [⟨2492, 2495, 256, 20, 6, 1⟩, ⟨2495, 2498, 256, 20, 6, 1⟩, ⟨2498, 2501, 256, 20, 6, 1⟩,
   ⟨2501, 2504, 256, 20, 6, 1⟩, ⟨2504, 2507, 256, 20, 6, 1⟩, ⟨2507, 2510, 256, 20, 6, 1⟩,
   ⟨2510, 2513, 256, 20, 6, 1⟩, ⟨2513, 2516, 256, 20, 6, 1⟩]
private theorem b5ar_04b_ev6_g1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b5ar_04b_m11 b5ar_04b_m12 b5ar_04b_m22
      b5ar_04b_m11Col b5ar_04b_m12Col b5ar_04b_m22Col
      b5ar_04b_hsI b5ar_04b_hσI b5ar_04b_heI
      6 48 1 2516 256 2492 256 b5ar_04b_ev6_g1_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev6_g1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev6_g1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev6_g1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev6_g1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev6_g1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev6_g1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev6_g1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_04b_ev6_g1_7 <|
  checkEvenSegFast_nil (by decide)

private theorem b5ar_04b_ev6_g1 :
    OnRect 62124 62208 165765 165850 120000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b5ar_04b_alpha 48 1 6
        2492 256 2516 256) :=
  b5ar_04b_gEvenSeg 6 2492 256 (by decide) 2516 256 (by decide)
    b5ar_04b_ev6_g1_boxes rfl b5ar_04b_ev6_g1_ok

private theorem b5ar_04b_od0_g0_0 :
    b5ar_04b_odBoxOk 0
      ⟨768, 771, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od0_g0_1 :
    b5ar_04b_odBoxOk 0
      ⟨771, 777, 256, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od0_g0_2 :
    b5ar_04b_odBoxOk 0
      ⟨777, 780, 256, 45, 9, 1, false⟩ = true := by
  decide +kernel
private def b5ar_04b_od0_g0_boxes : List OddFastBox :=
  [⟨768, 771, 256, 45, 13, 1, false⟩, ⟨771, 777, 256, 45, 10, 1, false⟩,
   ⟨777, 780, 256, 45, 9, 1, false⟩]
private theorem b5ar_04b_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_04b_pPos b5ar_04b_pNeg b5ar_04b_pPosCol b5ar_04b_pNegCol
      62124 62208 165765 165850 120000 0 48 1 780 256 768 256 b5ar_04b_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od0_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od0_g0_2 <|
  checkOddSegFast_nil (by decide)

private theorem b5ar_04b_od0_g0 :
    OnRect 62124 62208 165765 165850 120000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5ar_04b_alpha 48 1 0
        768 256 780 256) :=
  b5ar_04b_gOddSeg 0 768 256 (by decide) 780 256 (by decide)
    b5ar_04b_od0_g0_boxes rfl b5ar_04b_od0_g0_ok

private theorem b5ar_04b_od0_g1_0 :
    b5ar_04b_odBoxOk 0
      ⟨7567, 7599, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od0_g1_1 :
    b5ar_04b_odBoxOk 0
      ⟨7599, 7631, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od0_g1_2 :
    b5ar_04b_odBoxOk 0
      ⟨7631, 7647, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od0_g1_3 :
    b5ar_04b_odBoxOk 0
      ⟨7647, 7663, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od0_g1_4 :
    b5ar_04b_odBoxOk 0
      ⟨7663, 7679, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od0_g1_5 :
    b5ar_04b_odBoxOk 0
      ⟨7679, 7695, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od0_g1_6 :
    b5ar_04b_odBoxOk 0
      ⟨7695, 7711, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od0_g1_7 :
    b5ar_04b_odBoxOk 0
      ⟨7711, 7727, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od0_g1_8 :
    b5ar_04b_odBoxOk 0
      ⟨7727, 7743, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od0_g1_9 :
    b5ar_04b_odBoxOk 0
      ⟨7743, 7759, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od0_g1_10 :
    b5ar_04b_odBoxOk 0
      ⟨7759, 7775, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od0_g1_11 :
    b5ar_04b_odBoxOk 0
      ⟨7775, 7807, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od0_g1_12 :
    b5ar_04b_odBoxOk 0
      ⟨7807, 7823, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private def b5ar_04b_od0_g1_boxes : List OddFastBox :=
  [⟨7567, 7599, 1024, 41, 11, 1, false⟩, ⟨7599, 7631, 1024, 41, 11, 1, false⟩,
   ⟨7631, 7647, 1024, 41, 9, 1, false⟩, ⟨7647, 7663, 1024, 41, 10, 1, false⟩,
   ⟨7663, 7679, 1024, 41, 10, 1, false⟩, ⟨7679, 7695, 1024, 41, 10, 1, false⟩,
   ⟨7695, 7711, 1024, 41, 10, 1, false⟩, ⟨7711, 7727, 1024, 41, 10, 1, false⟩,
   ⟨7727, 7743, 1024, 41, 10, 1, false⟩, ⟨7743, 7759, 1024, 41, 10, 1, false⟩,
   ⟨7759, 7775, 1024, 41, 9, 1, false⟩, ⟨7775, 7807, 1024, 41, 13, 1, false⟩,
   ⟨7807, 7823, 1024, 41, 9, 1, false⟩]
private theorem b5ar_04b_od0_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_04b_pPos b5ar_04b_pNeg b5ar_04b_pPosCol b5ar_04b_pNegCol
      62124 62208 165765 165850 120000 0 48 1 7823 1024 7567 1024 b5ar_04b_od0_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od0_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od0_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od0_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od0_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od0_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od0_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od0_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od0_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od0_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od0_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od0_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od0_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od0_g1_12 <|
  checkOddSegFast_nil (by decide)

private theorem b5ar_04b_od0_g1 :
    OnRect 62124 62208 165765 165850 120000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5ar_04b_alpha 48 1 0
        7567 1024 7823 1024) :=
  b5ar_04b_gOddSeg 0 7567 1024 (by decide) 7823 1024 (by decide)
    b5ar_04b_od0_g1_boxes rfl b5ar_04b_od0_g1_ok

private theorem b5ar_04b_od1_g0_0 :
    b5ar_04b_odBoxOk 1
      ⟨128, 129, 64, 46, 15, 4, true⟩ = true := by
  decide +kernel
private def b5ar_04b_od1_g0_boxes : List OddFastBox :=
  [⟨128, 129, 64, 46, 15, 4, true⟩]
private theorem b5ar_04b_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_04b_pPos b5ar_04b_pNeg b5ar_04b_pPosCol b5ar_04b_pNegCol
      62124 62208 165765 165850 120000 1 48 1 129 64 128 64 b5ar_04b_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od1_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b5ar_04b_od1_g0 :
    OnRect 62124 62208 165765 165850 120000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5ar_04b_alpha 48 1 1
        128 64 129 64) :=
  b5ar_04b_gOddSeg 1 128 64 (by decide) 129 64 (by decide)
    b5ar_04b_od1_g0_boxes rfl b5ar_04b_od1_g0_ok

private theorem b5ar_04b_od2_g0_0 :
    b5ar_04b_odBoxOk 2
      ⟨3449, 3513, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_1 :
    b5ar_04b_odBoxOk 2
      ⟨3513, 3545, 1024, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_2 :
    b5ar_04b_odBoxOk 2
      ⟨3545, 3577, 1024, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_3 :
    b5ar_04b_odBoxOk 2
      ⟨3577, 3609, 1024, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_4 :
    b5ar_04b_odBoxOk 2
      ⟨3609, 3641, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_5 :
    b5ar_04b_odBoxOk 2
      ⟨3641, 3657, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_6 :
    b5ar_04b_odBoxOk 2
      ⟨3657, 3673, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_7 :
    b5ar_04b_odBoxOk 2
      ⟨3673, 3689, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_8 :
    b5ar_04b_odBoxOk 2
      ⟨3689, 3705, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_9 :
    b5ar_04b_odBoxOk 2
      ⟨3705, 3721, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_10 :
    b5ar_04b_odBoxOk 2
      ⟨3721, 3737, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_11 :
    b5ar_04b_odBoxOk 2
      ⟨3737, 3753, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_12 :
    b5ar_04b_odBoxOk 2
      ⟨3753, 3769, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_13 :
    b5ar_04b_odBoxOk 2
      ⟨3769, 3785, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_14 :
    b5ar_04b_odBoxOk 2
      ⟨3785, 3801, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_15 :
    b5ar_04b_odBoxOk 2
      ⟨3801, 3817, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_16 :
    b5ar_04b_odBoxOk 2
      ⟨3817, 3833, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_17 :
    b5ar_04b_odBoxOk 2
      ⟨3833, 3849, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_18 :
    b5ar_04b_odBoxOk 2
      ⟨3849, 3865, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_19 :
    b5ar_04b_odBoxOk 2
      ⟨3865, 3881, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_20 :
    b5ar_04b_odBoxOk 2
      ⟨3881, 3897, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_21 :
    b5ar_04b_odBoxOk 2
      ⟨3897, 3913, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_22 :
    b5ar_04b_odBoxOk 2
      ⟨3913, 3929, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_23 :
    b5ar_04b_odBoxOk 2
      ⟨3929, 3945, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_24 :
    b5ar_04b_odBoxOk 2
      ⟨3945, 3961, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_25 :
    b5ar_04b_odBoxOk 2
      ⟨3961, 3977, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_26 :
    b5ar_04b_odBoxOk 2
      ⟨3977, 3993, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_27 :
    b5ar_04b_odBoxOk 2
      ⟨3993, 4009, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_28 :
    b5ar_04b_odBoxOk 2
      ⟨4009, 4025, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_29 :
    b5ar_04b_odBoxOk 2
      ⟨4025, 4041, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_30 :
    b5ar_04b_odBoxOk 2
      ⟨4041, 4057, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_31 :
    b5ar_04b_odBoxOk 2
      ⟨4057, 4073, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_32 :
    b5ar_04b_odBoxOk 2
      ⟨4073, 4089, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_33 :
    b5ar_04b_odBoxOk 2
      ⟨4089, 4105, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_34 :
    b5ar_04b_odBoxOk 2
      ⟨4105, 4121, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_35 :
    b5ar_04b_odBoxOk 2
      ⟨4121, 4137, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_36 :
    b5ar_04b_odBoxOk 2
      ⟨4137, 4153, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_37 :
    b5ar_04b_odBoxOk 2
      ⟨4153, 4169, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_38 :
    b5ar_04b_odBoxOk 2
      ⟨4169, 4185, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_39 :
    b5ar_04b_odBoxOk 2
      ⟨4185, 4201, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_40 :
    b5ar_04b_odBoxOk 2
      ⟨4201, 4217, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_41 :
    b5ar_04b_odBoxOk 2
      ⟨4217, 4233, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_42 :
    b5ar_04b_odBoxOk 2
      ⟨4233, 4249, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_43 :
    b5ar_04b_odBoxOk 2
      ⟨4249, 4265, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_44 :
    b5ar_04b_odBoxOk 2
      ⟨4265, 4281, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_45 :
    b5ar_04b_odBoxOk 2
      ⟨4281, 4297, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_46 :
    b5ar_04b_odBoxOk 2
      ⟨4297, 4313, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_47 :
    b5ar_04b_odBoxOk 2
      ⟨4313, 4329, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_48 :
    b5ar_04b_odBoxOk 2
      ⟨4329, 4345, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_49 :
    b5ar_04b_odBoxOk 2
      ⟨4345, 4353, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_50 :
    b5ar_04b_odBoxOk 2
      ⟨4353, 4361, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_51 :
    b5ar_04b_odBoxOk 2
      ⟨4361, 4369, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_52 :
    b5ar_04b_odBoxOk 2
      ⟨4369, 4377, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_53 :
    b5ar_04b_odBoxOk 2
      ⟨4377, 4385, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_54 :
    b5ar_04b_odBoxOk 2
      ⟨4385, 4393, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_55 :
    b5ar_04b_odBoxOk 2
      ⟨4393, 4401, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_56 :
    b5ar_04b_odBoxOk 2
      ⟨4401, 4409, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_57 :
    b5ar_04b_odBoxOk 2
      ⟨4409, 4417, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_58 :
    b5ar_04b_odBoxOk 2
      ⟨4417, 4425, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_59 :
    b5ar_04b_odBoxOk 2
      ⟨4425, 4433, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_60 :
    b5ar_04b_odBoxOk 2
      ⟨4433, 4441, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_61 :
    b5ar_04b_odBoxOk 2
      ⟨4441, 4449, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_62 :
    b5ar_04b_odBoxOk 2
      ⟨4449, 4457, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_63 :
    b5ar_04b_odBoxOk 2
      ⟨4457, 4465, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_64 :
    b5ar_04b_odBoxOk 2
      ⟨4465, 4473, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_65 :
    b5ar_04b_odBoxOk 2
      ⟨4473, 4481, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_66 :
    b5ar_04b_odBoxOk 2
      ⟨4481, 4489, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_67 :
    b5ar_04b_odBoxOk 2
      ⟨4489, 4497, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_68 :
    b5ar_04b_odBoxOk 2
      ⟨4497, 4505, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_69 :
    b5ar_04b_odBoxOk 2
      ⟨4505, 4513, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_70 :
    b5ar_04b_odBoxOk 2
      ⟨4513, 4521, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_71 :
    b5ar_04b_odBoxOk 2
      ⟨4521, 4529, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_72 :
    b5ar_04b_odBoxOk 2
      ⟨4529, 4537, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_73 :
    b5ar_04b_odBoxOk 2
      ⟨4537, 4545, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_74 :
    b5ar_04b_odBoxOk 2
      ⟨4545, 4553, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_75 :
    b5ar_04b_odBoxOk 2
      ⟨4553, 4561, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_76 :
    b5ar_04b_odBoxOk 2
      ⟨4561, 4569, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_77 :
    b5ar_04b_odBoxOk 2
      ⟨4569, 4577, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_78 :
    b5ar_04b_odBoxOk 2
      ⟨4577, 4585, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_79 :
    b5ar_04b_odBoxOk 2
      ⟨4585, 4593, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_80 :
    b5ar_04b_odBoxOk 2
      ⟨4593, 4601, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_81 :
    b5ar_04b_odBoxOk 2
      ⟨4601, 4609, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_82 :
    b5ar_04b_odBoxOk 2
      ⟨4609, 4617, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_83 :
    b5ar_04b_odBoxOk 2
      ⟨4617, 4625, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_84 :
    b5ar_04b_odBoxOk 2
      ⟨4625, 4633, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_85 :
    b5ar_04b_odBoxOk 2
      ⟨4633, 4641, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_86 :
    b5ar_04b_odBoxOk 2
      ⟨4641, 4649, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_87 :
    b5ar_04b_odBoxOk 2
      ⟨4649, 4657, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_88 :
    b5ar_04b_odBoxOk 2
      ⟨4657, 4665, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_89 :
    b5ar_04b_odBoxOk 2
      ⟨4665, 4673, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_90 :
    b5ar_04b_odBoxOk 2
      ⟨4673, 4689, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_91 :
    b5ar_04b_odBoxOk 2
      ⟨4689, 4705, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_92 :
    b5ar_04b_odBoxOk 2
      ⟨4705, 4721, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_93 :
    b5ar_04b_odBoxOk 2
      ⟨4721, 4737, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_94 :
    b5ar_04b_odBoxOk 2
      ⟨4737, 4753, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_95 :
    b5ar_04b_odBoxOk 2
      ⟨4753, 4769, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_96 :
    b5ar_04b_odBoxOk 2
      ⟨4769, 4785, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_97 :
    b5ar_04b_odBoxOk 2
      ⟨4785, 4801, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_98 :
    b5ar_04b_odBoxOk 2
      ⟨4801, 4817, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_99 :
    b5ar_04b_odBoxOk 2
      ⟨4817, 4833, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_100 :
    b5ar_04b_odBoxOk 2
      ⟨4833, 4849, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_101 :
    b5ar_04b_odBoxOk 2
      ⟨4849, 4865, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_102 :
    b5ar_04b_odBoxOk 2
      ⟨4865, 4881, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_103 :
    b5ar_04b_odBoxOk 2
      ⟨4881, 4897, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_104 :
    b5ar_04b_odBoxOk 2
      ⟨4897, 4913, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_105 :
    b5ar_04b_odBoxOk 2
      ⟨4913, 4929, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_106 :
    b5ar_04b_odBoxOk 2
      ⟨4929, 4945, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_107 :
    b5ar_04b_odBoxOk 2
      ⟨4945, 4961, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_108 :
    b5ar_04b_odBoxOk 2
      ⟨4961, 4977, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_109 :
    b5ar_04b_odBoxOk 2
      ⟨4977, 4993, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_110 :
    b5ar_04b_odBoxOk 2
      ⟨4993, 5025, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_111 :
    b5ar_04b_odBoxOk 2
      ⟨5025, 5057, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_112 :
    b5ar_04b_odBoxOk 2
      ⟨5057, 5089, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_113 :
    b5ar_04b_odBoxOk 2
      ⟨5089, 5121, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_114 :
    b5ar_04b_odBoxOk 2
      ⟨5121, 5153, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_115 :
    b5ar_04b_odBoxOk 2
      ⟨5153, 5185, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_116 :
    b5ar_04b_odBoxOk 2
      ⟨5185, 5217, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_117 :
    b5ar_04b_odBoxOk 2
      ⟨5217, 5249, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_118 :
    b5ar_04b_odBoxOk 2
      ⟨5249, 5281, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_119 :
    b5ar_04b_odBoxOk 2
      ⟨5281, 5313, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_120 :
    b5ar_04b_odBoxOk 2
      ⟨5313, 5345, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_121 :
    b5ar_04b_odBoxOk 2
      ⟨5345, 5377, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_122 :
    b5ar_04b_odBoxOk 2
      ⟨5377, 5409, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_123 :
    b5ar_04b_odBoxOk 2
      ⟨5409, 5441, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_124 :
    b5ar_04b_odBoxOk 2
      ⟨5441, 5473, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_125 :
    b5ar_04b_odBoxOk 2
      ⟨5473, 5505, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_126 :
    b5ar_04b_odBoxOk 2
      ⟨5505, 5537, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_127 :
    b5ar_04b_odBoxOk 2
      ⟨5537, 5569, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_128 :
    b5ar_04b_odBoxOk 2
      ⟨5569, 5601, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_129 :
    b5ar_04b_odBoxOk 2
      ⟨5601, 5633, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_130 :
    b5ar_04b_odBoxOk 2
      ⟨5633, 5665, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_131 :
    b5ar_04b_odBoxOk 2
      ⟨5665, 5697, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_132 :
    b5ar_04b_odBoxOk 2
      ⟨5697, 5729, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_133 :
    b5ar_04b_odBoxOk 2
      ⟨5729, 5761, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_134 :
    b5ar_04b_odBoxOk 2
      ⟨5761, 5793, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_135 :
    b5ar_04b_odBoxOk 2
      ⟨5793, 5825, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_136 :
    b5ar_04b_odBoxOk 2
      ⟨5825, 5857, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_137 :
    b5ar_04b_odBoxOk 2
      ⟨5857, 5889, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_138 :
    b5ar_04b_odBoxOk 2
      ⟨5889, 5921, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_139 :
    b5ar_04b_odBoxOk 2
      ⟨5921, 5953, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_140 :
    b5ar_04b_odBoxOk 2
      ⟨5953, 5985, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_141 :
    b5ar_04b_odBoxOk 2
      ⟨5985, 6017, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_142 :
    b5ar_04b_odBoxOk 2
      ⟨6017, 6049, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_143 :
    b5ar_04b_odBoxOk 2
      ⟨6049, 6081, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_144 :
    b5ar_04b_odBoxOk 2
      ⟨6081, 6109, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od2_g0_145 :
    b5ar_04b_odBoxOk 2
      ⟨6109, 6137, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private def b5ar_04b_od2_g0_boxes_c0 : List OddFastBox :=
  [⟨3449, 3513, 1024, 45, 12, 1, true⟩, ⟨3513, 3545, 1024, 45, 11, 1, true⟩,
   ⟨3545, 3577, 1024, 45, 11, 1, true⟩, ⟨3577, 3609, 1024, 45, 11, 1, true⟩,
   ⟨3609, 3641, 1024, 45, 14, 1, false⟩, ⟨3641, 3657, 1024, 45, 11, 1, false⟩,
   ⟨3657, 3673, 1024, 45, 11, 1, false⟩, ⟨3673, 3689, 1024, 45, 12, 1, false⟩,
   ⟨3689, 3705, 1024, 45, 12, 1, false⟩, ⟨3705, 3721, 1024, 45, 12, 1, false⟩,
   ⟨3721, 3737, 1024, 45, 12, 1, false⟩, ⟨3737, 3753, 1024, 45, 13, 1, false⟩,
   ⟨3753, 3769, 1024, 45, 13, 1, false⟩, ⟨3769, 3785, 1024, 45, 13, 1, false⟩,
   ⟨3785, 3801, 1024, 45, 13, 1, false⟩, ⟨3801, 3817, 1024, 45, 14, 1, false⟩,
   ⟨3817, 3833, 1024, 45, 14, 1, false⟩, ⟨3833, 3849, 1024, 45, 14, 1, false⟩,
   ⟨3849, 3865, 1024, 45, 15, 1, false⟩, ⟨3865, 3881, 1024, 45, 15, 1, false⟩,
   ⟨3881, 3897, 1024, 45, 15, 1, false⟩, ⟨3897, 3913, 1024, 45, 15, 1, false⟩,
   ⟨3913, 3929, 1024, 45, 15, 1, false⟩, ⟨3929, 3945, 1024, 45, 15, 1, false⟩,
   ⟨3945, 3961, 1024, 45, 15, 1, false⟩, ⟨3961, 3977, 1024, 45, 15, 1, false⟩,
   ⟨3977, 3993, 1024, 45, 14, 1, false⟩, ⟨3993, 4009, 1024, 45, 14, 1, false⟩,
   ⟨4009, 4025, 1024, 45, 14, 1, false⟩, ⟨4025, 4041, 1024, 45, 14, 1, false⟩,
   ⟨4041, 4057, 1024, 45, 14, 1, false⟩, ⟨4057, 4073, 1024, 45, 14, 1, false⟩,
   ⟨4073, 4089, 1024, 45, 14, 1, false⟩, ⟨4089, 4105, 1024, 45, 13, 1, false⟩,
   ⟨4105, 4121, 1024, 44, 13, 1, false⟩, ⟨4121, 4137, 1024, 44, 13, 1, false⟩,
   ⟨4137, 4153, 1024, 44, 13, 1, false⟩, ⟨4153, 4169, 1024, 44, 13, 1, false⟩,
   ⟨4169, 4185, 1024, 44, 13, 1, false⟩, ⟨4185, 4201, 1024, 44, 13, 1, false⟩,
   ⟨4201, 4217, 1024, 44, 14, 1, false⟩, ⟨4217, 4233, 1024, 44, 14, 1, false⟩,
   ⟨4233, 4249, 1024, 44, 14, 1, false⟩, ⟨4249, 4265, 1024, 44, 14, 1, false⟩,
   ⟨4265, 4281, 1024, 44, 14, 1, false⟩, ⟨4281, 4297, 1024, 44, 14, 1, false⟩,
   ⟨4297, 4313, 1024, 44, 15, 1, false⟩, ⟨4313, 4329, 1024, 44, 15, 1, false⟩,
   ⟨4329, 4345, 1024, 44, 16, 1, false⟩, ⟨4345, 4353, 1024, 44, 13, 1, false⟩,
   ⟨4353, 4361, 1024, 44, 13, 1, false⟩, ⟨4361, 4369, 1024, 44, 13, 1, false⟩,
   ⟨4369, 4377, 1024, 44, 13, 1, false⟩, ⟨4377, 4385, 1024, 44, 13, 1, false⟩,
   ⟨4385, 4393, 1024, 44, 13, 1, false⟩, ⟨4393, 4401, 1024, 44, 13, 1, false⟩,
   ⟨4401, 4409, 1024, 44, 13, 1, false⟩, ⟨4409, 4417, 1024, 44, 13, 1, false⟩,
   ⟨4417, 4425, 1024, 44, 13, 1, false⟩, ⟨4425, 4433, 1024, 44, 14, 1, false⟩]
private def b5ar_04b_od2_g0_boxes_c1 : List OddFastBox :=
  [⟨4433, 4441, 1024, 44, 14, 1, false⟩, ⟨4441, 4449, 1024, 44, 14, 1, false⟩,
   ⟨4449, 4457, 1024, 44, 14, 1, false⟩, ⟨4457, 4465, 1024, 44, 14, 1, false⟩,
   ⟨4465, 4473, 1024, 44, 14, 1, false⟩, ⟨4473, 4481, 1024, 44, 14, 1, false⟩,
   ⟨4481, 4489, 1024, 44, 14, 1, false⟩, ⟨4489, 4497, 1024, 44, 14, 1, false⟩,
   ⟨4497, 4505, 1024, 44, 14, 1, false⟩, ⟨4505, 4513, 1024, 44, 14, 1, false⟩,
   ⟨4513, 4521, 1024, 44, 14, 1, false⟩, ⟨4521, 4529, 1024, 44, 14, 1, false⟩,
   ⟨4529, 4537, 1024, 44, 14, 1, false⟩, ⟨4537, 4545, 1024, 44, 14, 1, false⟩,
   ⟨4545, 4553, 1024, 44, 14, 1, false⟩, ⟨4553, 4561, 1024, 44, 14, 1, false⟩,
   ⟨4561, 4569, 1024, 44, 14, 1, false⟩, ⟨4569, 4577, 1024, 44, 14, 1, false⟩,
   ⟨4577, 4585, 1024, 44, 14, 1, false⟩, ⟨4585, 4593, 1024, 44, 14, 1, false⟩,
   ⟨4593, 4601, 1024, 44, 14, 1, false⟩, ⟨4601, 4609, 1024, 44, 13, 1, false⟩,
   ⟨4609, 4617, 1024, 44, 13, 1, false⟩, ⟨4617, 4625, 1024, 44, 13, 1, false⟩,
   ⟨4625, 4633, 1024, 44, 13, 1, false⟩, ⟨4633, 4641, 1024, 44, 13, 1, false⟩,
   ⟨4641, 4649, 1024, 44, 13, 1, false⟩, ⟨4649, 4657, 1024, 44, 13, 1, false⟩,
   ⟨4657, 4665, 1024, 44, 13, 1, false⟩, ⟨4665, 4673, 1024, 44, 13, 1, false⟩,
   ⟨4673, 4689, 1024, 44, 15, 1, false⟩, ⟨4689, 4705, 1024, 44, 14, 1, false⟩,
   ⟨4705, 4721, 1024, 44, 14, 1, false⟩, ⟨4721, 4737, 1024, 44, 13, 1, false⟩,
   ⟨4737, 4753, 1024, 44, 13, 1, false⟩, ⟨4753, 4769, 1024, 44, 13, 1, false⟩,
   ⟨4769, 4785, 1024, 44, 13, 1, false⟩, ⟨4785, 4801, 1024, 44, 13, 1, false⟩,
   ⟨4801, 4817, 1024, 44, 12, 1, false⟩, ⟨4817, 4833, 1024, 44, 12, 1, false⟩,
   ⟨4833, 4849, 1024, 44, 12, 1, false⟩, ⟨4849, 4865, 1024, 44, 12, 1, false⟩,
   ⟨4865, 4881, 1024, 44, 11, 1, false⟩, ⟨4881, 4897, 1024, 44, 11, 1, false⟩,
   ⟨4897, 4913, 1024, 44, 11, 1, false⟩, ⟨4913, 4929, 1024, 44, 11, 1, false⟩,
   ⟨4929, 4945, 1024, 44, 11, 1, false⟩, ⟨4945, 4961, 1024, 44, 11, 1, false⟩,
   ⟨4961, 4977, 1024, 44, 11, 1, false⟩, ⟨4977, 4993, 1024, 44, 11, 1, false⟩,
   ⟨4993, 5025, 1024, 44, 15, 1, false⟩, ⟨5025, 5057, 1024, 44, 13, 1, false⟩,
   ⟨5057, 5089, 1024, 44, 13, 1, false⟩, ⟨5089, 5121, 1024, 44, 12, 1, false⟩,
   ⟨5121, 5153, 1024, 43, 12, 1, false⟩, ⟨5153, 5185, 1024, 43, 11, 1, false⟩,
   ⟨5185, 5217, 1024, 43, 11, 1, false⟩, ⟨5217, 5249, 1024, 43, 11, 1, false⟩,
   ⟨5249, 5281, 1024, 43, 11, 1, false⟩, ⟨5281, 5313, 1024, 43, 11, 1, false⟩]
private def b5ar_04b_od2_g0_boxes_c2 : List OddFastBox :=
  [⟨5313, 5345, 1024, 43, 11, 1, false⟩, ⟨5345, 5377, 1024, 43, 11, 1, false⟩,
   ⟨5377, 5409, 1024, 43, 11, 1, false⟩, ⟨5409, 5441, 1024, 43, 11, 1, false⟩,
   ⟨5441, 5473, 1024, 43, 11, 1, false⟩, ⟨5473, 5505, 1024, 43, 11, 1, false⟩,
   ⟨5505, 5537, 1024, 43, 10, 1, false⟩, ⟨5537, 5569, 1024, 43, 10, 1, false⟩,
   ⟨5569, 5601, 1024, 43, 10, 1, false⟩, ⟨5601, 5633, 1024, 43, 10, 1, false⟩,
   ⟨5633, 5665, 1024, 43, 10, 1, false⟩, ⟨5665, 5697, 1024, 43, 10, 1, false⟩,
   ⟨5697, 5729, 1024, 43, 10, 1, false⟩, ⟨5729, 5761, 1024, 43, 10, 1, false⟩,
   ⟨5761, 5793, 1024, 43, 10, 1, false⟩, ⟨5793, 5825, 1024, 43, 10, 1, false⟩,
   ⟨5825, 5857, 1024, 43, 9, 1, false⟩, ⟨5857, 5889, 1024, 43, 9, 1, false⟩,
   ⟨5889, 5921, 1024, 43, 9, 1, false⟩, ⟨5921, 5953, 1024, 43, 9, 1, false⟩,
   ⟨5953, 5985, 1024, 43, 9, 1, false⟩, ⟨5985, 6017, 1024, 43, 9, 1, false⟩,
   ⟨6017, 6049, 1024, 43, 9, 1, false⟩, ⟨6049, 6081, 1024, 43, 9, 1, false⟩,
   ⟨6081, 6109, 1024, 43, 9, 1, false⟩, ⟨6109, 6137, 1024, 43, 9, 1, false⟩]
private def b5ar_04b_od2_g0_boxes : List OddFastBox :=
  b5ar_04b_od2_g0_boxes_c0 ++ b5ar_04b_od2_g0_boxes_c1 ++ b5ar_04b_od2_g0_boxes_c2
private theorem b5ar_04b_od2_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_04b_pPos b5ar_04b_pNeg b5ar_04b_pPosCol b5ar_04b_pNegCol
      62124 62208 165765 165850 120000 2 48 1 6137 1024
      4433 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_04b_pPos b5ar_04b_pNeg b5ar_04b_pPosCol b5ar_04b_pNegCol
      62124 62208 165765 165850 120000 2 48 1 6137 1024
      3449 1024 (b5ar_04b_od2_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_59 <|
  hr
private theorem b5ar_04b_od2_g0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_04b_pPos b5ar_04b_pNeg b5ar_04b_pPosCol b5ar_04b_pNegCol
      62124 62208 165765 165850 120000 2 48 1 6137 1024
      5313 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_04b_pPos b5ar_04b_pNeg b5ar_04b_pPosCol b5ar_04b_pNegCol
      62124 62208 165765 165850 120000 2 48 1 6137 1024
      4433 1024 (b5ar_04b_od2_g0_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_83 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_84 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_85 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_86 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_87 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_88 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_89 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_90 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_91 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_92 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_93 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_94 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_95 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_96 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_97 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_98 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_99 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_100 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_101 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_102 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_103 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_104 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_105 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_106 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_107 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_108 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_109 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_110 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_111 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_112 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_113 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_114 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_115 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_116 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_117 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_118 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_119 <|
  hr
private theorem b5ar_04b_od2_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_04b_pPos b5ar_04b_pNeg b5ar_04b_pPosCol b5ar_04b_pNegCol
      62124 62208 165765 165850 120000 2 48 1 6137 1024
      5313 1024 b5ar_04b_od2_g0_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_120 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_121 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_122 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_123 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_124 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_125 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_126 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_127 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_128 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_129 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_130 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_131 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_132 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_133 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_134 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_135 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_136 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_137 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_138 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_139 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_140 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_141 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_142 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_143 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_144 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od2_g0_145 <|
  checkOddSegFast_nil (by decide)
private theorem b5ar_04b_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_04b_pPos b5ar_04b_pNeg b5ar_04b_pPosCol b5ar_04b_pNegCol
      62124 62208 165765 165850 120000 2 48 1 6137 1024
      3449 1024 b5ar_04b_od2_g0_boxes = true :=
  b5ar_04b_od2_g0_ok_s0 <|
  b5ar_04b_od2_g0_ok_s1 <|
  b5ar_04b_od2_g0_ok_last

private theorem b5ar_04b_od2_g0 :
    OnRect 62124 62208 165765 165850 120000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5ar_04b_alpha 48 1 2
        3449 1024 6137 1024) :=
  b5ar_04b_gOddSeg 2 3449 1024 (by decide) 6137 1024 (by decide)
    b5ar_04b_od2_g0_boxes rfl b5ar_04b_od2_g0_ok

private theorem b5ar_04b_od3_g0_0 :
    b5ar_04b_odBoxOk 3
      ⟨128, 129, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_1 :
    b5ar_04b_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_2 :
    b5ar_04b_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_3 :
    b5ar_04b_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_4 :
    b5ar_04b_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_5 :
    b5ar_04b_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_6 :
    b5ar_04b_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_7 :
    b5ar_04b_odBoxOk 3
      ⟨135, 136, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_8 :
    b5ar_04b_odBoxOk 3
      ⟨136, 137, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_9 :
    b5ar_04b_odBoxOk 3
      ⟨137, 138, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_10 :
    b5ar_04b_odBoxOk 3
      ⟨138, 139, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_11 :
    b5ar_04b_odBoxOk 3
      ⟨139, 140, 32, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_12 :
    b5ar_04b_odBoxOk 3
      ⟨280, 281, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_13 :
    b5ar_04b_odBoxOk 3
      ⟨281, 282, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_14 :
    b5ar_04b_odBoxOk 3
      ⟨282, 283, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_15 :
    b5ar_04b_odBoxOk 3
      ⟨283, 284, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_16 :
    b5ar_04b_odBoxOk 3
      ⟨284, 285, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_17 :
    b5ar_04b_odBoxOk 3
      ⟨285, 286, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_18 :
    b5ar_04b_odBoxOk 3
      ⟨286, 287, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_19 :
    b5ar_04b_odBoxOk 3
      ⟨287, 288, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_20 :
    b5ar_04b_odBoxOk 3
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_21 :
    b5ar_04b_odBoxOk 3
      ⟨289, 290, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_22 :
    b5ar_04b_odBoxOk 3
      ⟨290, 291, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_23 :
    b5ar_04b_odBoxOk 3
      ⟨291, 292, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_24 :
    b5ar_04b_odBoxOk 3
      ⟨292, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_25 :
    b5ar_04b_odBoxOk 3
      ⟨293, 294, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_26 :
    b5ar_04b_odBoxOk 3
      ⟨294, 295, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_27 :
    b5ar_04b_odBoxOk 3
      ⟨295, 296, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_28 :
    b5ar_04b_odBoxOk 3
      ⟨296, 297, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_29 :
    b5ar_04b_odBoxOk 3
      ⟨297, 298, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_30 :
    b5ar_04b_odBoxOk 3
      ⟨298, 299, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_31 :
    b5ar_04b_odBoxOk 3
      ⟨299, 300, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_32 :
    b5ar_04b_odBoxOk 3
      ⟨300, 301, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_33 :
    b5ar_04b_odBoxOk 3
      ⟨301, 302, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_34 :
    b5ar_04b_odBoxOk 3
      ⟨302, 303, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_35 :
    b5ar_04b_odBoxOk 3
      ⟨303, 304, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_36 :
    b5ar_04b_odBoxOk 3
      ⟨304, 305, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_37 :
    b5ar_04b_odBoxOk 3
      ⟨305, 306, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_38 :
    b5ar_04b_odBoxOk 3
      ⟨306, 307, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_39 :
    b5ar_04b_odBoxOk 3
      ⟨307, 308, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_40 :
    b5ar_04b_odBoxOk 3
      ⟨308, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_41 :
    b5ar_04b_odBoxOk 3
      ⟨309, 310, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_42 :
    b5ar_04b_odBoxOk 3
      ⟨310, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_43 :
    b5ar_04b_odBoxOk 3
      ⟨311, 312, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_44 :
    b5ar_04b_odBoxOk 3
      ⟨312, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_45 :
    b5ar_04b_odBoxOk 3
      ⟨313, 314, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_46 :
    b5ar_04b_odBoxOk 3
      ⟨314, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_47 :
    b5ar_04b_odBoxOk 3
      ⟨315, 316, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_48 :
    b5ar_04b_odBoxOk 3
      ⟨316, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_49 :
    b5ar_04b_odBoxOk 3
      ⟨317, 318, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_50 :
    b5ar_04b_odBoxOk 3
      ⟨318, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_51 :
    b5ar_04b_odBoxOk 3
      ⟨319, 320, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_52 :
    b5ar_04b_odBoxOk 3
      ⟨320, 321, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_53 :
    b5ar_04b_odBoxOk 3
      ⟨321, 322, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_54 :
    b5ar_04b_odBoxOk 3
      ⟨322, 323, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_55 :
    b5ar_04b_odBoxOk 3
      ⟨323, 324, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_56 :
    b5ar_04b_odBoxOk 3
      ⟨324, 325, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_57 :
    b5ar_04b_odBoxOk 3
      ⟨325, 326, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_58 :
    b5ar_04b_odBoxOk 3
      ⟨163, 164, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_59 :
    b5ar_04b_odBoxOk 3
      ⟨164, 165, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_60 :
    b5ar_04b_odBoxOk 3
      ⟨165, 166, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_61 :
    b5ar_04b_odBoxOk 3
      ⟨166, 167, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_62 :
    b5ar_04b_odBoxOk 3
      ⟨167, 168, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_63 :
    b5ar_04b_odBoxOk 3
      ⟨168, 169, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_64 :
    b5ar_04b_odBoxOk 3
      ⟨169, 170, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_65 :
    b5ar_04b_odBoxOk 3
      ⟨170, 171, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_66 :
    b5ar_04b_odBoxOk 3
      ⟨171, 172, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_67 :
    b5ar_04b_odBoxOk 3
      ⟨172, 173, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_68 :
    b5ar_04b_odBoxOk 3
      ⟨173, 174, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od3_g0_69 :
    b5ar_04b_odBoxOk 3
      ⟨174, 175, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private def b5ar_04b_od3_g0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 13, 1, true⟩, ⟨129, 130, 32, 44, 12, 1, true⟩,
   ⟨130, 131, 32, 44, 12, 1, true⟩, ⟨131, 132, 32, 44, 12, 1, true⟩,
   ⟨132, 133, 32, 44, 12, 1, true⟩, ⟨133, 134, 32, 44, 12, 1, true⟩,
   ⟨134, 135, 32, 44, 13, 1, true⟩, ⟨135, 136, 32, 44, 13, 1, true⟩,
   ⟨136, 137, 32, 44, 13, 1, true⟩, ⟨137, 138, 32, 44, 14, 1, true⟩,
   ⟨138, 139, 32, 44, 14, 1, true⟩, ⟨139, 140, 32, 44, 16, 1, true⟩,
   ⟨280, 281, 64, 44, 12, 1, true⟩, ⟨281, 282, 64, 44, 12, 1, true⟩,
   ⟨282, 283, 64, 44, 12, 1, true⟩, ⟨283, 284, 64, 44, 12, 1, true⟩,
   ⟨284, 285, 64, 44, 12, 1, true⟩, ⟨285, 286, 64, 44, 12, 1, true⟩,
   ⟨286, 287, 64, 44, 12, 1, true⟩, ⟨287, 288, 64, 44, 12, 1, true⟩,
   ⟨288, 289, 64, 44, 13, 1, false⟩, ⟨289, 290, 64, 44, 13, 1, false⟩,
   ⟨290, 291, 64, 44, 13, 1, false⟩, ⟨291, 292, 64, 44, 13, 1, false⟩,
   ⟨292, 293, 64, 44, 13, 1, false⟩, ⟨293, 294, 64, 44, 13, 1, false⟩,
   ⟨294, 295, 64, 44, 13, 1, false⟩, ⟨295, 296, 64, 44, 13, 1, false⟩,
   ⟨296, 297, 64, 44, 13, 1, false⟩, ⟨297, 298, 64, 44, 13, 1, false⟩,
   ⟨298, 299, 64, 44, 13, 1, false⟩, ⟨299, 300, 64, 44, 13, 1, false⟩,
   ⟨300, 301, 64, 44, 13, 1, false⟩, ⟨301, 302, 64, 44, 13, 1, false⟩,
   ⟨302, 303, 64, 44, 13, 1, false⟩, ⟨303, 304, 64, 44, 13, 1, false⟩,
   ⟨304, 305, 64, 44, 13, 1, false⟩, ⟨305, 306, 64, 44, 13, 1, false⟩,
   ⟨306, 307, 64, 44, 13, 1, false⟩, ⟨307, 308, 64, 44, 12, 1, false⟩,
   ⟨308, 309, 64, 44, 12, 1, false⟩, ⟨309, 310, 64, 44, 12, 1, false⟩,
   ⟨310, 311, 64, 44, 12, 1, false⟩, ⟨311, 312, 64, 44, 12, 1, false⟩,
   ⟨312, 313, 64, 44, 12, 1, false⟩, ⟨313, 314, 64, 44, 12, 1, false⟩,
   ⟨314, 315, 64, 44, 12, 1, false⟩, ⟨315, 316, 64, 44, 12, 1, false⟩,
   ⟨316, 317, 64, 44, 12, 1, false⟩, ⟨317, 318, 64, 44, 12, 1, false⟩,
   ⟨318, 319, 64, 44, 12, 1, false⟩, ⟨319, 320, 64, 44, 12, 1, false⟩,
   ⟨320, 321, 64, 43, 12, 1, false⟩, ⟨321, 322, 64, 43, 12, 1, false⟩,
   ⟨322, 323, 64, 43, 12, 1, false⟩, ⟨323, 324, 64, 43, 12, 1, false⟩,
   ⟨324, 325, 64, 43, 12, 1, false⟩, ⟨325, 326, 64, 43, 12, 1, false⟩,
   ⟨163, 164, 32, 43, 14, 1, false⟩, ⟨164, 165, 32, 43, 13, 1, false⟩,
   ⟨165, 166, 32, 43, 12, 1, false⟩, ⟨166, 167, 32, 43, 12, 1, false⟩,
   ⟨167, 168, 32, 43, 12, 1, false⟩, ⟨168, 169, 32, 43, 11, 1, false⟩,
   ⟨169, 170, 32, 43, 11, 1, false⟩, ⟨170, 171, 32, 43, 10, 1, false⟩,
   ⟨171, 172, 32, 43, 10, 1, false⟩, ⟨172, 173, 32, 43, 10, 1, false⟩,
   ⟨173, 174, 32, 43, 10, 1, false⟩, ⟨174, 175, 32, 43, 10, 1, false⟩]
private theorem b5ar_04b_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_04b_pPos b5ar_04b_pNeg b5ar_04b_pPosCol b5ar_04b_pNegCol
      62124 62208 165765 165850 120000 3 48 1 175 32 128 32 b5ar_04b_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od3_g0_69 <|
  checkOddSegFast_nil (by decide)

private theorem b5ar_04b_od3_g0 :
    OnRect 62124 62208 165765 165850 120000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5ar_04b_alpha 48 1 3
        128 32 175 32) :=
  b5ar_04b_gOddSeg 3 128 32 (by decide) 175 32 (by decide)
    b5ar_04b_od3_g0_boxes rfl b5ar_04b_od3_g0_ok

private theorem b5ar_04b_od4_g0_0 :
    b5ar_04b_odBoxOk 4
      ⟨3047, 3059, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od4_g0_1 :
    b5ar_04b_odBoxOk 4
      ⟨3059, 3071, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od4_g0_2 :
    b5ar_04b_odBoxOk 4
      ⟨3071, 3083, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od4_g0_3 :
    b5ar_04b_odBoxOk 4
      ⟨3083, 3095, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od4_g0_4 :
    b5ar_04b_odBoxOk 4
      ⟨3095, 3107, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od4_g0_5 :
    b5ar_04b_odBoxOk 4
      ⟨3107, 3113, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od4_g0_6 :
    b5ar_04b_odBoxOk 4
      ⟨3113, 3119, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od4_g0_7 :
    b5ar_04b_odBoxOk 4
      ⟨3119, 3125, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od4_g0_8 :
    b5ar_04b_odBoxOk 4
      ⟨3125, 3131, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od4_g0_9 :
    b5ar_04b_odBoxOk 4
      ⟨3131, 3137, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od4_g0_10 :
    b5ar_04b_odBoxOk 4
      ⟨3137, 3143, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od4_g0_11 :
    b5ar_04b_odBoxOk 4
      ⟨3143, 3149, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od4_g0_12 :
    b5ar_04b_odBoxOk 4
      ⟨3149, 3155, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od4_g0_13 :
    b5ar_04b_odBoxOk 4
      ⟨3155, 3161, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od4_g0_14 :
    b5ar_04b_odBoxOk 4
      ⟨3161, 3167, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od4_g0_15 :
    b5ar_04b_odBoxOk 4
      ⟨3167, 3173, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od4_g0_16 :
    b5ar_04b_odBoxOk 4
      ⟨3173, 3179, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od4_g0_17 :
    b5ar_04b_odBoxOk 4
      ⟨3179, 3191, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od4_g0_18 :
    b5ar_04b_odBoxOk 4
      ⟨3191, 3203, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od4_g0_19 :
    b5ar_04b_odBoxOk 4
      ⟨3203, 3215, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od4_g0_20 :
    b5ar_04b_odBoxOk 4
      ⟨3215, 3227, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od4_g0_21 :
    b5ar_04b_odBoxOk 4
      ⟨3227, 3239, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private def b5ar_04b_od4_g0_boxes : List OddFastBox :=
  [⟨3047, 3059, 512, 43, 10, 1, false⟩, ⟨3059, 3071, 512, 43, 11, 1, false⟩,
   ⟨3071, 3083, 512, 43, 11, 1, false⟩, ⟨3083, 3095, 512, 42, 11, 1, false⟩,
   ⟨3095, 3107, 512, 42, 13, 1, false⟩, ⟨3107, 3113, 512, 42, 11, 1, false⟩,
   ⟨3113, 3119, 512, 42, 11, 1, false⟩, ⟨3119, 3125, 512, 42, 12, 1, false⟩,
   ⟨3125, 3131, 512, 42, 13, 1, false⟩, ⟨3131, 3137, 512, 42, 13, 1, false⟩,
   ⟨3137, 3143, 512, 42, 13, 1, false⟩, ⟨3143, 3149, 512, 42, 13, 1, false⟩,
   ⟨3149, 3155, 512, 42, 13, 1, false⟩, ⟨3155, 3161, 512, 42, 13, 1, false⟩,
   ⟨3161, 3167, 512, 42, 12, 1, false⟩, ⟨3167, 3173, 512, 42, 11, 1, false⟩,
   ⟨3173, 3179, 512, 42, 11, 1, false⟩, ⟨3179, 3191, 512, 42, 13, 1, false⟩,
   ⟨3191, 3203, 512, 42, 11, 1, false⟩, ⟨3203, 3215, 512, 42, 11, 1, false⟩,
   ⟨3215, 3227, 512, 42, 11, 1, false⟩, ⟨3227, 3239, 512, 42, 10, 1, false⟩]
private theorem b5ar_04b_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_04b_pPos b5ar_04b_pNeg b5ar_04b_pPosCol b5ar_04b_pNegCol
      62124 62208 165765 165850 120000 4 48 1 3239 512 3047 512 b5ar_04b_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od4_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od4_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od4_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od4_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od4_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od4_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od4_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od4_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od4_g0_21 <|
  checkOddSegFast_nil (by decide)

private theorem b5ar_04b_od4_g0 :
    OnRect 62124 62208 165765 165850 120000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5ar_04b_alpha 48 1 4
        3047 512 3239 512) :=
  b5ar_04b_gOddSeg 4 3047 512 (by decide) 3239 512 (by decide)
    b5ar_04b_od4_g0_boxes rfl b5ar_04b_od4_g0_ok

private theorem b5ar_04b_od5_g0_0 :
    b5ar_04b_odBoxOk 5
      ⟨199, 200, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_1 :
    b5ar_04b_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_2 :
    b5ar_04b_odBoxOk 5
      ⟨201, 202, 32, 42, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_3 :
    b5ar_04b_odBoxOk 5
      ⟨404, 405, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_4 :
    b5ar_04b_odBoxOk 5
      ⟨405, 406, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_5 :
    b5ar_04b_odBoxOk 5
      ⟨406, 407, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_6 :
    b5ar_04b_odBoxOk 5
      ⟨407, 408, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_7 :
    b5ar_04b_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_8 :
    b5ar_04b_odBoxOk 5
      ⟨409, 410, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_9 :
    b5ar_04b_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_10 :
    b5ar_04b_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_11 :
    b5ar_04b_odBoxOk 5
      ⟨412, 413, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_12 :
    b5ar_04b_odBoxOk 5
      ⟨413, 415, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_13 :
    b5ar_04b_odBoxOk 5
      ⟨415, 417, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_14 :
    b5ar_04b_odBoxOk 5
      ⟨417, 418, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_15 :
    b5ar_04b_odBoxOk 5
      ⟨209, 210, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_16 :
    b5ar_04b_odBoxOk 5
      ⟨210, 211, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_17 :
    b5ar_04b_odBoxOk 5
      ⟨211, 212, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_18 :
    b5ar_04b_odBoxOk 5
      ⟨212, 213, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_19 :
    b5ar_04b_odBoxOk 5
      ⟨213, 214, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_20 :
    b5ar_04b_odBoxOk 5
      ⟨214, 215, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_21 :
    b5ar_04b_odBoxOk 5
      ⟨215, 216, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_22 :
    b5ar_04b_odBoxOk 5
      ⟨216, 217, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_23 :
    b5ar_04b_odBoxOk 5
      ⟨217, 218, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_24 :
    b5ar_04b_odBoxOk 5
      ⟨218, 219, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_25 :
    b5ar_04b_odBoxOk 5
      ⟨219, 220, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_26 :
    b5ar_04b_odBoxOk 5
      ⟨220, 221, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_27 :
    b5ar_04b_odBoxOk 5
      ⟨221, 222, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_28 :
    b5ar_04b_odBoxOk 5
      ⟨444, 445, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_29 :
    b5ar_04b_odBoxOk 5
      ⟨445, 446, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_30 :
    b5ar_04b_odBoxOk 5
      ⟨446, 447, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_31 :
    b5ar_04b_odBoxOk 5
      ⟨447, 448, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_32 :
    b5ar_04b_odBoxOk 5
      ⟨448, 449, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_33 :
    b5ar_04b_odBoxOk 5
      ⟨449, 450, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_34 :
    b5ar_04b_odBoxOk 5
      ⟨450, 451, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_35 :
    b5ar_04b_odBoxOk 5
      ⟨451, 452, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_36 :
    b5ar_04b_odBoxOk 5
      ⟨452, 453, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_37 :
    b5ar_04b_odBoxOk 5
      ⟨453, 454, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_38 :
    b5ar_04b_odBoxOk 5
      ⟨908, 909, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_39 :
    b5ar_04b_odBoxOk 5
      ⟨909, 910, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_40 :
    b5ar_04b_odBoxOk 5
      ⟨910, 911, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_41 :
    b5ar_04b_odBoxOk 5
      ⟨911, 912, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_42 :
    b5ar_04b_odBoxOk 5
      ⟨912, 913, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_43 :
    b5ar_04b_odBoxOk 5
      ⟨913, 914, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_44 :
    b5ar_04b_odBoxOk 5
      ⟨914, 915, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_45 :
    b5ar_04b_odBoxOk 5
      ⟨915, 917, 128, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_46 :
    b5ar_04b_odBoxOk 5
      ⟨917, 919, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_47 :
    b5ar_04b_odBoxOk 5
      ⟨919, 921, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_48 :
    b5ar_04b_odBoxOk 5
      ⟨921, 923, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_49 :
    b5ar_04b_odBoxOk 5
      ⟨923, 925, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_50 :
    b5ar_04b_odBoxOk 5
      ⟨925, 927, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_51 :
    b5ar_04b_odBoxOk 5
      ⟨927, 929, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_52 :
    b5ar_04b_odBoxOk 5
      ⟨929, 931, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_53 :
    b5ar_04b_odBoxOk 5
      ⟨931, 935, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_54 :
    b5ar_04b_odBoxOk 5
      ⟨935, 939, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_55 :
    b5ar_04b_odBoxOk 5
      ⟨1878, 1885, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od5_g0_56 :
    b5ar_04b_odBoxOk 5
      ⟨1885, 1892, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private def b5ar_04b_od5_g0_boxes : List OddFastBox :=
  [⟨199, 200, 32, 42, 12, 1, true⟩, ⟨200, 201, 32, 42, 12, 1, true⟩,
   ⟨201, 202, 32, 42, 16, 4, true⟩, ⟨404, 405, 64, 42, 12, 1, true⟩,
   ⟨405, 406, 64, 42, 12, 1, true⟩, ⟨406, 407, 64, 42, 12, 1, true⟩,
   ⟨407, 408, 64, 42, 12, 1, true⟩, ⟨408, 409, 64, 42, 12, 1, true⟩,
   ⟨409, 410, 64, 42, 12, 1, true⟩, ⟨410, 411, 64, 42, 12, 1, true⟩,
   ⟨411, 412, 64, 42, 12, 1, true⟩, ⟨412, 413, 64, 42, 11, 1, true⟩,
   ⟨413, 415, 64, 42, 14, 1, true⟩, ⟨415, 417, 64, 42, 12, 1, true⟩,
   ⟨417, 418, 64, 42, 11, 1, false⟩, ⟨209, 210, 32, 42, 14, 1, false⟩,
   ⟨210, 211, 32, 42, 12, 1, false⟩, ⟨211, 212, 32, 42, 12, 1, false⟩,
   ⟨212, 213, 32, 42, 12, 1, false⟩, ⟨213, 214, 32, 42, 12, 1, false⟩,
   ⟨214, 215, 32, 42, 12, 1, false⟩, ⟨215, 216, 32, 42, 12, 1, false⟩,
   ⟨216, 217, 32, 42, 12, 1, false⟩, ⟨217, 218, 32, 42, 12, 1, false⟩,
   ⟨218, 219, 32, 42, 12, 1, false⟩, ⟨219, 220, 32, 42, 12, 1, false⟩,
   ⟨220, 221, 32, 42, 12, 1, false⟩, ⟨221, 222, 32, 42, 14, 1, false⟩,
   ⟨444, 445, 64, 42, 11, 1, false⟩, ⟨445, 446, 64, 42, 11, 1, false⟩,
   ⟨446, 447, 64, 42, 11, 1, false⟩, ⟨447, 448, 64, 42, 12, 1, false⟩,
   ⟨448, 449, 64, 41, 12, 1, false⟩, ⟨449, 450, 64, 41, 12, 1, false⟩,
   ⟨450, 451, 64, 41, 12, 1, false⟩, ⟨451, 452, 64, 41, 12, 1, false⟩,
   ⟨452, 453, 64, 41, 13, 1, false⟩, ⟨453, 454, 64, 41, 14, 1, false⟩,
   ⟨908, 909, 128, 41, 12, 1, false⟩, ⟨909, 910, 128, 41, 12, 1, false⟩,
   ⟨910, 911, 128, 41, 12, 1, false⟩, ⟨911, 912, 128, 41, 12, 1, false⟩,
   ⟨912, 913, 128, 41, 12, 1, false⟩, ⟨913, 914, 128, 41, 12, 1, false⟩,
   ⟨914, 915, 128, 41, 12, 1, false⟩, ⟨915, 917, 128, 41, 16, 1, false⟩,
   ⟨917, 919, 128, 41, 14, 1, false⟩, ⟨919, 921, 128, 41, 13, 1, false⟩,
   ⟨921, 923, 128, 41, 12, 1, false⟩, ⟨923, 925, 128, 41, 12, 1, false⟩,
   ⟨925, 927, 128, 41, 12, 1, false⟩, ⟨927, 929, 128, 41, 11, 1, false⟩,
   ⟨929, 931, 128, 41, 11, 1, false⟩, ⟨931, 935, 128, 41, 12, 1, false⟩,
   ⟨935, 939, 128, 41, 11, 1, false⟩, ⟨1878, 1885, 256, 41, 10, 1, false⟩,
   ⟨1885, 1892, 256, 41, 10, 1, false⟩]
private theorem b5ar_04b_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_04b_pPos b5ar_04b_pNeg b5ar_04b_pPosCol b5ar_04b_pNegCol
      62124 62208 165765 165850 120000 5 48 1 1892 256 199 32 b5ar_04b_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od5_g0_56 <|
  checkOddSegFast_nil (by decide)

private theorem b5ar_04b_od5_g0 :
    OnRect 62124 62208 165765 165850 120000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5ar_04b_alpha 48 1 5
        199 32 1892 256) :=
  b5ar_04b_gOddSeg 5 199 32 (by decide) 1892 256 (by decide)
    b5ar_04b_od5_g0_boxes rfl b5ar_04b_od5_g0_ok

private theorem b5ar_04b_od6_g0_0 :
    b5ar_04b_odBoxOk 6
      ⟨7685, 7704, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_g0_1 :
    b5ar_04b_odBoxOk 6
      ⟨7704, 7723, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_g0_2 :
    b5ar_04b_odBoxOk 6
      ⟨7723, 7742, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_g0_3 :
    b5ar_04b_odBoxOk 6
      ⟨7742, 7761, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_g0_4 :
    b5ar_04b_odBoxOk 6
      ⟨15522, 15541, 2048, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_g0_5 :
    b5ar_04b_odBoxOk 6
      ⟨15541, 15560, 2048, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_g0_6 :
    b5ar_04b_odBoxOk 6
      ⟨15560, 15579, 2048, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_g0_7 :
    b5ar_04b_odBoxOk 6
      ⟨15579, 15598, 2048, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_g0_8 :
    b5ar_04b_odBoxOk 6
      ⟨15598, 15617, 2048, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_g0_9 :
    b5ar_04b_odBoxOk 6
      ⟨15617, 15636, 2048, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_g0_10 :
    b5ar_04b_odBoxOk 6
      ⟨15636, 15655, 2048, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_g0_11 :
    b5ar_04b_odBoxOk 6
      ⟨15655, 15674, 2048, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_g0_12 :
    b5ar_04b_odBoxOk 6
      ⟨15674, 15693, 2048, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_g0_13 :
    b5ar_04b_odBoxOk 6
      ⟨15693, 15712, 2048, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_g0_14 :
    b5ar_04b_odBoxOk 6
      ⟨15712, 15731, 2048, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_g0_15 :
    b5ar_04b_odBoxOk 6
      ⟨15731, 15750, 2048, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_g0_16 :
    b5ar_04b_odBoxOk 6
      ⟨15750, 15769, 2048, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_g0_17 :
    b5ar_04b_odBoxOk 6
      ⟨15769, 15788, 2048, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_g0_18 :
    b5ar_04b_odBoxOk 6
      ⟨7894, 7913, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_g0_19 :
    b5ar_04b_odBoxOk 6
      ⟨7913, 7932, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_g0_20 :
    b5ar_04b_odBoxOk 6
      ⟨7932, 7951, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_g0_21 :
    b5ar_04b_odBoxOk 6
      ⟨7951, 7970, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_g0_22 :
    b5ar_04b_odBoxOk 6
      ⟨7970, 7989, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private def b5ar_04b_od6_g0_boxes : List OddFastBox :=
  [⟨7685, 7704, 1024, 41, 11, 1, false⟩, ⟨7704, 7723, 1024, 41, 11, 1, false⟩,
   ⟨7723, 7742, 1024, 41, 11, 1, false⟩, ⟨7742, 7761, 1024, 41, 13, 1, false⟩,
   ⟨15522, 15541, 2048, 41, 11, 1, false⟩, ⟨15541, 15560, 2048, 41, 11, 1, false⟩,
   ⟨15560, 15579, 2048, 41, 12, 1, false⟩, ⟨15579, 15598, 2048, 41, 12, 1, false⟩,
   ⟨15598, 15617, 2048, 41, 13, 1, false⟩, ⟨15617, 15636, 2048, 41, 13, 1, false⟩,
   ⟨15636, 15655, 2048, 41, 13, 1, false⟩, ⟨15655, 15674, 2048, 41, 13, 1, false⟩,
   ⟨15674, 15693, 2048, 41, 13, 1, false⟩, ⟨15693, 15712, 2048, 41, 13, 1, false⟩,
   ⟨15712, 15731, 2048, 41, 13, 1, false⟩, ⟨15731, 15750, 2048, 41, 12, 1, false⟩,
   ⟨15750, 15769, 2048, 41, 11, 1, false⟩, ⟨15769, 15788, 2048, 41, 11, 1, false⟩,
   ⟨7894, 7913, 1024, 41, 13, 1, false⟩, ⟨7913, 7932, 1024, 41, 11, 1, false⟩,
   ⟨7932, 7951, 1024, 41, 11, 1, false⟩, ⟨7951, 7970, 1024, 41, 11, 1, false⟩,
   ⟨7970, 7989, 1024, 41, 10, 1, false⟩]
private theorem b5ar_04b_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_04b_pPos b5ar_04b_pNeg b5ar_04b_pPosCol b5ar_04b_pNegCol
      62124 62208 165765 165850 120000 6 48 1 7989 1024 7685 1024 b5ar_04b_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od6_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od6_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od6_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od6_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od6_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od6_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od6_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od6_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od6_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od6_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od6_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od6_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od6_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od6_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od6_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od6_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od6_g0_22 <|
  checkOddSegFast_nil (by decide)

private theorem b5ar_04b_od6_g0 :
    OnRect 62124 62208 165765 165850 120000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5ar_04b_alpha 48 1 6
        7685 1024 7989 1024) :=
  b5ar_04b_gOddSeg 6 7685 1024 (by decide) 7989 1024 (by decide)
    b5ar_04b_od6_g0_boxes rfl b5ar_04b_od6_g0_ok

private theorem b5ar_04b_od7_g0_0 :
    b5ar_04b_odBoxOk 7
      ⟨8856, 8875, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od7_g0_1 :
    b5ar_04b_odBoxOk 7
      ⟨8875, 8894, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od7_g0_2 :
    b5ar_04b_odBoxOk 7
      ⟨8894, 8913, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od7_g0_3 :
    b5ar_04b_odBoxOk 7
      ⟨8913, 8932, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od7_g0_4 :
    b5ar_04b_odBoxOk 7
      ⟨8932, 8951, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od7_g0_5 :
    b5ar_04b_odBoxOk 7
      ⟨8951, 8970, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od7_g0_6 :
    b5ar_04b_odBoxOk 7
      ⟨8970, 8989, 1024, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od7_g0_7 :
    b5ar_04b_odBoxOk 7
      ⟨8989, 9008, 1024, 40, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od7_g0_8 :
    b5ar_04b_odBoxOk 7
      ⟨18016, 18035, 2048, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od7_g0_9 :
    b5ar_04b_odBoxOk 7
      ⟨18035, 18073, 2048, 40, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od7_g0_10 :
    b5ar_04b_odBoxOk 7
      ⟨18073, 18111, 2048, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od7_g0_11 :
    b5ar_04b_odBoxOk 7
      ⟨18111, 18149, 2048, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od7_g0_12 :
    b5ar_04b_odBoxOk 7
      ⟨18149, 18187, 2048, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od7_g0_13 :
    b5ar_04b_odBoxOk 7
      ⟨18187, 18225, 2048, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od7_g0_14 :
    b5ar_04b_odBoxOk 7
      ⟨18225, 18263, 2048, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od7_g0_15 :
    b5ar_04b_odBoxOk 7
      ⟨18263, 18320, 2048, 40, 11, 1, false⟩ = true := by
  decide +kernel
private def b5ar_04b_od7_g0_boxes : List OddFastBox :=
  [⟨8856, 8875, 1024, 40, 10, 1, false⟩, ⟨8875, 8894, 1024, 40, 10, 1, false⟩,
   ⟨8894, 8913, 1024, 40, 11, 1, false⟩, ⟨8913, 8932, 1024, 40, 11, 1, false⟩,
   ⟨8932, 8951, 1024, 40, 12, 1, false⟩, ⟨8951, 8970, 1024, 40, 12, 1, false⟩,
   ⟨8970, 8989, 1024, 40, 14, 1, false⟩, ⟨8989, 9008, 1024, 40, 16, 1, false⟩,
   ⟨18016, 18035, 2048, 40, 12, 1, false⟩, ⟨18035, 18073, 2048, 40, 15, 1, false⟩,
   ⟨18073, 18111, 2048, 40, 13, 1, false⟩, ⟨18111, 18149, 2048, 40, 12, 1, false⟩,
   ⟨18149, 18187, 2048, 40, 12, 1, false⟩, ⟨18187, 18225, 2048, 40, 11, 1, false⟩,
   ⟨18225, 18263, 2048, 40, 10, 1, false⟩, ⟨18263, 18320, 2048, 40, 11, 1, false⟩]
private theorem b5ar_04b_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_04b_pPos b5ar_04b_pNeg b5ar_04b_pPosCol b5ar_04b_pNegCol
      62124 62208 165765 165850 120000 7 48 1 18320 2048 8856 1024 b5ar_04b_od7_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od7_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od7_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od7_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od7_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od7_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od7_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od7_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od7_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od7_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od7_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od7_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od7_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od7_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od7_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od7_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od7_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem b5ar_04b_od7_g0 :
    OnRect 62124 62208 165765 165850 120000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5ar_04b_alpha 48 1 7
        8856 1024 18320 2048) :=
  b5ar_04b_gOddSeg 7 8856 1024 (by decide) 18320 2048 (by decide)
    b5ar_04b_od7_g0_boxes rfl b5ar_04b_od7_g0_ok

private theorem b5ar_04b_od8_g0_0 :
    b5ar_04b_odBoxOk 8
      ⟨2598, 2603, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_g0_1 :
    b5ar_04b_odBoxOk 8
      ⟨5206, 5211, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_g0_2 :
    b5ar_04b_odBoxOk 8
      ⟨5211, 5216, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_g0_3 :
    b5ar_04b_odBoxOk 8
      ⟨5216, 5221, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_g0_4 :
    b5ar_04b_odBoxOk 8
      ⟨5221, 5226, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_g0_5 :
    b5ar_04b_odBoxOk 8
      ⟨5226, 5231, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_g0_6 :
    b5ar_04b_odBoxOk 8
      ⟨5231, 5236, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_g0_7 :
    b5ar_04b_odBoxOk 8
      ⟨5236, 5241, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_g0_8 :
    b5ar_04b_odBoxOk 8
      ⟨5241, 5246, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_g0_9 :
    b5ar_04b_odBoxOk 8
      ⟨5246, 5251, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_g0_10 :
    b5ar_04b_odBoxOk 8
      ⟨5251, 5256, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_g0_11 :
    b5ar_04b_odBoxOk 8
      ⟨5256, 5261, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_g0_12 :
    b5ar_04b_odBoxOk 8
      ⟨5261, 5271, 512, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od8_g0_13 :
    b5ar_04b_odBoxOk 8
      ⟨5271, 5276, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private def b5ar_04b_od8_g0_boxes : List OddFastBox :=
  [⟨2598, 2603, 256, 38, 11, 1, false⟩, ⟨5206, 5211, 512, 38, 10, 1, false⟩,
   ⟨5211, 5216, 512, 38, 11, 1, false⟩, ⟨5216, 5221, 512, 38, 11, 1, false⟩,
   ⟨5221, 5226, 512, 38, 11, 1, false⟩, ⟨5226, 5231, 512, 38, 11, 1, false⟩,
   ⟨5231, 5236, 512, 38, 11, 1, false⟩, ⟨5236, 5241, 512, 38, 11, 1, false⟩,
   ⟨5241, 5246, 512, 38, 11, 1, false⟩, ⟨5246, 5251, 512, 38, 11, 1, false⟩,
   ⟨5251, 5256, 512, 38, 11, 1, false⟩, ⟨5256, 5261, 512, 38, 10, 1, false⟩,
   ⟨5261, 5271, 512, 38, 13, 1, false⟩, ⟨5271, 5276, 512, 38, 9, 1, false⟩]
private theorem b5ar_04b_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_04b_pPos b5ar_04b_pNeg b5ar_04b_pPosCol b5ar_04b_pNegCol
      62124 62208 165765 165850 120000 8 48 1 5276 512 2598 256 b5ar_04b_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od8_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od8_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od8_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od8_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od8_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od8_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od8_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od8_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od8_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od8_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od8_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od8_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_04b_od8_g0_13 <|
  checkOddSegFast_nil (by decide)

private theorem b5ar_04b_od8_g0 :
    OnRect 62124 62208 165765 165850 120000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5ar_04b_alpha 48 1 8
        2598 256 5276 512) :=
  b5ar_04b_gOddSeg 8 2598 256 (by decide) 5276 512 (by decide)
    b5ar_04b_od8_g0_boxes rfl b5ar_04b_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
