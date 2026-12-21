/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR00abaCore

/-!
# Tile-level gap boxes for `b5ar_00aba` (windows the parent `pcp022` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b5ar_00aba_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b5ar_00aba_m11 b5ar_00aba_m12 b5ar_00aba_m22
      b5ar_00aba_m11Col b5ar_00aba_m12Col b5ar_00aba_m22Col
      b5ar_00aba_hsI b5ar_00aba_hσI b5ar_00aba_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 124332 124416 330000 330085 240000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b5ar_00aba_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b5ar_00aba_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b5ar_00aba_m11 b5ar_00aba_m12 b5ar_00aba_m22
    b5ar_00aba_m11Col b5ar_00aba_m12Col b5ar_00aba_m22Col
    (by decide) (by decide) (by decide) b5ar_00aba_mat_ok
    b5ar_00aba_m11Col_ok b5ar_00aba_m12Col_ok b5ar_00aba_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b5ar_00aba_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b5ar_00aba_pPos b5ar_00aba_pNeg
      b5ar_00aba_pPosCol b5ar_00aba_pNegCol
      124332 124416 330000 330085 240000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 124332 124416 330000 330085 240000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5ar_00aba_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b5ar_00aba_δ0I.Mem s35_scale
      (((330000 + 330085 - (124332 + 124416) : ℤ) : ℝ) / ((2 * 240000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b5ar_00aba_hδI.Mem s35_scale
      (((330085 - 330000 + (124416 - 124332) : ℤ) : ℝ) / ((2 * 240000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b5ar_00aba_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b5ar_00aba_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b5ar_00aba_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b5ar_00aba_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b5ar_00aba_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b5ar_00aba_psi_ok
    b5ar_00aba_pPosCol_ok b5ar_00aba_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b5ar_00aba_ev0_g0_0 :
    b5ar_00aba_evBoxOk 0
      ⟨192, 193, 64, 23, 7, 1⟩ = true := by
  decide +kernel
private def b5ar_00aba_ev0_g0_boxes : List EvenFastBox :=
  [⟨192, 193, 64, 23, 7, 1⟩]
private theorem b5ar_00aba_ev0_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b5ar_00aba_m11 b5ar_00aba_m12 b5ar_00aba_m22
      b5ar_00aba_m11Col b5ar_00aba_m12Col b5ar_00aba_m22Col
      b5ar_00aba_hsI b5ar_00aba_hσI b5ar_00aba_heI
      0 48 1 193 64 192 64 b5ar_00aba_ev0_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev0_g0_0 <|
  checkEvenSegFast_nil (by decide)

private theorem b5ar_00aba_ev0_g0 :
    OnRect 124332 124416 330000 330085 240000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b5ar_00aba_alpha 48 1 0
        192 64 193 64) :=
  b5ar_00aba_gEvenSeg 0 192 64 (by decide) 193 64 (by decide)
    b5ar_00aba_ev0_g0_boxes rfl b5ar_00aba_ev0_g0_ok

private theorem b5ar_00aba_ev2_g0_0 :
    b5ar_00aba_evBoxOk 2
      ⟨768, 769, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev2_g0_1 :
    b5ar_00aba_evBoxOk 2
      ⟨769, 771, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev2_g0_2 :
    b5ar_00aba_evBoxOk 2
      ⟨771, 772, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private def b5ar_00aba_ev2_g0_boxes : List EvenFastBox :=
  [⟨768, 769, 256, 27, 8, 1⟩, ⟨769, 771, 256, 23, 7, 1⟩, ⟨771, 772, 256, 27, 6, 1⟩]
private theorem b5ar_00aba_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b5ar_00aba_m11 b5ar_00aba_m12 b5ar_00aba_m22
      b5ar_00aba_m11Col b5ar_00aba_m12Col b5ar_00aba_m22Col
      b5ar_00aba_hsI b5ar_00aba_hσI b5ar_00aba_heI
      2 48 1 772 256 768 256 b5ar_00aba_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev2_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev2_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem b5ar_00aba_ev2_g0 :
    OnRect 124332 124416 330000 330085 240000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b5ar_00aba_alpha 48 1 2
        768 256 772 256) :=
  b5ar_00aba_gEvenSeg 2 768 256 (by decide) 772 256 (by decide)
    b5ar_00aba_ev2_g0_boxes rfl b5ar_00aba_ev2_g0_ok

private theorem b5ar_00aba_ev2_g1_0 :
    b5ar_00aba_evBoxOk 2
      ⟨11084, 11101, 2048, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev2_g1_1 :
    b5ar_00aba_evBoxOk 2
      ⟨11101, 11118, 2048, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev2_g1_2 :
    b5ar_00aba_evBoxOk 2
      ⟨11118, 11135, 2048, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev2_g1_3 :
    b5ar_00aba_evBoxOk 2
      ⟨11135, 11152, 2048, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev2_g1_4 :
    b5ar_00aba_evBoxOk 2
      ⟨11152, 11169, 2048, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev2_g1_5 :
    b5ar_00aba_evBoxOk 2
      ⟨11169, 11186, 2048, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev2_g1_6 :
    b5ar_00aba_evBoxOk 2
      ⟨11186, 11203, 2048, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev2_g1_7 :
    b5ar_00aba_evBoxOk 2
      ⟨11203, 11220, 2048, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev2_g1_8 :
    b5ar_00aba_evBoxOk 2
      ⟨11220, 11237, 2048, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev2_g1_9 :
    b5ar_00aba_evBoxOk 2
      ⟨11237, 11254, 2048, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev2_g1_10 :
    b5ar_00aba_evBoxOk 2
      ⟨11254, 11271, 2048, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev2_g1_11 :
    b5ar_00aba_evBoxOk 2
      ⟨11271, 11288, 2048, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev2_g1_12 :
    b5ar_00aba_evBoxOk 2
      ⟨11288, 11305, 2048, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev2_g1_13 :
    b5ar_00aba_evBoxOk 2
      ⟨11305, 11322, 2048, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev2_g1_14 :
    b5ar_00aba_evBoxOk 2
      ⟨11322, 11339, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev2_g1_15 :
    b5ar_00aba_evBoxOk 2
      ⟨11339, 11356, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev2_g1_16 :
    b5ar_00aba_evBoxOk 2
      ⟨11356, 11373, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev2_g1_17 :
    b5ar_00aba_evBoxOk 2
      ⟨11373, 11390, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev2_g1_18 :
    b5ar_00aba_evBoxOk 2
      ⟨11390, 11407, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev2_g1_19 :
    b5ar_00aba_evBoxOk 2
      ⟨11407, 11424, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev2_g1_20 :
    b5ar_00aba_evBoxOk 2
      ⟨11424, 11441, 2048, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev2_g1_21 :
    b5ar_00aba_evBoxOk 2
      ⟨11441, 11458, 2048, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev2_g1_22 :
    b5ar_00aba_evBoxOk 2
      ⟨11458, 11475, 2048, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev2_g1_23 :
    b5ar_00aba_evBoxOk 2
      ⟨11475, 11492, 2048, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev2_g1_24 :
    b5ar_00aba_evBoxOk 2
      ⟨11492, 11509, 2048, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev2_g1_25 :
    b5ar_00aba_evBoxOk 2
      ⟨11509, 11526, 2048, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev2_g1_26 :
    b5ar_00aba_evBoxOk 2
      ⟨11526, 11543, 2048, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev2_g1_27 :
    b5ar_00aba_evBoxOk 2
      ⟨11543, 11560, 2048, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev2_g1_28 :
    b5ar_00aba_evBoxOk 2
      ⟨11560, 11577, 2048, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev2_g1_29 :
    b5ar_00aba_evBoxOk 2
      ⟨11577, 11594, 2048, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev2_g1_30 :
    b5ar_00aba_evBoxOk 2
      ⟨11594, 11611, 2048, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev2_g1_31 :
    b5ar_00aba_evBoxOk 2
      ⟨11611, 11628, 2048, 22, 6, 1⟩ = true := by
  decide +kernel
private def b5ar_00aba_ev2_g1_boxes : List EvenFastBox :=
  [⟨11084, 11101, 2048, 22, 6, 1⟩, ⟨11101, 11118, 2048, 22, 6, 1⟩, ⟨11118, 11135, 2048, 22, 6, 1⟩,
   ⟨11135, 11152, 2048, 22, 6, 1⟩, ⟨11152, 11169, 2048, 22, 6, 1⟩, ⟨11169, 11186, 2048, 22, 6, 1⟩,
   ⟨11186, 11203, 2048, 22, 6, 1⟩, ⟨11203, 11220, 2048, 22, 6, 1⟩, ⟨11220, 11237, 2048, 22, 6, 1⟩,
   ⟨11237, 11254, 2048, 22, 6, 1⟩, ⟨11254, 11271, 2048, 22, 6, 1⟩, ⟨11271, 11288, 2048, 22, 6, 1⟩,
   ⟨11288, 11305, 2048, 22, 6, 1⟩, ⟨11305, 11322, 2048, 22, 6, 1⟩, ⟨11322, 11339, 2048, 22, 7, 1⟩,
   ⟨11339, 11356, 2048, 22, 7, 1⟩, ⟨11356, 11373, 2048, 22, 7, 1⟩, ⟨11373, 11390, 2048, 22, 7, 1⟩,
   ⟨11390, 11407, 2048, 22, 7, 1⟩, ⟨11407, 11424, 2048, 22, 7, 1⟩, ⟨11424, 11441, 2048, 22, 6, 1⟩,
   ⟨11441, 11458, 2048, 22, 6, 1⟩, ⟨11458, 11475, 2048, 22, 6, 1⟩, ⟨11475, 11492, 2048, 22, 6, 1⟩,
   ⟨11492, 11509, 2048, 22, 6, 1⟩, ⟨11509, 11526, 2048, 22, 6, 1⟩, ⟨11526, 11543, 2048, 22, 6, 1⟩,
   ⟨11543, 11560, 2048, 22, 6, 1⟩, ⟨11560, 11577, 2048, 22, 6, 1⟩, ⟨11577, 11594, 2048, 22, 6, 1⟩,
   ⟨11594, 11611, 2048, 22, 6, 1⟩, ⟨11611, 11628, 2048, 22, 6, 1⟩]
private theorem b5ar_00aba_ev2_g1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b5ar_00aba_m11 b5ar_00aba_m12 b5ar_00aba_m22
      b5ar_00aba_m11Col b5ar_00aba_m12Col b5ar_00aba_m22Col
      b5ar_00aba_hsI b5ar_00aba_hσI b5ar_00aba_heI
      2 48 1 11628 2048 11084 2048 b5ar_00aba_ev2_g1_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev2_g1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev2_g1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev2_g1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev2_g1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev2_g1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev2_g1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev2_g1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev2_g1_7 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev2_g1_8 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev2_g1_9 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev2_g1_10 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev2_g1_11 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev2_g1_12 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev2_g1_13 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev2_g1_14 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev2_g1_15 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev2_g1_16 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev2_g1_17 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev2_g1_18 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev2_g1_19 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev2_g1_20 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev2_g1_21 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev2_g1_22 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev2_g1_23 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev2_g1_24 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev2_g1_25 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev2_g1_26 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev2_g1_27 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev2_g1_28 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev2_g1_29 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev2_g1_30 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev2_g1_31 <|
  checkEvenSegFast_nil (by decide)

private theorem b5ar_00aba_ev2_g1 :
    OnRect 124332 124416 330000 330085 240000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b5ar_00aba_alpha 48 1 2
        11084 2048 11628 2048) :=
  b5ar_00aba_gEvenSeg 2 11084 2048 (by decide) 11628 2048 (by decide)
    b5ar_00aba_ev2_g1_boxes rfl b5ar_00aba_ev2_g1_ok

private theorem b5ar_00aba_ev4_g0_0 :
    b5ar_00aba_evBoxOk 4
      ⟨1280, 1281, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev4_g0_1 :
    b5ar_00aba_evBoxOk 4
      ⟨1281, 1283, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev4_g0_2 :
    b5ar_00aba_evBoxOk 4
      ⟨1283, 1284, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private def b5ar_00aba_ev4_g0_boxes : List EvenFastBox :=
  [⟨1280, 1281, 256, 26, 8, 1⟩, ⟨1281, 1283, 256, 22, 6, 1⟩, ⟨1283, 1284, 256, 26, 5, 1⟩]
private theorem b5ar_00aba_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b5ar_00aba_m11 b5ar_00aba_m12 b5ar_00aba_m22
      b5ar_00aba_m11Col b5ar_00aba_m12Col b5ar_00aba_m22Col
      b5ar_00aba_hsI b5ar_00aba_hσI b5ar_00aba_heI
      4 48 1 1284 256 1280 256 b5ar_00aba_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev4_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev4_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem b5ar_00aba_ev4_g0 :
    OnRect 124332 124416 330000 330085 240000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b5ar_00aba_alpha 48 1 4
        1280 256 1284 256) :=
  b5ar_00aba_gEvenSeg 4 1280 256 (by decide) 1284 256 (by decide)
    b5ar_00aba_ev4_g0_boxes rfl b5ar_00aba_ev4_g0_ok

private theorem b5ar_00aba_ev4_g1_0 :
    b5ar_00aba_evBoxOk 4
      ⟨2717, 2725, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev4_g1_1 :
    b5ar_00aba_evBoxOk 4
      ⟨2725, 2733, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev4_g1_2 :
    b5ar_00aba_evBoxOk 4
      ⟨2733, 2741, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev4_g1_3 :
    b5ar_00aba_evBoxOk 4
      ⟨2741, 2749, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private def b5ar_00aba_ev4_g1_boxes : List EvenFastBox :=
  [⟨2717, 2725, 512, 22, 7, 1⟩, ⟨2725, 2733, 512, 22, 7, 1⟩, ⟨2733, 2741, 512, 22, 7, 1⟩,
   ⟨2741, 2749, 512, 22, 7, 1⟩]
private theorem b5ar_00aba_ev4_g1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b5ar_00aba_m11 b5ar_00aba_m12 b5ar_00aba_m22
      b5ar_00aba_m11Col b5ar_00aba_m12Col b5ar_00aba_m22Col
      b5ar_00aba_hsI b5ar_00aba_hσI b5ar_00aba_heI
      4 48 1 2749 512 2717 512 b5ar_00aba_ev4_g1_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev4_g1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev4_g1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev4_g1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev4_g1_3 <|
  checkEvenSegFast_nil (by decide)

private theorem b5ar_00aba_ev4_g1 :
    OnRect 124332 124416 330000 330085 240000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b5ar_00aba_alpha 48 1 4
        2717 512 2749 512) :=
  b5ar_00aba_gEvenSeg 4 2717 512 (by decide) 2749 512 (by decide)
    b5ar_00aba_ev4_g1_boxes rfl b5ar_00aba_ev4_g1_ok

private theorem b5ar_00aba_ev6_g0_0 :
    b5ar_00aba_evBoxOk 6
      ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev6_g0_1 :
    b5ar_00aba_evBoxOk 6
      ⟨1793, 1795, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev6_g0_2 :
    b5ar_00aba_evBoxOk 6
      ⟨1795, 1796, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private def b5ar_00aba_ev6_g0_boxes : List EvenFastBox :=
  [⟨1792, 1793, 256, 25, 7, 1⟩, ⟨1793, 1795, 256, 21, 6, 1⟩, ⟨1795, 1796, 256, 25, 6, 1⟩]
private theorem b5ar_00aba_ev6_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b5ar_00aba_m11 b5ar_00aba_m12 b5ar_00aba_m22
      b5ar_00aba_m11Col b5ar_00aba_m12Col b5ar_00aba_m22Col
      b5ar_00aba_hsI b5ar_00aba_hσI b5ar_00aba_heI
      6 48 1 1796 256 1792 256 b5ar_00aba_ev6_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev6_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev6_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev6_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem b5ar_00aba_ev6_g0 :
    OnRect 124332 124416 330000 330085 240000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b5ar_00aba_alpha 48 1 6
        1792 256 1796 256) :=
  b5ar_00aba_gEvenSeg 6 1792 256 (by decide) 1796 256 (by decide)
    b5ar_00aba_ev6_g0_boxes rfl b5ar_00aba_ev6_g0_ok

private theorem b5ar_00aba_ev6_g1_0 :
    b5ar_00aba_evBoxOk 6
      ⟨2492, 2495, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev6_g1_1 :
    b5ar_00aba_evBoxOk 6
      ⟨2495, 2498, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev6_g1_2 :
    b5ar_00aba_evBoxOk 6
      ⟨2498, 2501, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev6_g1_3 :
    b5ar_00aba_evBoxOk 6
      ⟨2501, 2504, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev6_g1_4 :
    b5ar_00aba_evBoxOk 6
      ⟨2504, 2507, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev6_g1_5 :
    b5ar_00aba_evBoxOk 6
      ⟨2507, 2510, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev6_g1_6 :
    b5ar_00aba_evBoxOk 6
      ⟨2510, 2513, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_ev6_g1_7 :
    b5ar_00aba_evBoxOk 6
      ⟨2513, 2516, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private def b5ar_00aba_ev6_g1_boxes : List EvenFastBox :=
  [⟨2492, 2495, 256, 20, 5, 1⟩, ⟨2495, 2498, 256, 20, 5, 1⟩, ⟨2498, 2501, 256, 20, 5, 1⟩,
   ⟨2501, 2504, 256, 20, 5, 1⟩, ⟨2504, 2507, 256, 20, 5, 1⟩, ⟨2507, 2510, 256, 20, 5, 1⟩,
   ⟨2510, 2513, 256, 20, 5, 1⟩, ⟨2513, 2516, 256, 20, 5, 1⟩]
private theorem b5ar_00aba_ev6_g1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b5ar_00aba_m11 b5ar_00aba_m12 b5ar_00aba_m22
      b5ar_00aba_m11Col b5ar_00aba_m12Col b5ar_00aba_m22Col
      b5ar_00aba_hsI b5ar_00aba_hσI b5ar_00aba_heI
      6 48 1 2516 256 2492 256 b5ar_00aba_ev6_g1_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev6_g1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev6_g1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev6_g1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev6_g1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev6_g1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev6_g1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev6_g1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) b5ar_00aba_ev6_g1_7 <|
  checkEvenSegFast_nil (by decide)

private theorem b5ar_00aba_ev6_g1 :
    OnRect 124332 124416 330000 330085 240000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b5ar_00aba_alpha 48 1 6
        2492 256 2516 256) :=
  b5ar_00aba_gEvenSeg 6 2492 256 (by decide) 2516 256 (by decide)
    b5ar_00aba_ev6_g1_boxes rfl b5ar_00aba_ev6_g1_ok

private theorem b5ar_00aba_od0_g0_0 :
    b5ar_00aba_odBoxOk 0
      ⟨384, 387, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od0_g0_1 :
    b5ar_00aba_odBoxOk 0
      ⟨387, 390, 128, 45, 9, 1, false⟩ = true := by
  decide +kernel
private def b5ar_00aba_od0_g0_boxes : List OddFastBox :=
  [⟨384, 387, 128, 45, 11, 1, false⟩, ⟨387, 390, 128, 45, 9, 1, false⟩]
private theorem b5ar_00aba_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_00aba_pPos b5ar_00aba_pNeg b5ar_00aba_pPosCol b5ar_00aba_pNegCol
      124332 124416 330000 330085 240000 0 48 1 390 128 384 128 b5ar_00aba_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od0_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b5ar_00aba_od0_g0 :
    OnRect 124332 124416 330000 330085 240000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5ar_00aba_alpha 48 1 0
        384 128 390 128) :=
  b5ar_00aba_gOddSeg 0 384 128 (by decide) 390 128 (by decide)
    b5ar_00aba_od0_g0_boxes rfl b5ar_00aba_od0_g0_ok

private theorem b5ar_00aba_od0_g1_0 :
    b5ar_00aba_odBoxOk 0
      ⟨7567, 7599, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od0_g1_1 :
    b5ar_00aba_odBoxOk 0
      ⟨7599, 7615, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od0_g1_2 :
    b5ar_00aba_odBoxOk 0
      ⟨7615, 7631, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od0_g1_3 :
    b5ar_00aba_odBoxOk 0
      ⟨7631, 7647, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od0_g1_4 :
    b5ar_00aba_odBoxOk 0
      ⟨7647, 7663, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od0_g1_5 :
    b5ar_00aba_odBoxOk 0
      ⟨7663, 7679, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od0_g1_6 :
    b5ar_00aba_odBoxOk 0
      ⟨7679, 7695, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od0_g1_7 :
    b5ar_00aba_odBoxOk 0
      ⟨7695, 7711, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od0_g1_8 :
    b5ar_00aba_odBoxOk 0
      ⟨7711, 7727, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od0_g1_9 :
    b5ar_00aba_odBoxOk 0
      ⟨7727, 7743, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od0_g1_10 :
    b5ar_00aba_odBoxOk 0
      ⟨7743, 7759, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od0_g1_11 :
    b5ar_00aba_odBoxOk 0
      ⟨7759, 7775, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od0_g1_12 :
    b5ar_00aba_odBoxOk 0
      ⟨7775, 7807, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od0_g1_13 :
    b5ar_00aba_odBoxOk 0
      ⟨7807, 7823, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private def b5ar_00aba_od0_g1_boxes : List OddFastBox :=
  [⟨7567, 7599, 1024, 41, 11, 1, false⟩, ⟨7599, 7615, 1024, 41, 9, 1, false⟩,
   ⟨7615, 7631, 1024, 41, 9, 1, false⟩, ⟨7631, 7647, 1024, 41, 10, 1, false⟩,
   ⟨7647, 7663, 1024, 41, 10, 1, false⟩, ⟨7663, 7679, 1024, 41, 11, 1, false⟩,
   ⟨7679, 7695, 1024, 41, 11, 1, false⟩, ⟨7695, 7711, 1024, 41, 11, 1, false⟩,
   ⟨7711, 7727, 1024, 41, 10, 1, false⟩, ⟨7727, 7743, 1024, 41, 10, 1, false⟩,
   ⟨7743, 7759, 1024, 41, 10, 1, false⟩, ⟨7759, 7775, 1024, 41, 9, 1, false⟩,
   ⟨7775, 7807, 1024, 41, 13, 1, false⟩, ⟨7807, 7823, 1024, 41, 9, 1, false⟩]
private theorem b5ar_00aba_od0_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_00aba_pPos b5ar_00aba_pNeg b5ar_00aba_pPosCol b5ar_00aba_pNegCol
      124332 124416 330000 330085 240000 0 48 1 7823 1024 7567 1024 b5ar_00aba_od0_g1_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od0_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od0_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od0_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od0_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od0_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od0_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od0_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od0_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od0_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od0_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od0_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od0_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od0_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od0_g1_13 <|
  checkOddSegFast_nil (by decide)

private theorem b5ar_00aba_od0_g1 :
    OnRect 124332 124416 330000 330085 240000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5ar_00aba_alpha 48 1 0
        7567 1024 7823 1024) :=
  b5ar_00aba_gOddSeg 0 7567 1024 (by decide) 7823 1024 (by decide)
    b5ar_00aba_od0_g1_boxes rfl b5ar_00aba_od0_g1_ok

private theorem b5ar_00aba_od1_g0_0 :
    b5ar_00aba_odBoxOk 1
      ⟨128, 129, 64, 46, 13, 1, true⟩ = true := by
  decide +kernel
private def b5ar_00aba_od1_g0_boxes : List OddFastBox :=
  [⟨128, 129, 64, 46, 13, 1, true⟩]
private theorem b5ar_00aba_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_00aba_pPos b5ar_00aba_pNeg b5ar_00aba_pPosCol b5ar_00aba_pNegCol
      124332 124416 330000 330085 240000 1 48 1 129 64 128 64 b5ar_00aba_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od1_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b5ar_00aba_od1_g0 :
    OnRect 124332 124416 330000 330085 240000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5ar_00aba_alpha 48 1 1
        128 64 129 64) :=
  b5ar_00aba_gOddSeg 1 128 64 (by decide) 129 64 (by decide)
    b5ar_00aba_od1_g0_boxes rfl b5ar_00aba_od1_g0_ok

private theorem b5ar_00aba_od2_g0_0 :
    b5ar_00aba_odBoxOk 2
      ⟨3449, 3513, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_1 :
    b5ar_00aba_odBoxOk 2
      ⟨3513, 3577, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_2 :
    b5ar_00aba_odBoxOk 2
      ⟨3577, 3609, 1024, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_3 :
    b5ar_00aba_odBoxOk 2
      ⟨3609, 3641, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_4 :
    b5ar_00aba_odBoxOk 2
      ⟨3641, 3673, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_5 :
    b5ar_00aba_odBoxOk 2
      ⟨3673, 3705, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_6 :
    b5ar_00aba_odBoxOk 2
      ⟨3705, 3737, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_7 :
    b5ar_00aba_odBoxOk 2
      ⟨3737, 3753, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_8 :
    b5ar_00aba_odBoxOk 2
      ⟨3753, 3769, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_9 :
    b5ar_00aba_odBoxOk 2
      ⟨3769, 3785, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_10 :
    b5ar_00aba_odBoxOk 2
      ⟨3785, 3801, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_11 :
    b5ar_00aba_odBoxOk 2
      ⟨3801, 3817, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_12 :
    b5ar_00aba_odBoxOk 2
      ⟨3817, 3833, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_13 :
    b5ar_00aba_odBoxOk 2
      ⟨3833, 3849, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_14 :
    b5ar_00aba_odBoxOk 2
      ⟨3849, 3865, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_15 :
    b5ar_00aba_odBoxOk 2
      ⟨3865, 3881, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_16 :
    b5ar_00aba_odBoxOk 2
      ⟨3881, 3897, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_17 :
    b5ar_00aba_odBoxOk 2
      ⟨3897, 3913, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_18 :
    b5ar_00aba_odBoxOk 2
      ⟨3913, 3929, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_19 :
    b5ar_00aba_odBoxOk 2
      ⟨3929, 3945, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_20 :
    b5ar_00aba_odBoxOk 2
      ⟨3945, 3961, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_21 :
    b5ar_00aba_odBoxOk 2
      ⟨3961, 3977, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_22 :
    b5ar_00aba_odBoxOk 2
      ⟨3977, 3993, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_23 :
    b5ar_00aba_odBoxOk 2
      ⟨3993, 4009, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_24 :
    b5ar_00aba_odBoxOk 2
      ⟨4009, 4025, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_25 :
    b5ar_00aba_odBoxOk 2
      ⟨4025, 4041, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_26 :
    b5ar_00aba_odBoxOk 2
      ⟨4041, 4057, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_27 :
    b5ar_00aba_odBoxOk 2
      ⟨4057, 4073, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_28 :
    b5ar_00aba_odBoxOk 2
      ⟨4073, 4089, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_29 :
    b5ar_00aba_odBoxOk 2
      ⟨4089, 4105, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_30 :
    b5ar_00aba_odBoxOk 2
      ⟨4105, 4121, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_31 :
    b5ar_00aba_odBoxOk 2
      ⟨4121, 4137, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_32 :
    b5ar_00aba_odBoxOk 2
      ⟨4137, 4153, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_33 :
    b5ar_00aba_odBoxOk 2
      ⟨4153, 4169, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_34 :
    b5ar_00aba_odBoxOk 2
      ⟨4169, 4185, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_35 :
    b5ar_00aba_odBoxOk 2
      ⟨4185, 4201, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_36 :
    b5ar_00aba_odBoxOk 2
      ⟨4201, 4217, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_37 :
    b5ar_00aba_odBoxOk 2
      ⟨4217, 4233, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_38 :
    b5ar_00aba_odBoxOk 2
      ⟨4233, 4249, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_39 :
    b5ar_00aba_odBoxOk 2
      ⟨4249, 4265, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_40 :
    b5ar_00aba_odBoxOk 2
      ⟨4265, 4281, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_41 :
    b5ar_00aba_odBoxOk 2
      ⟨4281, 4297, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_42 :
    b5ar_00aba_odBoxOk 2
      ⟨4297, 4313, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_43 :
    b5ar_00aba_odBoxOk 2
      ⟨4313, 4329, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_44 :
    b5ar_00aba_odBoxOk 2
      ⟨4329, 4345, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_45 :
    b5ar_00aba_odBoxOk 2
      ⟨4345, 4361, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_46 :
    b5ar_00aba_odBoxOk 2
      ⟨4361, 4377, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_47 :
    b5ar_00aba_odBoxOk 2
      ⟨4377, 4393, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_48 :
    b5ar_00aba_odBoxOk 2
      ⟨4393, 4409, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_49 :
    b5ar_00aba_odBoxOk 2
      ⟨4409, 4425, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_50 :
    b5ar_00aba_odBoxOk 2
      ⟨4425, 4441, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_51 :
    b5ar_00aba_odBoxOk 2
      ⟨4441, 4457, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_52 :
    b5ar_00aba_odBoxOk 2
      ⟨4457, 4473, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_53 :
    b5ar_00aba_odBoxOk 2
      ⟨4473, 4489, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_54 :
    b5ar_00aba_odBoxOk 2
      ⟨4489, 4505, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_55 :
    b5ar_00aba_odBoxOk 2
      ⟨4505, 4521, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_56 :
    b5ar_00aba_odBoxOk 2
      ⟨4521, 4537, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_57 :
    b5ar_00aba_odBoxOk 2
      ⟨4537, 4553, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_58 :
    b5ar_00aba_odBoxOk 2
      ⟨4553, 4569, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_59 :
    b5ar_00aba_odBoxOk 2
      ⟨4569, 4585, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_60 :
    b5ar_00aba_odBoxOk 2
      ⟨4585, 4601, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_61 :
    b5ar_00aba_odBoxOk 2
      ⟨4601, 4617, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_62 :
    b5ar_00aba_odBoxOk 2
      ⟨4617, 4633, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_63 :
    b5ar_00aba_odBoxOk 2
      ⟨4633, 4649, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_64 :
    b5ar_00aba_odBoxOk 2
      ⟨4649, 4665, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_65 :
    b5ar_00aba_odBoxOk 2
      ⟨4665, 4681, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_66 :
    b5ar_00aba_odBoxOk 2
      ⟨4681, 4697, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_67 :
    b5ar_00aba_odBoxOk 2
      ⟨4697, 4713, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_68 :
    b5ar_00aba_odBoxOk 2
      ⟨4713, 4729, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_69 :
    b5ar_00aba_odBoxOk 2
      ⟨4729, 4745, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_70 :
    b5ar_00aba_odBoxOk 2
      ⟨4745, 4761, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_71 :
    b5ar_00aba_odBoxOk 2
      ⟨4761, 4777, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_72 :
    b5ar_00aba_odBoxOk 2
      ⟨4777, 4793, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_73 :
    b5ar_00aba_odBoxOk 2
      ⟨4793, 4809, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_74 :
    b5ar_00aba_odBoxOk 2
      ⟨4809, 4825, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_75 :
    b5ar_00aba_odBoxOk 2
      ⟨4825, 4841, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_76 :
    b5ar_00aba_odBoxOk 2
      ⟨4841, 4857, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_77 :
    b5ar_00aba_odBoxOk 2
      ⟨4857, 4873, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_78 :
    b5ar_00aba_odBoxOk 2
      ⟨4873, 4889, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_79 :
    b5ar_00aba_odBoxOk 2
      ⟨4889, 4905, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_80 :
    b5ar_00aba_odBoxOk 2
      ⟨4905, 4921, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_81 :
    b5ar_00aba_odBoxOk 2
      ⟨4921, 4937, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_82 :
    b5ar_00aba_odBoxOk 2
      ⟨4937, 4953, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_83 :
    b5ar_00aba_odBoxOk 2
      ⟨4953, 4969, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_84 :
    b5ar_00aba_odBoxOk 2
      ⟨4969, 4985, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_85 :
    b5ar_00aba_odBoxOk 2
      ⟨4985, 5001, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_86 :
    b5ar_00aba_odBoxOk 2
      ⟨5001, 5017, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_87 :
    b5ar_00aba_odBoxOk 2
      ⟨5017, 5033, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_88 :
    b5ar_00aba_odBoxOk 2
      ⟨5033, 5065, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_89 :
    b5ar_00aba_odBoxOk 2
      ⟨5065, 5097, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_90 :
    b5ar_00aba_odBoxOk 2
      ⟨5097, 5129, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_91 :
    b5ar_00aba_odBoxOk 2
      ⟨5129, 5161, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_92 :
    b5ar_00aba_odBoxOk 2
      ⟨5161, 5193, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_93 :
    b5ar_00aba_odBoxOk 2
      ⟨5193, 5225, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_94 :
    b5ar_00aba_odBoxOk 2
      ⟨5225, 5257, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_95 :
    b5ar_00aba_odBoxOk 2
      ⟨5257, 5289, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_96 :
    b5ar_00aba_odBoxOk 2
      ⟨5289, 5321, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_97 :
    b5ar_00aba_odBoxOk 2
      ⟨5321, 5353, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_98 :
    b5ar_00aba_odBoxOk 2
      ⟨5353, 5385, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_99 :
    b5ar_00aba_odBoxOk 2
      ⟨5385, 5417, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_100 :
    b5ar_00aba_odBoxOk 2
      ⟨5417, 5449, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_101 :
    b5ar_00aba_odBoxOk 2
      ⟨5449, 5481, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_102 :
    b5ar_00aba_odBoxOk 2
      ⟨5481, 5513, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_103 :
    b5ar_00aba_odBoxOk 2
      ⟨5513, 5545, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_104 :
    b5ar_00aba_odBoxOk 2
      ⟨5545, 5577, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_105 :
    b5ar_00aba_odBoxOk 2
      ⟨5577, 5609, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_106 :
    b5ar_00aba_odBoxOk 2
      ⟨5609, 5641, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_107 :
    b5ar_00aba_odBoxOk 2
      ⟨5641, 5673, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_108 :
    b5ar_00aba_odBoxOk 2
      ⟨5673, 5705, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_109 :
    b5ar_00aba_odBoxOk 2
      ⟨5705, 5737, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_110 :
    b5ar_00aba_odBoxOk 2
      ⟨5737, 5769, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_111 :
    b5ar_00aba_odBoxOk 2
      ⟨5769, 5801, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_112 :
    b5ar_00aba_odBoxOk 2
      ⟨5801, 5833, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_113 :
    b5ar_00aba_odBoxOk 2
      ⟨5833, 5865, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_114 :
    b5ar_00aba_odBoxOk 2
      ⟨5865, 5897, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_115 :
    b5ar_00aba_odBoxOk 2
      ⟨5897, 5929, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_116 :
    b5ar_00aba_odBoxOk 2
      ⟨5929, 5961, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_117 :
    b5ar_00aba_odBoxOk 2
      ⟨5961, 5993, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_118 :
    b5ar_00aba_odBoxOk 2
      ⟨5993, 6025, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_119 :
    b5ar_00aba_odBoxOk 2
      ⟨6025, 6057, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_120 :
    b5ar_00aba_odBoxOk 2
      ⟨6057, 6089, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od2_g0_121 :
    b5ar_00aba_odBoxOk 2
      ⟨6089, 6137, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private def b5ar_00aba_od2_g0_boxes_c0 : List OddFastBox :=
  [⟨3449, 3513, 1024, 45, 12, 1, true⟩, ⟨3513, 3577, 1024, 45, 15, 1, true⟩,
   ⟨3577, 3609, 1024, 45, 11, 1, true⟩, ⟨3609, 3641, 1024, 45, 12, 1, false⟩,
   ⟨3641, 3673, 1024, 45, 13, 1, false⟩, ⟨3673, 3705, 1024, 45, 13, 1, false⟩,
   ⟨3705, 3737, 1024, 45, 14, 1, false⟩, ⟨3737, 3753, 1024, 45, 11, 1, false⟩,
   ⟨3753, 3769, 1024, 45, 11, 1, false⟩, ⟨3769, 3785, 1024, 45, 11, 1, false⟩,
   ⟨3785, 3801, 1024, 45, 11, 1, false⟩, ⟨3801, 3817, 1024, 45, 11, 1, false⟩,
   ⟨3817, 3833, 1024, 45, 11, 1, false⟩, ⟨3833, 3849, 1024, 45, 11, 1, false⟩,
   ⟨3849, 3865, 1024, 45, 11, 1, false⟩, ⟨3865, 3881, 1024, 45, 11, 1, false⟩,
   ⟨3881, 3897, 1024, 45, 11, 1, false⟩, ⟨3897, 3913, 1024, 45, 11, 1, false⟩,
   ⟨3913, 3929, 1024, 45, 11, 1, false⟩, ⟨3929, 3945, 1024, 45, 11, 1, false⟩,
   ⟨3945, 3961, 1024, 45, 11, 1, false⟩, ⟨3961, 3977, 1024, 45, 11, 1, false⟩,
   ⟨3977, 3993, 1024, 45, 11, 1, false⟩, ⟨3993, 4009, 1024, 45, 11, 1, false⟩,
   ⟨4009, 4025, 1024, 45, 11, 1, false⟩, ⟨4025, 4041, 1024, 45, 11, 1, false⟩,
   ⟨4041, 4057, 1024, 45, 11, 1, false⟩, ⟨4057, 4073, 1024, 45, 11, 1, false⟩,
   ⟨4073, 4089, 1024, 45, 11, 1, false⟩, ⟨4089, 4105, 1024, 45, 11, 1, false⟩,
   ⟨4105, 4121, 1024, 44, 11, 1, false⟩, ⟨4121, 4137, 1024, 44, 11, 1, false⟩,
   ⟨4137, 4153, 1024, 44, 11, 1, false⟩, ⟨4153, 4169, 1024, 44, 11, 1, false⟩,
   ⟨4169, 4185, 1024, 44, 11, 1, false⟩, ⟨4185, 4201, 1024, 44, 11, 1, false⟩,
   ⟨4201, 4217, 1024, 44, 11, 1, false⟩, ⟨4217, 4233, 1024, 44, 11, 1, false⟩,
   ⟨4233, 4249, 1024, 44, 12, 1, false⟩, ⟨4249, 4265, 1024, 44, 12, 1, false⟩,
   ⟨4265, 4281, 1024, 44, 12, 1, false⟩, ⟨4281, 4297, 1024, 44, 12, 1, false⟩,
   ⟨4297, 4313, 1024, 44, 12, 1, false⟩, ⟨4313, 4329, 1024, 44, 12, 1, false⟩,
   ⟨4329, 4345, 1024, 44, 12, 1, false⟩, ⟨4345, 4361, 1024, 44, 12, 1, false⟩,
   ⟨4361, 4377, 1024, 44, 12, 1, false⟩, ⟨4377, 4393, 1024, 44, 12, 1, false⟩,
   ⟨4393, 4409, 1024, 44, 12, 1, false⟩, ⟨4409, 4425, 1024, 44, 12, 1, false⟩,
   ⟨4425, 4441, 1024, 44, 12, 1, false⟩, ⟨4441, 4457, 1024, 44, 13, 1, false⟩,
   ⟨4457, 4473, 1024, 44, 13, 1, false⟩, ⟨4473, 4489, 1024, 44, 13, 1, false⟩,
   ⟨4489, 4505, 1024, 44, 13, 1, false⟩, ⟨4505, 4521, 1024, 44, 13, 1, false⟩,
   ⟨4521, 4537, 1024, 44, 13, 1, false⟩, ⟨4537, 4553, 1024, 44, 13, 1, false⟩,
   ⟨4553, 4569, 1024, 44, 13, 1, false⟩, ⟨4569, 4585, 1024, 44, 13, 1, false⟩]
private def b5ar_00aba_od2_g0_boxes_c1 : List OddFastBox :=
  [⟨4585, 4601, 1024, 44, 13, 1, false⟩, ⟨4601, 4617, 1024, 44, 13, 1, false⟩,
   ⟨4617, 4633, 1024, 44, 13, 1, false⟩, ⟨4633, 4649, 1024, 44, 13, 1, false⟩,
   ⟨4649, 4665, 1024, 44, 13, 1, false⟩, ⟨4665, 4681, 1024, 44, 13, 1, false⟩,
   ⟨4681, 4697, 1024, 44, 13, 1, false⟩, ⟨4697, 4713, 1024, 44, 13, 1, false⟩,
   ⟨4713, 4729, 1024, 44, 13, 1, false⟩, ⟨4729, 4745, 1024, 44, 13, 1, false⟩,
   ⟨4745, 4761, 1024, 44, 13, 1, false⟩, ⟨4761, 4777, 1024, 44, 13, 1, false⟩,
   ⟨4777, 4793, 1024, 44, 12, 1, false⟩, ⟨4793, 4809, 1024, 44, 12, 1, false⟩,
   ⟨4809, 4825, 1024, 44, 12, 1, false⟩, ⟨4825, 4841, 1024, 44, 12, 1, false⟩,
   ⟨4841, 4857, 1024, 44, 12, 1, false⟩, ⟨4857, 4873, 1024, 44, 11, 1, false⟩,
   ⟨4873, 4889, 1024, 44, 11, 1, false⟩, ⟨4889, 4905, 1024, 44, 11, 1, false⟩,
   ⟨4905, 4921, 1024, 44, 11, 1, false⟩, ⟨4921, 4937, 1024, 44, 11, 1, false⟩,
   ⟨4937, 4953, 1024, 44, 11, 1, false⟩, ⟨4953, 4969, 1024, 44, 11, 1, false⟩,
   ⟨4969, 4985, 1024, 44, 11, 1, false⟩, ⟨4985, 5001, 1024, 44, 11, 1, false⟩,
   ⟨5001, 5017, 1024, 44, 11, 1, false⟩, ⟨5017, 5033, 1024, 44, 11, 1, false⟩,
   ⟨5033, 5065, 1024, 44, 15, 1, false⟩, ⟨5065, 5097, 1024, 44, 13, 1, false⟩,
   ⟨5097, 5129, 1024, 44, 13, 1, false⟩, ⟨5129, 5161, 1024, 43, 12, 1, false⟩,
   ⟨5161, 5193, 1024, 43, 11, 1, false⟩, ⟨5193, 5225, 1024, 43, 11, 1, false⟩,
   ⟨5225, 5257, 1024, 43, 11, 1, false⟩, ⟨5257, 5289, 1024, 43, 11, 1, false⟩,
   ⟨5289, 5321, 1024, 43, 11, 1, false⟩, ⟨5321, 5353, 1024, 43, 11, 1, false⟩,
   ⟨5353, 5385, 1024, 43, 11, 1, false⟩, ⟨5385, 5417, 1024, 43, 11, 1, false⟩,
   ⟨5417, 5449, 1024, 43, 11, 1, false⟩, ⟨5449, 5481, 1024, 43, 11, 1, false⟩,
   ⟨5481, 5513, 1024, 43, 11, 1, false⟩, ⟨5513, 5545, 1024, 43, 11, 1, false⟩,
   ⟨5545, 5577, 1024, 43, 10, 1, false⟩, ⟨5577, 5609, 1024, 43, 10, 1, false⟩,
   ⟨5609, 5641, 1024, 43, 10, 1, false⟩, ⟨5641, 5673, 1024, 43, 10, 1, false⟩,
   ⟨5673, 5705, 1024, 43, 10, 1, false⟩, ⟨5705, 5737, 1024, 43, 10, 1, false⟩,
   ⟨5737, 5769, 1024, 43, 10, 1, false⟩, ⟨5769, 5801, 1024, 43, 10, 1, false⟩,
   ⟨5801, 5833, 1024, 43, 10, 1, false⟩, ⟨5833, 5865, 1024, 43, 10, 1, false⟩,
   ⟨5865, 5897, 1024, 43, 10, 1, false⟩, ⟨5897, 5929, 1024, 43, 10, 1, false⟩,
   ⟨5929, 5961, 1024, 43, 9, 1, false⟩, ⟨5961, 5993, 1024, 43, 9, 1, false⟩,
   ⟨5993, 6025, 1024, 43, 9, 1, false⟩, ⟨6025, 6057, 1024, 43, 9, 1, false⟩]
private def b5ar_00aba_od2_g0_boxes_c2 : List OddFastBox :=
  [⟨6057, 6089, 1024, 43, 9, 1, false⟩, ⟨6089, 6137, 1024, 43, 12, 1, false⟩]
private def b5ar_00aba_od2_g0_boxes : List OddFastBox :=
  b5ar_00aba_od2_g0_boxes_c0 ++ b5ar_00aba_od2_g0_boxes_c1 ++ b5ar_00aba_od2_g0_boxes_c2
private theorem b5ar_00aba_od2_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_00aba_pPos b5ar_00aba_pNeg b5ar_00aba_pPosCol b5ar_00aba_pNegCol
      124332 124416 330000 330085 240000 2 48 1 6137 1024
      4585 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_00aba_pPos b5ar_00aba_pNeg b5ar_00aba_pPosCol b5ar_00aba_pNegCol
      124332 124416 330000 330085 240000 2 48 1 6137 1024
      3449 1024 (b5ar_00aba_od2_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_59 <|
  hr
private theorem b5ar_00aba_od2_g0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_00aba_pPos b5ar_00aba_pNeg b5ar_00aba_pPosCol b5ar_00aba_pNegCol
      124332 124416 330000 330085 240000 2 48 1 6137 1024
      6057 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_00aba_pPos b5ar_00aba_pNeg b5ar_00aba_pPosCol b5ar_00aba_pNegCol
      124332 124416 330000 330085 240000 2 48 1 6137 1024
      4585 1024 (b5ar_00aba_od2_g0_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_83 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_84 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_85 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_86 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_87 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_88 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_89 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_90 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_91 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_92 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_93 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_94 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_95 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_96 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_97 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_98 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_99 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_100 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_101 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_102 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_103 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_104 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_105 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_106 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_107 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_108 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_109 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_110 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_111 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_112 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_113 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_114 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_115 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_116 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_117 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_118 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_119 <|
  hr
private theorem b5ar_00aba_od2_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_00aba_pPos b5ar_00aba_pNeg b5ar_00aba_pPosCol b5ar_00aba_pNegCol
      124332 124416 330000 330085 240000 2 48 1 6137 1024
      6057 1024 b5ar_00aba_od2_g0_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_120 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od2_g0_121 <|
  checkOddSegFast_nil (by decide)
private theorem b5ar_00aba_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_00aba_pPos b5ar_00aba_pNeg b5ar_00aba_pPosCol b5ar_00aba_pNegCol
      124332 124416 330000 330085 240000 2 48 1 6137 1024
      3449 1024 b5ar_00aba_od2_g0_boxes = true :=
  b5ar_00aba_od2_g0_ok_s0 <|
  b5ar_00aba_od2_g0_ok_s1 <|
  b5ar_00aba_od2_g0_ok_last

private theorem b5ar_00aba_od2_g0 :
    OnRect 124332 124416 330000 330085 240000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5ar_00aba_alpha 48 1 2
        3449 1024 6137 1024) :=
  b5ar_00aba_gOddSeg 2 3449 1024 (by decide) 6137 1024 (by decide)
    b5ar_00aba_od2_g0_boxes rfl b5ar_00aba_od2_g0_ok

private theorem b5ar_00aba_od3_g0_0 :
    b5ar_00aba_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_1 :
    b5ar_00aba_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_2 :
    b5ar_00aba_odBoxOk 3
      ⟨130, 131, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_3 :
    b5ar_00aba_odBoxOk 3
      ⟨131, 132, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_4 :
    b5ar_00aba_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_5 :
    b5ar_00aba_odBoxOk 3
      ⟨133, 134, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_6 :
    b5ar_00aba_odBoxOk 3
      ⟨134, 135, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_7 :
    b5ar_00aba_odBoxOk 3
      ⟨135, 136, 32, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_8 :
    b5ar_00aba_odBoxOk 3
      ⟨272, 273, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_9 :
    b5ar_00aba_odBoxOk 3
      ⟨273, 274, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_10 :
    b5ar_00aba_odBoxOk 3
      ⟨274, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_11 :
    b5ar_00aba_odBoxOk 3
      ⟨275, 276, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_12 :
    b5ar_00aba_odBoxOk 3
      ⟨276, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_13 :
    b5ar_00aba_odBoxOk 3
      ⟨277, 278, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_14 :
    b5ar_00aba_odBoxOk 3
      ⟨278, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_15 :
    b5ar_00aba_odBoxOk 3
      ⟨279, 280, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_16 :
    b5ar_00aba_odBoxOk 3
      ⟨280, 281, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_17 :
    b5ar_00aba_odBoxOk 3
      ⟨562, 563, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_18 :
    b5ar_00aba_odBoxOk 3
      ⟨563, 564, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_19 :
    b5ar_00aba_odBoxOk 3
      ⟨564, 565, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_20 :
    b5ar_00aba_odBoxOk 3
      ⟨565, 566, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_21 :
    b5ar_00aba_odBoxOk 3
      ⟨566, 567, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_22 :
    b5ar_00aba_odBoxOk 3
      ⟨567, 568, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_23 :
    b5ar_00aba_odBoxOk 3
      ⟨568, 569, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_24 :
    b5ar_00aba_odBoxOk 3
      ⟨569, 570, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_25 :
    b5ar_00aba_odBoxOk 3
      ⟨570, 571, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_26 :
    b5ar_00aba_odBoxOk 3
      ⟨571, 572, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_27 :
    b5ar_00aba_odBoxOk 3
      ⟨572, 573, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_28 :
    b5ar_00aba_odBoxOk 3
      ⟨573, 574, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_29 :
    b5ar_00aba_odBoxOk 3
      ⟨574, 575, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_30 :
    b5ar_00aba_odBoxOk 3
      ⟨575, 576, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_31 :
    b5ar_00aba_odBoxOk 3
      ⟨576, 577, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_32 :
    b5ar_00aba_odBoxOk 3
      ⟨577, 578, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_33 :
    b5ar_00aba_odBoxOk 3
      ⟨578, 579, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_34 :
    b5ar_00aba_odBoxOk 3
      ⟨579, 580, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_35 :
    b5ar_00aba_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_36 :
    b5ar_00aba_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_37 :
    b5ar_00aba_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_38 :
    b5ar_00aba_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_39 :
    b5ar_00aba_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_40 :
    b5ar_00aba_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_41 :
    b5ar_00aba_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_42 :
    b5ar_00aba_odBoxOk 3
      ⟨587, 588, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_43 :
    b5ar_00aba_odBoxOk 3
      ⟨588, 589, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_44 :
    b5ar_00aba_odBoxOk 3
      ⟨589, 590, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_45 :
    b5ar_00aba_odBoxOk 3
      ⟨590, 591, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_46 :
    b5ar_00aba_odBoxOk 3
      ⟨591, 592, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_47 :
    b5ar_00aba_odBoxOk 3
      ⟨296, 297, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_48 :
    b5ar_00aba_odBoxOk 3
      ⟨297, 298, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_49 :
    b5ar_00aba_odBoxOk 3
      ⟨298, 299, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_50 :
    b5ar_00aba_odBoxOk 3
      ⟨299, 300, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_51 :
    b5ar_00aba_odBoxOk 3
      ⟨300, 301, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_52 :
    b5ar_00aba_odBoxOk 3
      ⟨301, 302, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_53 :
    b5ar_00aba_odBoxOk 3
      ⟨302, 303, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_54 :
    b5ar_00aba_odBoxOk 3
      ⟨303, 304, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_55 :
    b5ar_00aba_odBoxOk 3
      ⟨304, 305, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_56 :
    b5ar_00aba_odBoxOk 3
      ⟨305, 306, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_57 :
    b5ar_00aba_odBoxOk 3
      ⟨306, 307, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_58 :
    b5ar_00aba_odBoxOk 3
      ⟨307, 308, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_59 :
    b5ar_00aba_odBoxOk 3
      ⟨308, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_60 :
    b5ar_00aba_odBoxOk 3
      ⟨309, 310, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_61 :
    b5ar_00aba_odBoxOk 3
      ⟨310, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_62 :
    b5ar_00aba_odBoxOk 3
      ⟨311, 312, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_63 :
    b5ar_00aba_odBoxOk 3
      ⟨312, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_64 :
    b5ar_00aba_odBoxOk 3
      ⟨313, 314, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_65 :
    b5ar_00aba_odBoxOk 3
      ⟨314, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_66 :
    b5ar_00aba_odBoxOk 3
      ⟨315, 316, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_67 :
    b5ar_00aba_odBoxOk 3
      ⟨316, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_68 :
    b5ar_00aba_odBoxOk 3
      ⟨317, 318, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_69 :
    b5ar_00aba_odBoxOk 3
      ⟨318, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_70 :
    b5ar_00aba_odBoxOk 3
      ⟨319, 320, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_71 :
    b5ar_00aba_odBoxOk 3
      ⟨160, 161, 32, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_72 :
    b5ar_00aba_odBoxOk 3
      ⟨161, 162, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_73 :
    b5ar_00aba_odBoxOk 3
      ⟨162, 163, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_74 :
    b5ar_00aba_odBoxOk 3
      ⟨163, 164, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_75 :
    b5ar_00aba_odBoxOk 3
      ⟨164, 165, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_76 :
    b5ar_00aba_odBoxOk 3
      ⟨165, 166, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_77 :
    b5ar_00aba_odBoxOk 3
      ⟨166, 167, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_78 :
    b5ar_00aba_odBoxOk 3
      ⟨167, 168, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_79 :
    b5ar_00aba_odBoxOk 3
      ⟨168, 169, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_80 :
    b5ar_00aba_odBoxOk 3
      ⟨169, 170, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_81 :
    b5ar_00aba_odBoxOk 3
      ⟨170, 171, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_82 :
    b5ar_00aba_odBoxOk 3
      ⟨171, 172, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_83 :
    b5ar_00aba_odBoxOk 3
      ⟨86, 87, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od3_g0_84 :
    b5ar_00aba_odBoxOk 3
      ⟨174, 175, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private def b5ar_00aba_od3_g0_boxes_c0 : List OddFastBox :=
  [⟨128, 129, 32, 44, 14, 1, true⟩, ⟨129, 130, 32, 44, 13, 1, true⟩,
   ⟨130, 131, 32, 44, 13, 1, true⟩, ⟨131, 132, 32, 44, 13, 1, true⟩,
   ⟨132, 133, 32, 44, 13, 1, true⟩, ⟨133, 134, 32, 44, 14, 1, true⟩,
   ⟨134, 135, 32, 44, 14, 1, true⟩, ⟨135, 136, 32, 44, 16, 4, true⟩,
   ⟨272, 273, 64, 44, 12, 1, true⟩, ⟨273, 274, 64, 44, 13, 1, true⟩,
   ⟨274, 275, 64, 44, 13, 1, true⟩, ⟨275, 276, 64, 44, 13, 1, true⟩,
   ⟨276, 277, 64, 44, 13, 1, true⟩, ⟨277, 278, 64, 44, 14, 1, true⟩,
   ⟨278, 279, 64, 44, 14, 1, true⟩, ⟨279, 280, 64, 44, 15, 1, true⟩,
   ⟨280, 281, 64, 44, 16, 1, true⟩, ⟨562, 563, 128, 44, 14, 1, true⟩,
   ⟨563, 564, 128, 44, 14, 1, true⟩, ⟨564, 565, 128, 44, 14, 1, true⟩,
   ⟨565, 566, 128, 44, 14, 1, true⟩, ⟨566, 567, 128, 44, 14, 1, true⟩,
   ⟨567, 568, 128, 44, 14, 1, true⟩, ⟨568, 569, 128, 44, 14, 1, true⟩,
   ⟨569, 570, 128, 44, 15, 1, true⟩, ⟨570, 571, 128, 44, 15, 1, true⟩,
   ⟨571, 572, 128, 44, 15, 1, true⟩, ⟨572, 573, 128, 44, 15, 1, true⟩,
   ⟨573, 574, 128, 44, 15, 1, true⟩, ⟨574, 575, 128, 44, 14, 1, true⟩,
   ⟨575, 576, 128, 44, 14, 1, true⟩, ⟨576, 577, 128, 44, 15, 1, false⟩,
   ⟨577, 578, 128, 44, 15, 1, false⟩, ⟨578, 579, 128, 44, 15, 1, false⟩,
   ⟨579, 580, 128, 44, 15, 1, false⟩, ⟨580, 581, 128, 44, 14, 1, false⟩,
   ⟨581, 582, 128, 44, 14, 1, false⟩, ⟨582, 583, 128, 44, 14, 1, false⟩,
   ⟨583, 584, 128, 44, 14, 1, false⟩, ⟨584, 585, 128, 44, 14, 1, false⟩,
   ⟨585, 586, 128, 44, 14, 1, false⟩, ⟨586, 587, 128, 44, 14, 1, false⟩,
   ⟨587, 588, 128, 44, 13, 1, false⟩, ⟨588, 589, 128, 44, 13, 1, false⟩,
   ⟨589, 590, 128, 44, 13, 1, false⟩, ⟨590, 591, 128, 44, 13, 1, false⟩,
   ⟨591, 592, 128, 44, 13, 1, false⟩, ⟨296, 297, 64, 44, 16, 1, false⟩,
   ⟨297, 298, 64, 44, 15, 1, false⟩, ⟨298, 299, 64, 44, 14, 1, false⟩,
   ⟨299, 300, 64, 44, 14, 1, false⟩, ⟨300, 301, 64, 44, 14, 1, false⟩,
   ⟨301, 302, 64, 44, 13, 1, false⟩, ⟨302, 303, 64, 44, 13, 1, false⟩,
   ⟨303, 304, 64, 44, 13, 1, false⟩, ⟨304, 305, 64, 44, 13, 1, false⟩,
   ⟨305, 306, 64, 44, 13, 1, false⟩, ⟨306, 307, 64, 44, 13, 1, false⟩,
   ⟨307, 308, 64, 44, 12, 1, false⟩, ⟨308, 309, 64, 44, 12, 1, false⟩]
private def b5ar_00aba_od3_g0_boxes_c1 : List OddFastBox :=
  [⟨309, 310, 64, 44, 12, 1, false⟩, ⟨310, 311, 64, 44, 12, 1, false⟩,
   ⟨311, 312, 64, 44, 12, 1, false⟩, ⟨312, 313, 64, 44, 12, 1, false⟩,
   ⟨313, 314, 64, 44, 12, 1, false⟩, ⟨314, 315, 64, 44, 12, 1, false⟩,
   ⟨315, 316, 64, 44, 12, 1, false⟩, ⟨316, 317, 64, 44, 12, 1, false⟩,
   ⟨317, 318, 64, 44, 12, 1, false⟩, ⟨318, 319, 64, 44, 12, 1, false⟩,
   ⟨319, 320, 64, 44, 12, 1, false⟩, ⟨160, 161, 32, 43, 15, 1, false⟩,
   ⟨161, 162, 32, 43, 13, 1, false⟩, ⟨162, 163, 32, 43, 12, 1, false⟩,
   ⟨163, 164, 32, 43, 12, 1, false⟩, ⟨164, 165, 32, 43, 12, 1, false⟩,
   ⟨165, 166, 32, 43, 12, 1, false⟩, ⟨166, 167, 32, 43, 11, 1, false⟩,
   ⟨167, 168, 32, 43, 11, 1, false⟩, ⟨168, 169, 32, 43, 10, 1, false⟩,
   ⟨169, 170, 32, 43, 10, 1, false⟩, ⟨170, 171, 32, 43, 10, 1, false⟩,
   ⟨171, 172, 32, 43, 10, 1, false⟩, ⟨86, 87, 16, 43, 13, 1, false⟩,
   ⟨174, 175, 32, 43, 10, 1, false⟩]
private def b5ar_00aba_od3_g0_boxes : List OddFastBox :=
  b5ar_00aba_od3_g0_boxes_c0 ++ b5ar_00aba_od3_g0_boxes_c1
private theorem b5ar_00aba_od3_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_00aba_pPos b5ar_00aba_pNeg b5ar_00aba_pPosCol b5ar_00aba_pNegCol
      124332 124416 330000 330085 240000 3 48 1 175 32
      309 64 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_00aba_pPos b5ar_00aba_pNeg b5ar_00aba_pPosCol b5ar_00aba_pNegCol
      124332 124416 330000 330085 240000 3 48 1 175 32
      128 32 (b5ar_00aba_od3_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_59 <|
  hr
private theorem b5ar_00aba_od3_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_00aba_pPos b5ar_00aba_pNeg b5ar_00aba_pPosCol b5ar_00aba_pNegCol
      124332 124416 330000 330085 240000 3 48 1 175 32
      309 64 b5ar_00aba_od3_g0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_83 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od3_g0_84 <|
  checkOddSegFast_nil (by decide)
private theorem b5ar_00aba_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_00aba_pPos b5ar_00aba_pNeg b5ar_00aba_pPosCol b5ar_00aba_pNegCol
      124332 124416 330000 330085 240000 3 48 1 175 32
      128 32 b5ar_00aba_od3_g0_boxes = true :=
  b5ar_00aba_od3_g0_ok_s0 <|
  b5ar_00aba_od3_g0_ok_last

private theorem b5ar_00aba_od3_g0 :
    OnRect 124332 124416 330000 330085 240000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5ar_00aba_alpha 48 1 3
        128 32 175 32) :=
  b5ar_00aba_gOddSeg 3 128 32 (by decide) 175 32 (by decide)
    b5ar_00aba_od3_g0_boxes rfl b5ar_00aba_od3_g0_ok

private theorem b5ar_00aba_od4_g0_0 :
    b5ar_00aba_odBoxOk 4
      ⟨3047, 3059, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_g0_1 :
    b5ar_00aba_odBoxOk 4
      ⟨3059, 3071, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_g0_2 :
    b5ar_00aba_odBoxOk 4
      ⟨3071, 3083, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_g0_3 :
    b5ar_00aba_odBoxOk 4
      ⟨3083, 3095, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_g0_4 :
    b5ar_00aba_odBoxOk 4
      ⟨3095, 3101, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_g0_5 :
    b5ar_00aba_odBoxOk 4
      ⟨3101, 3107, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_g0_6 :
    b5ar_00aba_odBoxOk 4
      ⟨3107, 3113, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_g0_7 :
    b5ar_00aba_odBoxOk 4
      ⟨3113, 3119, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_g0_8 :
    b5ar_00aba_odBoxOk 4
      ⟨3119, 3125, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_g0_9 :
    b5ar_00aba_odBoxOk 4
      ⟨3125, 3128, 512, 48, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_g0_10 :
    b5ar_00aba_odBoxOk 4
      ⟨3128, 3131, 512, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_g0_11 :
    b5ar_00aba_odBoxOk 4
      ⟨3131, 3134, 512, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_g0_12 :
    b5ar_00aba_odBoxOk 4
      ⟨3134, 3137, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_g0_13 :
    b5ar_00aba_odBoxOk 4
      ⟨6274, 6277, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_g0_14 :
    b5ar_00aba_odBoxOk 4
      ⟨6277, 6280, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_g0_15 :
    b5ar_00aba_odBoxOk 4
      ⟨6280, 6283, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_g0_16 :
    b5ar_00aba_odBoxOk 4
      ⟨6283, 6286, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_g0_17 :
    b5ar_00aba_odBoxOk 4
      ⟨6286, 6289, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_g0_18 :
    b5ar_00aba_odBoxOk 4
      ⟨6289, 6292, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_g0_19 :
    b5ar_00aba_odBoxOk 4
      ⟨3146, 3149, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_g0_20 :
    b5ar_00aba_odBoxOk 4
      ⟨3149, 3152, 512, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_g0_21 :
    b5ar_00aba_odBoxOk 4
      ⟨3152, 3155, 512, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_g0_22 :
    b5ar_00aba_odBoxOk 4
      ⟨3155, 3161, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_g0_23 :
    b5ar_00aba_odBoxOk 4
      ⟨3161, 3167, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_g0_24 :
    b5ar_00aba_odBoxOk 4
      ⟨3167, 3173, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_g0_25 :
    b5ar_00aba_odBoxOk 4
      ⟨3173, 3179, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_g0_26 :
    b5ar_00aba_odBoxOk 4
      ⟨3179, 3185, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_g0_27 :
    b5ar_00aba_odBoxOk 4
      ⟨3185, 3197, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_g0_28 :
    b5ar_00aba_odBoxOk 4
      ⟨3197, 3209, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_g0_29 :
    b5ar_00aba_odBoxOk 4
      ⟨3209, 3221, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od4_g0_30 :
    b5ar_00aba_odBoxOk 4
      ⟨3221, 3239, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def b5ar_00aba_od4_g0_boxes : List OddFastBox :=
  [⟨3047, 3059, 512, 43, 10, 1, false⟩, ⟨3059, 3071, 512, 43, 11, 1, false⟩,
   ⟨3071, 3083, 512, 43, 11, 1, false⟩, ⟨3083, 3095, 512, 42, 12, 1, false⟩,
   ⟨3095, 3101, 512, 42, 11, 1, false⟩, ⟨3101, 3107, 512, 42, 11, 1, false⟩,
   ⟨3107, 3113, 512, 42, 11, 1, false⟩, ⟨3113, 3119, 512, 42, 12, 1, false⟩,
   ⟨3119, 3125, 512, 42, 13, 1, false⟩, ⟨3125, 3128, 512, 48, 12, 1, false⟩,
   ⟨3128, 3131, 512, 48, 13, 1, false⟩, ⟨3131, 3134, 512, 48, 13, 1, false⟩,
   ⟨3134, 3137, 512, 48, 16, 1, false⟩, ⟨6274, 6277, 1024, 48, 14, 1, false⟩,
   ⟨6277, 6280, 1024, 48, 15, 1, false⟩, ⟨6280, 6283, 1024, 48, 16, 1, false⟩,
   ⟨6283, 6286, 1024, 48, 16, 1, false⟩, ⟨6286, 6289, 1024, 48, 15, 1, false⟩,
   ⟨6289, 6292, 1024, 48, 14, 1, false⟩, ⟨3146, 3149, 512, 48, 16, 1, false⟩,
   ⟨3149, 3152, 512, 48, 13, 1, false⟩, ⟨3152, 3155, 512, 48, 13, 1, false⟩,
   ⟨3155, 3161, 512, 42, 15, 1, false⟩, ⟨3161, 3167, 512, 42, 13, 1, false⟩,
   ⟨3167, 3173, 512, 42, 12, 1, false⟩, ⟨3173, 3179, 512, 42, 11, 1, false⟩,
   ⟨3179, 3185, 512, 42, 11, 1, false⟩, ⟨3185, 3197, 512, 42, 13, 1, false⟩,
   ⟨3197, 3209, 512, 42, 11, 1, false⟩, ⟨3209, 3221, 512, 42, 11, 1, false⟩,
   ⟨3221, 3239, 512, 42, 12, 1, false⟩]
private theorem b5ar_00aba_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_00aba_pPos b5ar_00aba_pNeg b5ar_00aba_pPosCol b5ar_00aba_pNegCol
      124332 124416 330000 330085 240000 4 48 1 3239 512 3047 512 b5ar_00aba_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od4_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od4_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od4_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od4_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od4_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od4_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od4_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od4_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od4_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od4_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od4_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od4_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od4_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od4_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od4_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od4_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od4_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od4_g0_30 <|
  checkOddSegFast_nil (by decide)

private theorem b5ar_00aba_od4_g0 :
    OnRect 124332 124416 330000 330085 240000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5ar_00aba_alpha 48 1 4
        3047 512 3239 512) :=
  b5ar_00aba_gOddSeg 4 3047 512 (by decide) 3239 512 (by decide)
    b5ar_00aba_od4_g0_boxes rfl b5ar_00aba_od4_g0_ok

private theorem b5ar_00aba_od5_g0_0 :
    b5ar_00aba_odBoxOk 5
      ⟨199, 200, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_1 :
    b5ar_00aba_odBoxOk 5
      ⟨400, 401, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_2 :
    b5ar_00aba_odBoxOk 5
      ⟨401, 402, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_3 :
    b5ar_00aba_odBoxOk 5
      ⟨402, 403, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_4 :
    b5ar_00aba_odBoxOk 5
      ⟨403, 404, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_5 :
    b5ar_00aba_odBoxOk 5
      ⟨404, 405, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_6 :
    b5ar_00aba_odBoxOk 5
      ⟨405, 406, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_7 :
    b5ar_00aba_odBoxOk 5
      ⟨812, 813, 128, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_8 :
    b5ar_00aba_odBoxOk 5
      ⟨813, 814, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_9 :
    b5ar_00aba_odBoxOk 5
      ⟨814, 815, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_10 :
    b5ar_00aba_odBoxOk 5
      ⟨815, 816, 128, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_11 :
    b5ar_00aba_odBoxOk 5
      ⟨408, 409, 64, 42, 17, 4, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_12 :
    b5ar_00aba_odBoxOk 5
      ⟨409, 410, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_13 :
    b5ar_00aba_odBoxOk 5
      ⟨410, 411, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_14 :
    b5ar_00aba_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_15 :
    b5ar_00aba_odBoxOk 5
      ⟨412, 413, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_16 :
    b5ar_00aba_odBoxOk 5
      ⟨413, 414, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_17 :
    b5ar_00aba_odBoxOk 5
      ⟨414, 415, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_18 :
    b5ar_00aba_odBoxOk 5
      ⟨415, 416, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_19 :
    b5ar_00aba_odBoxOk 5
      ⟨416, 417, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_20 :
    b5ar_00aba_odBoxOk 5
      ⟨417, 418, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_21 :
    b5ar_00aba_odBoxOk 5
      ⟨418, 419, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_22 :
    b5ar_00aba_odBoxOk 5
      ⟨419, 420, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_23 :
    b5ar_00aba_odBoxOk 5
      ⟨210, 211, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_24 :
    b5ar_00aba_odBoxOk 5
      ⟨211, 212, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_25 :
    b5ar_00aba_odBoxOk 5
      ⟨212, 213, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_26 :
    b5ar_00aba_odBoxOk 5
      ⟨213, 214, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_27 :
    b5ar_00aba_odBoxOk 5
      ⟨214, 215, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_28 :
    b5ar_00aba_odBoxOk 5
      ⟨215, 216, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_29 :
    b5ar_00aba_odBoxOk 5
      ⟨216, 217, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_30 :
    b5ar_00aba_odBoxOk 5
      ⟨217, 218, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_31 :
    b5ar_00aba_odBoxOk 5
      ⟨218, 219, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_32 :
    b5ar_00aba_odBoxOk 5
      ⟨219, 220, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_33 :
    b5ar_00aba_odBoxOk 5
      ⟨220, 221, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_34 :
    b5ar_00aba_odBoxOk 5
      ⟨221, 222, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_35 :
    b5ar_00aba_odBoxOk 5
      ⟨444, 445, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_36 :
    b5ar_00aba_odBoxOk 5
      ⟨445, 446, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_37 :
    b5ar_00aba_odBoxOk 5
      ⟨446, 447, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_38 :
    b5ar_00aba_odBoxOk 5
      ⟨447, 448, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_39 :
    b5ar_00aba_odBoxOk 5
      ⟨448, 449, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_40 :
    b5ar_00aba_odBoxOk 5
      ⟨449, 450, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_41 :
    b5ar_00aba_odBoxOk 5
      ⟨450, 451, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_42 :
    b5ar_00aba_odBoxOk 5
      ⟨451, 452, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_43 :
    b5ar_00aba_odBoxOk 5
      ⟨452, 453, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_44 :
    b5ar_00aba_odBoxOk 5
      ⟨453, 454, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_45 :
    b5ar_00aba_odBoxOk 5
      ⟨454, 455, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_46 :
    b5ar_00aba_odBoxOk 5
      ⟨455, 456, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_47 :
    b5ar_00aba_odBoxOk 5
      ⟨456, 457, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_48 :
    b5ar_00aba_odBoxOk 5
      ⟨457, 458, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_49 :
    b5ar_00aba_odBoxOk 5
      ⟨458, 459, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_50 :
    b5ar_00aba_odBoxOk 5
      ⟨459, 460, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_51 :
    b5ar_00aba_odBoxOk 5
      ⟨460, 461, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_52 :
    b5ar_00aba_odBoxOk 5
      ⟨461, 462, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_53 :
    b5ar_00aba_odBoxOk 5
      ⟨231, 232, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_54 :
    b5ar_00aba_odBoxOk 5
      ⟨232, 233, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_55 :
    b5ar_00aba_odBoxOk 5
      ⟨233, 234, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_56 :
    b5ar_00aba_odBoxOk 5
      ⟨234, 235, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od5_g0_57 :
    b5ar_00aba_odBoxOk 5
      ⟨470, 473, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private def b5ar_00aba_od5_g0_boxes : List OddFastBox :=
  [⟨199, 200, 32, 42, 12, 1, true⟩, ⟨400, 401, 64, 42, 11, 1, true⟩,
   ⟨401, 402, 64, 42, 11, 1, true⟩, ⟨402, 403, 64, 42, 12, 1, true⟩,
   ⟨403, 404, 64, 42, 12, 1, true⟩, ⟨404, 405, 64, 42, 13, 1, true⟩,
   ⟨405, 406, 64, 42, 14, 1, true⟩, ⟨812, 813, 128, 42, 12, 1, true⟩,
   ⟨813, 814, 128, 42, 13, 1, true⟩, ⟨814, 815, 128, 42, 13, 1, true⟩,
   ⟨815, 816, 128, 42, 12, 1, true⟩, ⟨408, 409, 64, 42, 17, 4, true⟩,
   ⟨409, 410, 64, 42, 14, 1, true⟩, ⟨410, 411, 64, 42, 13, 1, true⟩,
   ⟨411, 412, 64, 42, 12, 1, true⟩, ⟨412, 413, 64, 42, 12, 1, true⟩,
   ⟨413, 414, 64, 42, 12, 1, true⟩, ⟨414, 415, 64, 42, 12, 1, true⟩,
   ⟨415, 416, 64, 42, 11, 1, true⟩, ⟨416, 417, 64, 42, 12, 1, false⟩,
   ⟨417, 418, 64, 42, 11, 1, false⟩, ⟨418, 419, 64, 42, 11, 1, false⟩,
   ⟨419, 420, 64, 42, 11, 1, false⟩, ⟨210, 211, 32, 42, 14, 1, false⟩,
   ⟨211, 212, 32, 42, 12, 1, false⟩, ⟨212, 213, 32, 42, 12, 1, false⟩,
   ⟨213, 214, 32, 42, 12, 1, false⟩, ⟨214, 215, 32, 42, 12, 1, false⟩,
   ⟨215, 216, 32, 42, 12, 1, false⟩, ⟨216, 217, 32, 42, 12, 1, false⟩,
   ⟨217, 218, 32, 42, 12, 1, false⟩, ⟨218, 219, 32, 42, 12, 1, false⟩,
   ⟨219, 220, 32, 42, 12, 1, false⟩, ⟨220, 221, 32, 42, 12, 1, false⟩,
   ⟨221, 222, 32, 42, 14, 1, false⟩, ⟨444, 445, 64, 42, 11, 1, false⟩,
   ⟨445, 446, 64, 42, 11, 1, false⟩, ⟨446, 447, 64, 42, 11, 1, false⟩,
   ⟨447, 448, 64, 42, 11, 1, false⟩, ⟨448, 449, 64, 41, 11, 1, false⟩,
   ⟨449, 450, 64, 41, 11, 1, false⟩, ⟨450, 451, 64, 41, 12, 1, false⟩,
   ⟨451, 452, 64, 41, 12, 1, false⟩, ⟨452, 453, 64, 41, 12, 1, false⟩,
   ⟨453, 454, 64, 41, 12, 1, false⟩, ⟨454, 455, 64, 41, 12, 1, false⟩,
   ⟨455, 456, 64, 41, 12, 1, false⟩, ⟨456, 457, 64, 41, 12, 1, false⟩,
   ⟨457, 458, 64, 41, 12, 1, false⟩, ⟨458, 459, 64, 41, 11, 1, false⟩,
   ⟨459, 460, 64, 41, 11, 1, false⟩, ⟨460, 461, 64, 41, 11, 1, false⟩,
   ⟨461, 462, 64, 41, 11, 1, false⟩, ⟨231, 232, 32, 41, 13, 1, false⟩,
   ⟨232, 233, 32, 41, 12, 1, false⟩, ⟨233, 234, 32, 41, 11, 1, false⟩,
   ⟨234, 235, 32, 41, 10, 1, false⟩, ⟨470, 473, 64, 41, 12, 1, false⟩]
private theorem b5ar_00aba_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_00aba_pPos b5ar_00aba_pNeg b5ar_00aba_pPosCol b5ar_00aba_pNegCol
      124332 124416 330000 330085 240000 5 48 1 473 64 199 32 b5ar_00aba_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od5_g0_57 <|
  checkOddSegFast_nil (by decide)

private theorem b5ar_00aba_od5_g0 :
    OnRect 124332 124416 330000 330085 240000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5ar_00aba_alpha 48 1 5
        199 32 473 64) :=
  b5ar_00aba_gOddSeg 5 199 32 (by decide) 473 64 (by decide)
    b5ar_00aba_od5_g0_boxes rfl b5ar_00aba_od5_g0_ok

private theorem b5ar_00aba_od6_g0_0 :
    b5ar_00aba_odBoxOk 6
      ⟨7685, 7704, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od6_g0_1 :
    b5ar_00aba_odBoxOk 6
      ⟨7704, 7723, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od6_g0_2 :
    b5ar_00aba_odBoxOk 6
      ⟨7723, 7742, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od6_g0_3 :
    b5ar_00aba_odBoxOk 6
      ⟨7742, 7761, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od6_g0_4 :
    b5ar_00aba_odBoxOk 6
      ⟨7761, 7780, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od6_g0_5 :
    b5ar_00aba_odBoxOk 6
      ⟨7780, 7799, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od6_g0_6 :
    b5ar_00aba_odBoxOk 6
      ⟨7799, 7818, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od6_g0_7 :
    b5ar_00aba_odBoxOk 6
      ⟨15636, 15655, 2048, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od6_g0_8 :
    b5ar_00aba_odBoxOk 6
      ⟨15655, 15674, 2048, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od6_g0_9 :
    b5ar_00aba_odBoxOk 6
      ⟨15674, 15693, 2048, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od6_g0_10 :
    b5ar_00aba_odBoxOk 6
      ⟨15693, 15731, 2048, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od6_g0_11 :
    b5ar_00aba_odBoxOk 6
      ⟨15731, 15769, 2048, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od6_g0_12 :
    b5ar_00aba_odBoxOk 6
      ⟨15769, 15807, 2048, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od6_g0_13 :
    b5ar_00aba_odBoxOk 6
      ⟨15807, 15845, 2048, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od6_g0_14 :
    b5ar_00aba_odBoxOk 6
      ⟨15845, 15883, 2048, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od6_g0_15 :
    b5ar_00aba_odBoxOk 6
      ⟨15883, 15921, 2048, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od6_g0_16 :
    b5ar_00aba_odBoxOk 6
      ⟨15921, 15978, 2048, 41, 11, 1, false⟩ = true := by
  decide +kernel
private def b5ar_00aba_od6_g0_boxes : List OddFastBox :=
  [⟨7685, 7704, 1024, 41, 10, 1, false⟩, ⟨7704, 7723, 1024, 41, 11, 1, false⟩,
   ⟨7723, 7742, 1024, 41, 11, 1, false⟩, ⟨7742, 7761, 1024, 41, 11, 1, false⟩,
   ⟨7761, 7780, 1024, 41, 12, 1, false⟩, ⟨7780, 7799, 1024, 41, 13, 1, false⟩,
   ⟨7799, 7818, 1024, 41, 14, 1, false⟩, ⟨15636, 15655, 2048, 41, 11, 1, false⟩,
   ⟨15655, 15674, 2048, 41, 11, 1, false⟩, ⟨15674, 15693, 2048, 41, 11, 1, false⟩,
   ⟨15693, 15731, 2048, 41, 15, 1, false⟩, ⟨15731, 15769, 2048, 41, 13, 1, false⟩,
   ⟨15769, 15807, 2048, 41, 12, 1, false⟩, ⟨15807, 15845, 2048, 41, 11, 1, false⟩,
   ⟨15845, 15883, 2048, 41, 11, 1, false⟩, ⟨15883, 15921, 2048, 41, 11, 1, false⟩,
   ⟨15921, 15978, 2048, 41, 11, 1, false⟩]
private theorem b5ar_00aba_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_00aba_pPos b5ar_00aba_pNeg b5ar_00aba_pPosCol b5ar_00aba_pNegCol
      124332 124416 330000 330085 240000 6 48 1 15978 2048 7685 1024 b5ar_00aba_od6_g0_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od6_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od6_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od6_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od6_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od6_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od6_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od6_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od6_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od6_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od6_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od6_g0_16 <|
  checkOddSegFast_nil (by decide)

private theorem b5ar_00aba_od6_g0 :
    OnRect 124332 124416 330000 330085 240000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5ar_00aba_alpha 48 1 6
        7685 1024 15978 2048) :=
  b5ar_00aba_gOddSeg 6 7685 1024 (by decide) 15978 2048 (by decide)
    b5ar_00aba_od6_g0_boxes rfl b5ar_00aba_od6_g0_ok

private theorem b5ar_00aba_od7_g0_0 :
    b5ar_00aba_odBoxOk 7
      ⟨8856, 8875, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od7_g0_1 :
    b5ar_00aba_odBoxOk 7
      ⟨8875, 8894, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od7_g0_2 :
    b5ar_00aba_odBoxOk 7
      ⟨8894, 8913, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od7_g0_3 :
    b5ar_00aba_odBoxOk 7
      ⟨8913, 8932, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od7_g0_4 :
    b5ar_00aba_odBoxOk 7
      ⟨8932, 8951, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od7_g0_5 :
    b5ar_00aba_odBoxOk 7
      ⟨8951, 8970, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od7_g0_6 :
    b5ar_00aba_odBoxOk 7
      ⟨8970, 8989, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od7_g0_7 :
    b5ar_00aba_odBoxOk 7
      ⟨8989, 9008, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od7_g0_8 :
    b5ar_00aba_odBoxOk 7
      ⟨9008, 9027, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od7_g0_9 :
    b5ar_00aba_odBoxOk 7
      ⟨9027, 9046, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od7_g0_10 :
    b5ar_00aba_odBoxOk 7
      ⟨9046, 9065, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od7_g0_11 :
    b5ar_00aba_odBoxOk 7
      ⟨9065, 9084, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od7_g0_12 :
    b5ar_00aba_odBoxOk 7
      ⟨9084, 9103, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od7_g0_13 :
    b5ar_00aba_odBoxOk 7
      ⟨9103, 9122, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od7_g0_14 :
    b5ar_00aba_odBoxOk 7
      ⟨9122, 9141, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od7_g0_15 :
    b5ar_00aba_odBoxOk 7
      ⟨9141, 9160, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private def b5ar_00aba_od7_g0_boxes : List OddFastBox :=
  [⟨8856, 8875, 1024, 40, 10, 1, false⟩, ⟨8875, 8894, 1024, 40, 10, 1, false⟩,
   ⟨8894, 8913, 1024, 40, 11, 1, false⟩, ⟨8913, 8932, 1024, 40, 11, 1, false⟩,
   ⟨8932, 8951, 1024, 40, 12, 1, false⟩, ⟨8951, 8970, 1024, 40, 12, 1, false⟩,
   ⟨8970, 8989, 1024, 40, 12, 1, false⟩, ⟨8989, 9008, 1024, 40, 12, 1, false⟩,
   ⟨9008, 9027, 1024, 40, 12, 1, false⟩, ⟨9027, 9046, 1024, 40, 12, 1, false⟩,
   ⟨9046, 9065, 1024, 40, 11, 1, false⟩, ⟨9065, 9084, 1024, 40, 11, 1, false⟩,
   ⟨9084, 9103, 1024, 40, 10, 1, false⟩, ⟨9103, 9122, 1024, 40, 10, 1, false⟩,
   ⟨9122, 9141, 1024, 40, 10, 1, false⟩, ⟨9141, 9160, 1024, 40, 10, 1, false⟩]
private theorem b5ar_00aba_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_00aba_pPos b5ar_00aba_pNeg b5ar_00aba_pPosCol b5ar_00aba_pNegCol
      124332 124416 330000 330085 240000 7 48 1 9160 1024 8856 1024 b5ar_00aba_od7_g0_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od7_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od7_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od7_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od7_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od7_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od7_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od7_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od7_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od7_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od7_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od7_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od7_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od7_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od7_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od7_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od7_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem b5ar_00aba_od7_g0 :
    OnRect 124332 124416 330000 330085 240000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5ar_00aba_alpha 48 1 7
        8856 1024 9160 1024) :=
  b5ar_00aba_gOddSeg 7 8856 1024 (by decide) 9160 1024 (by decide)
    b5ar_00aba_od7_g0_boxes rfl b5ar_00aba_od7_g0_ok

private theorem b5ar_00aba_od8_g0_0 :
    b5ar_00aba_odBoxOk 8
      ⟨2598, 2603, 256, 38, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od8_g0_1 :
    b5ar_00aba_odBoxOk 8
      ⟨5206, 5211, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od8_g0_2 :
    b5ar_00aba_odBoxOk 8
      ⟨5211, 5216, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od8_g0_3 :
    b5ar_00aba_odBoxOk 8
      ⟨5216, 5221, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od8_g0_4 :
    b5ar_00aba_odBoxOk 8
      ⟨5221, 5226, 512, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od8_g0_5 :
    b5ar_00aba_odBoxOk 8
      ⟨5226, 5231, 512, 38, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od8_g0_6 :
    b5ar_00aba_odBoxOk 8
      ⟨10462, 10467, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od8_g0_7 :
    b5ar_00aba_odBoxOk 8
      ⟨10467, 10472, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od8_g0_8 :
    b5ar_00aba_odBoxOk 8
      ⟨10472, 10477, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od8_g0_9 :
    b5ar_00aba_odBoxOk 8
      ⟨10477, 10487, 1024, 38, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od8_g0_10 :
    b5ar_00aba_odBoxOk 8
      ⟨10487, 10497, 1024, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od8_g0_11 :
    b5ar_00aba_odBoxOk 8
      ⟨10497, 10507, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od8_g0_12 :
    b5ar_00aba_odBoxOk 8
      ⟨10507, 10517, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od8_g0_13 :
    b5ar_00aba_odBoxOk 8
      ⟨10517, 10527, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od8_g0_14 :
    b5ar_00aba_odBoxOk 8
      ⟨10527, 10547, 1024, 38, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aba_od8_g0_15 :
    b5ar_00aba_odBoxOk 8
      ⟨10547, 10552, 1024, 44, 9, 1, false⟩ = true := by
  decide +kernel
private def b5ar_00aba_od8_g0_boxes : List OddFastBox :=
  [⟨2598, 2603, 256, 38, 15, 1, false⟩, ⟨5206, 5211, 512, 38, 11, 1, false⟩,
   ⟨5211, 5216, 512, 38, 11, 1, false⟩, ⟨5216, 5221, 512, 38, 11, 1, false⟩,
   ⟨5221, 5226, 512, 38, 12, 1, false⟩, ⟨5226, 5231, 512, 38, 15, 1, false⟩,
   ⟨10462, 10467, 1024, 44, 11, 1, false⟩, ⟨10467, 10472, 1024, 44, 11, 1, false⟩,
   ⟨10472, 10477, 1024, 44, 11, 1, false⟩, ⟨10477, 10487, 1024, 38, 14, 1, false⟩,
   ⟨10487, 10497, 1024, 38, 12, 1, false⟩, ⟨10497, 10507, 1024, 38, 11, 1, false⟩,
   ⟨10507, 10517, 1024, 38, 11, 1, false⟩, ⟨10517, 10527, 1024, 38, 10, 1, false⟩,
   ⟨10527, 10547, 1024, 38, 14, 1, false⟩, ⟨10547, 10552, 1024, 44, 9, 1, false⟩]
private theorem b5ar_00aba_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5ar_00aba_pPos b5ar_00aba_pNeg b5ar_00aba_pPosCol b5ar_00aba_pNegCol
      124332 124416 330000 330085 240000 8 48 1 10552 1024 2598 256 b5ar_00aba_od8_g0_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od8_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od8_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od8_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od8_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od8_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od8_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od8_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od8_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od8_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od8_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od8_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od8_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od8_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od8_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b5ar_00aba_od8_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem b5ar_00aba_od8_g0 :
    OnRect 124332 124416 330000 330085 240000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5ar_00aba_alpha 48 1 8
        2598 256 10552 1024) :=
  b5ar_00aba_gOddSeg 8 2598 256 (by decide) 10552 1024 (by decide)
    b5ar_00aba_od8_g0_boxes rfl b5ar_00aba_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
