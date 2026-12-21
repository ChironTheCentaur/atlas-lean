/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R103bbbaCore

/-!
# Tile-level gap boxes for `b6r1_03bbba` (windows the parent `pcp011` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b6r1_03bbba_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b6r1_03bbba_m11 b6r1_03bbba_m12 b6r1_03bbba_m22
      b6r1_03bbba_m11Col b6r1_03bbba_m12Col b6r1_03bbba_m22Col
      b6r1_03bbba_hsI b6r1_03bbba_hσI b6r1_03bbba_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 41458 41465 111780 111800 80000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r1_03bbba_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6r1_03bbba_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b6r1_03bbba_m11 b6r1_03bbba_m12 b6r1_03bbba_m22
    b6r1_03bbba_m11Col b6r1_03bbba_m12Col b6r1_03bbba_m22Col
    (by decide) (by decide) (by decide) b6r1_03bbba_mat_ok
    b6r1_03bbba_m11Col_ok b6r1_03bbba_m12Col_ok b6r1_03bbba_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b6r1_03bbba_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b6r1_03bbba_pPos b6r1_03bbba_pNeg
      b6r1_03bbba_pPosCol b6r1_03bbba_pNegCol
      41458 41465 111780 111800 80000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 41458 41465 111780 111800 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_03bbba_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b6r1_03bbba_δ0I.Mem s35_scale
      (((111780 + 111800 - (41458 + 41465) : ℤ) : ℝ) / ((2 * 80000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b6r1_03bbba_hδI.Mem s35_scale
      (((111800 - 111780 + (41465 - 41458) : ℤ) : ℝ) / ((2 * 80000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r1_03bbba_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r1_03bbba_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b6r1_03bbba_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b6r1_03bbba_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6r1_03bbba_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b6r1_03bbba_psi_ok
    b6r1_03bbba_pPosCol_ok b6r1_03bbba_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b6r1_03bbba_ev2_g0_0 :
    b6r1_03bbba_evBoxOk 2
      ⟨768, 769, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev2_g0_1 :
    b6r1_03bbba_evBoxOk 2
      ⟨769, 771, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev2_g0_2 :
    b6r1_03bbba_evBoxOk 2
      ⟨771, 772, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private def b6r1_03bbba_ev2_g0_boxes : List EvenFastBox :=
  [⟨768, 769, 256, 27, 8, 1⟩, ⟨769, 771, 256, 23, 7, 1⟩, ⟨771, 772, 256, 27, 7, 1⟩]
private theorem b6r1_03bbba_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b6r1_03bbba_m11 b6r1_03bbba_m12 b6r1_03bbba_m22
      b6r1_03bbba_m11Col b6r1_03bbba_m12Col b6r1_03bbba_m22Col
      b6r1_03bbba_hsI b6r1_03bbba_hσI b6r1_03bbba_heI
      2 48 1 772 256 768 256 b6r1_03bbba_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b6r1_03bbba_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r1_03bbba_ev2_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r1_03bbba_ev2_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem b6r1_03bbba_ev2_g0 :
    OnRect 41458 41465 111780 111800 80000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r1_03bbba_alpha 48 1 2
        768 256 772 256) :=
  b6r1_03bbba_gEvenSeg 2 768 256 (by decide) 772 256 (by decide)
    b6r1_03bbba_ev2_g0_boxes rfl b6r1_03bbba_ev2_g0_ok

private theorem b6r1_03bbba_ev4_g0_0 :
    b6r1_03bbba_evBoxOk 4
      ⟨1280, 1281, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev4_g0_1 :
    b6r1_03bbba_evBoxOk 4
      ⟨1281, 1282, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_ev4_g0_2 :
    b6r1_03bbba_evBoxOk 4
      ⟨641, 642, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private def b6r1_03bbba_ev4_g0_boxes : List EvenFastBox :=
  [⟨1280, 1281, 256, 26, 7, 1⟩, ⟨1281, 1282, 256, 26, 7, 1⟩, ⟨641, 642, 128, 22, 7, 1⟩]
private theorem b6r1_03bbba_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b6r1_03bbba_m11 b6r1_03bbba_m12 b6r1_03bbba_m22
      b6r1_03bbba_m11Col b6r1_03bbba_m12Col b6r1_03bbba_m22Col
      b6r1_03bbba_hsI b6r1_03bbba_hσI b6r1_03bbba_heI
      4 48 1 642 128 1280 256 b6r1_03bbba_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b6r1_03bbba_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r1_03bbba_ev4_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r1_03bbba_ev4_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem b6r1_03bbba_ev4_g0 :
    OnRect 41458 41465 111780 111800 80000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r1_03bbba_alpha 48 1 4
        1280 256 642 128) :=
  b6r1_03bbba_gEvenSeg 4 1280 256 (by decide) 642 128 (by decide)
    b6r1_03bbba_ev4_g0_boxes rfl b6r1_03bbba_ev4_g0_ok

private theorem b6r1_03bbba_od0_g0_0 :
    b6r1_03bbba_odBoxOk 0
      ⟨192, 193, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private def b6r1_03bbba_od0_g0_boxes : List OddFastBox :=
  [⟨192, 193, 64, 45, 15, 1, false⟩]
private theorem b6r1_03bbba_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_03bbba_pPos b6r1_03bbba_pNeg b6r1_03bbba_pPosCol b6r1_03bbba_pNegCol
      41458 41465 111780 111800 80000 0 48 1 193 64 192 64 b6r1_03bbba_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_03bbba_od0_g0 :
    OnRect 41458 41465 111780 111800 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_03bbba_alpha 48 1 0
        192 64 193 64) :=
  b6r1_03bbba_gOddSeg 0 192 64 (by decide) 193 64 (by decide)
    b6r1_03bbba_od0_g0_boxes rfl b6r1_03bbba_od0_g0_ok

private theorem b6r1_03bbba_od0_g1_0 :
    b6r1_03bbba_odBoxOk 0
      ⟨6599, 6607, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od0_g1_1 :
    b6r1_03bbba_odBoxOk 0
      ⟨6607, 6615, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private def b6r1_03bbba_od0_g1_boxes : List OddFastBox :=
  [⟨6599, 6607, 1024, 42, 13, 1, false⟩, ⟨6607, 6615, 1024, 42, 13, 1, false⟩]
private theorem b6r1_03bbba_od0_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_03bbba_pPos b6r1_03bbba_pNeg b6r1_03bbba_pPosCol b6r1_03bbba_pNegCol
      41458 41465 111780 111800 80000 0 48 1 6615 1024 6599 1024 b6r1_03bbba_od0_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od0_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od0_g1_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_03bbba_od0_g1 :
    OnRect 41458 41465 111780 111800 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_03bbba_alpha 48 1 0
        6599 1024 6615 1024) :=
  b6r1_03bbba_gOddSeg 0 6599 1024 (by decide) 6615 1024 (by decide)
    b6r1_03bbba_od0_g1_boxes rfl b6r1_03bbba_od0_g1_ok

private theorem b6r1_03bbba_od1_g0_0 :
    b6r1_03bbba_odBoxOk 1
      ⟨256, 257, 128, 46, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od1_g0_1 :
    b6r1_03bbba_odBoxOk 1
      ⟨257, 258, 128, 46, 10, 1, true⟩ = true := by
  decide +kernel
private def b6r1_03bbba_od1_g0_boxes : List OddFastBox :=
  [⟨256, 257, 128, 46, 16, 1, true⟩, ⟨257, 258, 128, 46, 10, 1, true⟩]
private theorem b6r1_03bbba_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_03bbba_pPos b6r1_03bbba_pNeg b6r1_03bbba_pPosCol b6r1_03bbba_pNegCol
      41458 41465 111780 111800 80000 1 48 1 258 128 256 128 b6r1_03bbba_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od1_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_03bbba_od1_g0 :
    OnRect 41458 41465 111780 111800 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_03bbba_alpha 48 1 1
        256 128 258 128) :=
  b6r1_03bbba_gOddSeg 1 256 128 (by decide) 258 128 (by decide)
    b6r1_03bbba_od1_g0_boxes rfl b6r1_03bbba_od1_g0_ok

private theorem b6r1_03bbba_od2_g0_0 :
    b6r1_03bbba_odBoxOk 2
      ⟨4150, 4159, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od2_g0_1 :
    b6r1_03bbba_odBoxOk 2
      ⟨4159, 4168, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od2_g0_2 :
    b6r1_03bbba_odBoxOk 2
      ⟨4168, 4177, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od2_g0_3 :
    b6r1_03bbba_odBoxOk 2
      ⟨4177, 4186, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od2_g0_4 :
    b6r1_03bbba_odBoxOk 2
      ⟨4186, 4195, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od2_g0_5 :
    b6r1_03bbba_odBoxOk 2
      ⟨4195, 4204, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od2_g0_6 :
    b6r1_03bbba_odBoxOk 2
      ⟨4204, 4213, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od2_g0_7 :
    b6r1_03bbba_odBoxOk 2
      ⟨4213, 4222, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od2_g0_8 :
    b6r1_03bbba_odBoxOk 2
      ⟨4222, 4231, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od2_g0_9 :
    b6r1_03bbba_odBoxOk 2
      ⟨4231, 4240, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od2_g0_10 :
    b6r1_03bbba_odBoxOk 2
      ⟨4240, 4249, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od2_g0_11 :
    b6r1_03bbba_odBoxOk 2
      ⟨4249, 4258, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od2_g0_12 :
    b6r1_03bbba_odBoxOk 2
      ⟨4258, 4267, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od2_g0_13 :
    b6r1_03bbba_odBoxOk 2
      ⟨4267, 4276, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od2_g0_14 :
    b6r1_03bbba_odBoxOk 2
      ⟨4276, 4285, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od2_g0_15 :
    b6r1_03bbba_odBoxOk 2
      ⟨4285, 4294, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private def b6r1_03bbba_od2_g0_boxes : List OddFastBox :=
  [⟨4150, 4159, 1024, 44, 13, 1, false⟩, ⟨4159, 4168, 1024, 44, 14, 1, false⟩,
   ⟨4168, 4177, 1024, 44, 14, 1, false⟩, ⟨4177, 4186, 1024, 44, 14, 1, false⟩,
   ⟨4186, 4195, 1024, 44, 14, 1, false⟩, ⟨4195, 4204, 1024, 44, 14, 1, false⟩,
   ⟨4204, 4213, 1024, 44, 14, 1, false⟩, ⟨4213, 4222, 1024, 44, 14, 1, false⟩,
   ⟨4222, 4231, 1024, 44, 14, 1, false⟩, ⟨4231, 4240, 1024, 44, 14, 1, false⟩,
   ⟨4240, 4249, 1024, 44, 14, 1, false⟩, ⟨4249, 4258, 1024, 44, 14, 1, false⟩,
   ⟨4258, 4267, 1024, 44, 14, 1, false⟩, ⟨4267, 4276, 1024, 44, 13, 1, false⟩,
   ⟨4276, 4285, 1024, 44, 13, 1, false⟩, ⟨4285, 4294, 1024, 44, 13, 1, false⟩]
private theorem b6r1_03bbba_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_03bbba_pPos b6r1_03bbba_pNeg b6r1_03bbba_pPosCol b6r1_03bbba_pNegCol
      41458 41465 111780 111800 80000 2 48 1 4294 1024 4150 1024 b6r1_03bbba_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_03bbba_od2_g0 :
    OnRect 41458 41465 111780 111800 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_03bbba_alpha 48 1 2
        4150 1024 4294 1024) :=
  b6r1_03bbba_gOddSeg 2 4150 1024 (by decide) 4294 1024 (by decide)
    b6r1_03bbba_od2_g0_boxes rfl b6r1_03bbba_od2_g0_ok

private theorem b6r1_03bbba_od2_g1_0 :
    b6r1_03bbba_odBoxOk 2
      ⟨5848, 5859, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od2_g1_1 :
    b6r1_03bbba_odBoxOk 2
      ⟨5859, 5870, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od2_g1_2 :
    b6r1_03bbba_odBoxOk 2
      ⟨5870, 5881, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od2_g1_3 :
    b6r1_03bbba_odBoxOk 2
      ⟨5881, 5892, 1024, 43, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od2_g1_4 :
    b6r1_03bbba_odBoxOk 2
      ⟨11784, 11795, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od2_g1_5 :
    b6r1_03bbba_odBoxOk 2
      ⟨11795, 11806, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od2_g1_6 :
    b6r1_03bbba_odBoxOk 2
      ⟨11806, 11817, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od2_g1_7 :
    b6r1_03bbba_odBoxOk 2
      ⟨11817, 11828, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od2_g1_8 :
    b6r1_03bbba_odBoxOk 2
      ⟨11828, 11839, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od2_g1_9 :
    b6r1_03bbba_odBoxOk 2
      ⟨11839, 11850, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od2_g1_10 :
    b6r1_03bbba_odBoxOk 2
      ⟨11850, 11861, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od2_g1_11 :
    b6r1_03bbba_odBoxOk 2
      ⟨11861, 11872, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od2_g1_12 :
    b6r1_03bbba_odBoxOk 2
      ⟨11872, 11883, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od2_g1_13 :
    b6r1_03bbba_odBoxOk 2
      ⟨11883, 11894, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od2_g1_14 :
    b6r1_03bbba_odBoxOk 2
      ⟨11894, 11905, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od2_g1_15 :
    b6r1_03bbba_odBoxOk 2
      ⟨11905, 11916, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od2_g1_16 :
    b6r1_03bbba_odBoxOk 2
      ⟨11916, 11927, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od2_g1_17 :
    b6r1_03bbba_odBoxOk 2
      ⟨11927, 11938, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od2_g1_18 :
    b6r1_03bbba_odBoxOk 2
      ⟨11938, 11949, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od2_g1_19 :
    b6r1_03bbba_odBoxOk 2
      ⟨11949, 11960, 2048, 49, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od2_g1_20 :
    b6r1_03bbba_odBoxOk 2
      ⟨11960, 11971, 2048, 49, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od2_g1_21 :
    b6r1_03bbba_odBoxOk 2
      ⟨11971, 11993, 2048, 43, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od2_g1_22 :
    b6r1_03bbba_odBoxOk 2
      ⟨11993, 12015, 2048, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od2_g1_23 :
    b6r1_03bbba_odBoxOk 2
      ⟨24030, 24063, 4096, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od2_g1_24 :
    b6r1_03bbba_odBoxOk 2
      ⟨24063, 24096, 4096, 43, 13, 1, false⟩ = true := by
  decide +kernel
private def b6r1_03bbba_od2_g1_boxes : List OddFastBox :=
  [⟨5848, 5859, 1024, 43, 15, 1, false⟩, ⟨5859, 5870, 1024, 43, 15, 1, false⟩,
   ⟨5870, 5881, 1024, 43, 15, 1, false⟩, ⟨5881, 5892, 1024, 43, 16, 1, false⟩,
   ⟨11784, 11795, 2048, 49, 14, 1, false⟩, ⟨11795, 11806, 2048, 49, 14, 1, false⟩,
   ⟨11806, 11817, 2048, 49, 14, 1, false⟩, ⟨11817, 11828, 2048, 49, 14, 1, false⟩,
   ⟨11828, 11839, 2048, 49, 14, 1, false⟩, ⟨11839, 11850, 2048, 49, 14, 1, false⟩,
   ⟨11850, 11861, 2048, 49, 14, 1, false⟩, ⟨11861, 11872, 2048, 49, 14, 1, false⟩,
   ⟨11872, 11883, 2048, 49, 14, 1, false⟩, ⟨11883, 11894, 2048, 49, 14, 1, false⟩,
   ⟨11894, 11905, 2048, 49, 14, 1, false⟩, ⟨11905, 11916, 2048, 49, 14, 1, false⟩,
   ⟨11916, 11927, 2048, 49, 14, 1, false⟩, ⟨11927, 11938, 2048, 49, 14, 1, false⟩,
   ⟨11938, 11949, 2048, 49, 14, 1, false⟩, ⟨11949, 11960, 2048, 49, 13, 1, false⟩,
   ⟨11960, 11971, 2048, 49, 13, 1, false⟩, ⟨11971, 11993, 2048, 43, 16, 1, false⟩,
   ⟨11993, 12015, 2048, 43, 15, 1, false⟩, ⟨24030, 24063, 4096, 43, 13, 1, false⟩,
   ⟨24063, 24096, 4096, 43, 13, 1, false⟩]
private theorem b6r1_03bbba_od2_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_03bbba_pPos b6r1_03bbba_pNeg b6r1_03bbba_pPosCol b6r1_03bbba_pNegCol
      41458 41465 111780 111800 80000 2 48 1 24096 4096 5848 1024 b6r1_03bbba_od2_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od2_g1_24 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_03bbba_od2_g1 :
    OnRect 41458 41465 111780 111800 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_03bbba_alpha 48 1 2
        5848 1024 24096 4096) :=
  b6r1_03bbba_gOddSeg 2 5848 1024 (by decide) 24096 4096 (by decide)
    b6r1_03bbba_od2_g1_boxes rfl b6r1_03bbba_od2_g1_ok

private theorem b6r1_03bbba_od3_g0_0 :
    b6r1_03bbba_odBoxOk 3
      ⟨9380, 9389, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od3_g0_1 :
    b6r1_03bbba_odBoxOk 3
      ⟨9389, 9398, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od3_g0_2 :
    b6r1_03bbba_odBoxOk 3
      ⟨9398, 9407, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od3_g0_3 :
    b6r1_03bbba_odBoxOk 3
      ⟨9407, 9416, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od3_g0_4 :
    b6r1_03bbba_odBoxOk 3
      ⟨9416, 9425, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od3_g0_5 :
    b6r1_03bbba_odBoxOk 3
      ⟨9425, 9434, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od3_g0_6 :
    b6r1_03bbba_odBoxOk 3
      ⟨9434, 9443, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od3_g0_7 :
    b6r1_03bbba_odBoxOk 3
      ⟨9443, 9452, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od3_g0_8 :
    b6r1_03bbba_odBoxOk 3
      ⟨9452, 9461, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od3_g0_9 :
    b6r1_03bbba_odBoxOk 3
      ⟨9461, 9470, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od3_g0_10 :
    b6r1_03bbba_odBoxOk 3
      ⟨9470, 9479, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od3_g0_11 :
    b6r1_03bbba_odBoxOk 3
      ⟨9479, 9488, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od3_g0_12 :
    b6r1_03bbba_odBoxOk 3
      ⟨9488, 9497, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od3_g0_13 :
    b6r1_03bbba_odBoxOk 3
      ⟨9497, 9506, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od3_g0_14 :
    b6r1_03bbba_odBoxOk 3
      ⟨9506, 9515, 2048, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od3_g0_15 :
    b6r1_03bbba_odBoxOk 3
      ⟨9515, 9524, 2048, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od3_g0_16 :
    b6r1_03bbba_odBoxOk 3
      ⟨9524, 9533, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od3_g0_17 :
    b6r1_03bbba_odBoxOk 3
      ⟨9533, 9542, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od3_g0_18 :
    b6r1_03bbba_odBoxOk 3
      ⟨9542, 9551, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od3_g0_19 :
    b6r1_03bbba_odBoxOk 3
      ⟨9551, 9560, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od3_g0_20 :
    b6r1_03bbba_odBoxOk 3
      ⟨9560, 9569, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od3_g0_21 :
    b6r1_03bbba_odBoxOk 3
      ⟨9569, 9578, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od3_g0_22 :
    b6r1_03bbba_odBoxOk 3
      ⟨9578, 9587, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od3_g0_23 :
    b6r1_03bbba_odBoxOk 3
      ⟨9587, 9596, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od3_g0_24 :
    b6r1_03bbba_odBoxOk 3
      ⟨9596, 9605, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od3_g0_25 :
    b6r1_03bbba_odBoxOk 3
      ⟨9605, 9614, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od3_g0_26 :
    b6r1_03bbba_odBoxOk 3
      ⟨9614, 9623, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od3_g0_27 :
    b6r1_03bbba_odBoxOk 3
      ⟨9623, 9641, 2048, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od3_g0_28 :
    b6r1_03bbba_odBoxOk 3
      ⟨19282, 19309, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od3_g0_29 :
    b6r1_03bbba_odBoxOk 3
      ⟨19309, 19336, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r1_03bbba_od3_g0_boxes : List OddFastBox :=
  [⟨9380, 9389, 2048, 50, 14, 1, false⟩, ⟨9389, 9398, 2048, 50, 14, 1, false⟩,
   ⟨9398, 9407, 2048, 50, 14, 1, false⟩, ⟨9407, 9416, 2048, 50, 14, 1, false⟩,
   ⟨9416, 9425, 2048, 50, 14, 1, false⟩, ⟨9425, 9434, 2048, 50, 14, 1, false⟩,
   ⟨9434, 9443, 2048, 50, 15, 1, false⟩, ⟨9443, 9452, 2048, 50, 15, 1, false⟩,
   ⟨9452, 9461, 2048, 50, 15, 1, false⟩, ⟨9461, 9470, 2048, 50, 16, 1, false⟩,
   ⟨9470, 9479, 2048, 50, 16, 1, false⟩, ⟨9479, 9488, 2048, 50, 16, 1, false⟩,
   ⟨9488, 9497, 2048, 50, 16, 1, false⟩, ⟨9497, 9506, 2048, 50, 16, 1, false⟩,
   ⟨9506, 9515, 2048, 50, 17, 1, false⟩, ⟨9515, 9524, 2048, 50, 17, 1, false⟩,
   ⟨9524, 9533, 2048, 50, 16, 1, false⟩, ⟨9533, 9542, 2048, 50, 16, 1, false⟩,
   ⟨9542, 9551, 2048, 50, 16, 1, false⟩, ⟨9551, 9560, 2048, 50, 16, 1, false⟩,
   ⟨9560, 9569, 2048, 50, 16, 1, false⟩, ⟨9569, 9578, 2048, 50, 15, 1, false⟩,
   ⟨9578, 9587, 2048, 50, 15, 1, false⟩, ⟨9587, 9596, 2048, 50, 15, 1, false⟩,
   ⟨9596, 9605, 2048, 50, 14, 1, false⟩, ⟨9605, 9614, 2048, 50, 14, 1, false⟩,
   ⟨9614, 9623, 2048, 50, 14, 1, false⟩, ⟨9623, 9641, 2048, 44, 16, 1, false⟩,
   ⟨19282, 19309, 4096, 50, 14, 1, false⟩, ⟨19309, 19336, 4096, 50, 14, 1, false⟩]
private theorem b6r1_03bbba_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_03bbba_pPos b6r1_03bbba_pNeg b6r1_03bbba_pPosCol b6r1_03bbba_pNegCol
      41458 41465 111780 111800 80000 3 48 1 19336 4096 9380 2048 b6r1_03bbba_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od3_g0_29 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_03bbba_od3_g0 :
    OnRect 41458 41465 111780 111800 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_03bbba_alpha 48 1 3
        9380 2048 19336 4096) :=
  b6r1_03bbba_gOddSeg 3 9380 2048 (by decide) 19336 4096 (by decide)
    b6r1_03bbba_od3_g0_boxes rfl b6r1_03bbba_od3_g0_ok

private theorem b6r1_03bbba_od4_g0_0 :
    b6r1_03bbba_odBoxOk 4
      ⟨3129, 3132, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od4_g0_1 :
    b6r1_03bbba_odBoxOk 4
      ⟨3132, 3135, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od4_g0_2 :
    b6r1_03bbba_odBoxOk 4
      ⟨6270, 6273, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od4_g0_3 :
    b6r1_03bbba_odBoxOk 4
      ⟨6273, 6276, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od4_g0_4 :
    b6r1_03bbba_odBoxOk 4
      ⟨6276, 6279, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od4_g0_5 :
    b6r1_03bbba_odBoxOk 4
      ⟨6279, 6285, 1024, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od4_g0_6 :
    b6r1_03bbba_odBoxOk 4
      ⟨6285, 6291, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od4_g0_7 :
    b6r1_03bbba_odBoxOk 4
      ⟨6291, 6297, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od4_g0_8 :
    b6r1_03bbba_odBoxOk 4
      ⟨6297, 6306, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r1_03bbba_od4_g0_boxes : List OddFastBox :=
  [⟨3129, 3132, 512, 48, 14, 1, false⟩, ⟨3132, 3135, 512, 48, 15, 1, false⟩,
   ⟨6270, 6273, 1024, 48, 15, 1, false⟩, ⟨6273, 6276, 1024, 48, 15, 1, false⟩,
   ⟨6276, 6279, 1024, 48, 15, 1, false⟩, ⟨6279, 6285, 1024, 48, 17, 1, false⟩,
   ⟨6285, 6291, 1024, 48, 15, 1, false⟩, ⟨6291, 6297, 1024, 48, 14, 1, false⟩,
   ⟨6297, 6306, 1024, 42, 14, 1, false⟩]
private theorem b6r1_03bbba_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_03bbba_pPos b6r1_03bbba_pNeg b6r1_03bbba_pPosCol b6r1_03bbba_pNegCol
      41458 41465 111780 111800 80000 4 48 1 6306 1024 3129 512 b6r1_03bbba_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od4_g0_8 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_03bbba_od4_g0 :
    OnRect 41458 41465 111780 111800 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_03bbba_alpha 48 1 4
        3129 512 6306 1024) :=
  b6r1_03bbba_gOddSeg 4 3129 512 (by decide) 6306 1024 (by decide)
    b6r1_03bbba_od4_g0_boxes rfl b6r1_03bbba_od4_g0_ok

private theorem b6r1_03bbba_od5_g0_0 :
    b6r1_03bbba_odBoxOk 5
      ⟨6724, 6733, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od5_g0_1 :
    b6r1_03bbba_odBoxOk 5
      ⟨6733, 6742, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od5_g0_2 :
    b6r1_03bbba_odBoxOk 5
      ⟨6742, 6751, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od5_g0_3 :
    b6r1_03bbba_odBoxOk 5
      ⟨6751, 6760, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od5_g0_4 :
    b6r1_03bbba_odBoxOk 5
      ⟨6760, 6769, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od5_g0_5 :
    b6r1_03bbba_odBoxOk 5
      ⟨6769, 6778, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od5_g0_6 :
    b6r1_03bbba_odBoxOk 5
      ⟨6778, 6787, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od5_g0_7 :
    b6r1_03bbba_odBoxOk 5
      ⟨6787, 6796, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od5_g0_8 :
    b6r1_03bbba_odBoxOk 5
      ⟨6796, 6805, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od5_g0_9 :
    b6r1_03bbba_odBoxOk 5
      ⟨6805, 6814, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od5_g0_10 :
    b6r1_03bbba_odBoxOk 5
      ⟨6814, 6823, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od5_g0_11 :
    b6r1_03bbba_odBoxOk 5
      ⟨6823, 6832, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od5_g0_12 :
    b6r1_03bbba_odBoxOk 5
      ⟨6832, 6841, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od5_g0_13 :
    b6r1_03bbba_odBoxOk 5
      ⟨6841, 6850, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od5_g0_14 :
    b6r1_03bbba_odBoxOk 5
      ⟨6850, 6859, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od5_g0_15 :
    b6r1_03bbba_odBoxOk 5
      ⟨6859, 6868, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r1_03bbba_od5_g0_boxes : List OddFastBox :=
  [⟨6724, 6733, 1024, 42, 14, 1, false⟩, ⟨6733, 6742, 1024, 42, 14, 1, false⟩,
   ⟨6742, 6751, 1024, 42, 14, 1, false⟩, ⟨6751, 6760, 1024, 42, 14, 1, false⟩,
   ⟨6760, 6769, 1024, 42, 14, 1, false⟩, ⟨6769, 6778, 1024, 42, 14, 1, false⟩,
   ⟨6778, 6787, 1024, 42, 14, 1, false⟩, ⟨6787, 6796, 1024, 42, 14, 1, false⟩,
   ⟨6796, 6805, 1024, 42, 14, 1, false⟩, ⟨6805, 6814, 1024, 42, 14, 1, false⟩,
   ⟨6814, 6823, 1024, 42, 14, 1, false⟩, ⟨6823, 6832, 1024, 42, 14, 1, false⟩,
   ⟨6832, 6841, 1024, 42, 14, 1, false⟩, ⟨6841, 6850, 1024, 42, 14, 1, false⟩,
   ⟨6850, 6859, 1024, 42, 14, 1, false⟩, ⟨6859, 6868, 1024, 42, 14, 1, false⟩]
private theorem b6r1_03bbba_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_03bbba_pPos b6r1_03bbba_pNeg b6r1_03bbba_pPosCol b6r1_03bbba_pNegCol
      41458 41465 111780 111800 80000 5 48 1 6868 1024 6724 1024 b6r1_03bbba_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od5_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_03bbba_od5_g0 :
    OnRect 41458 41465 111780 111800 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_03bbba_alpha 48 1 5
        6724 1024 6868 1024) :=
  b6r1_03bbba_gOddSeg 5 6724 1024 (by decide) 6868 1024 (by decide)
    b6r1_03bbba_od5_g0_boxes rfl b6r1_03bbba_od5_g0_ok

private theorem b6r1_03bbba_od5_g1_0 :
    b6r1_03bbba_odBoxOk 5
      ⟨7219, 7228, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od5_g1_1 :
    b6r1_03bbba_odBoxOk 5
      ⟨7228, 7237, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od5_g1_2 :
    b6r1_03bbba_odBoxOk 5
      ⟨7237, 7246, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od5_g1_3 :
    b6r1_03bbba_odBoxOk 5
      ⟨7246, 7255, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od5_g1_4 :
    b6r1_03bbba_odBoxOk 5
      ⟨7255, 7264, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od5_g1_5 :
    b6r1_03bbba_odBoxOk 5
      ⟨7264, 7273, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od5_g1_6 :
    b6r1_03bbba_odBoxOk 5
      ⟨7273, 7282, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od5_g1_7 :
    b6r1_03bbba_odBoxOk 5
      ⟨7282, 7291, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od5_g1_8 :
    b6r1_03bbba_odBoxOk 5
      ⟨7291, 7300, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od5_g1_9 :
    b6r1_03bbba_odBoxOk 5
      ⟨7300, 7309, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od5_g1_10 :
    b6r1_03bbba_odBoxOk 5
      ⟨7309, 7318, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od5_g1_11 :
    b6r1_03bbba_odBoxOk 5
      ⟨7318, 7327, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od5_g1_12 :
    b6r1_03bbba_odBoxOk 5
      ⟨7327, 7336, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od5_g1_13 :
    b6r1_03bbba_odBoxOk 5
      ⟨7336, 7345, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od5_g1_14 :
    b6r1_03bbba_odBoxOk 5
      ⟨7345, 7354, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od5_g1_15 :
    b6r1_03bbba_odBoxOk 5
      ⟨7354, 7363, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private def b6r1_03bbba_od5_g1_boxes : List OddFastBox :=
  [⟨7219, 7228, 1024, 41, 13, 1, false⟩, ⟨7228, 7237, 1024, 41, 13, 1, false⟩,
   ⟨7237, 7246, 1024, 41, 14, 1, false⟩, ⟨7246, 7255, 1024, 41, 14, 1, false⟩,
   ⟨7255, 7264, 1024, 41, 14, 1, false⟩, ⟨7264, 7273, 1024, 41, 14, 1, false⟩,
   ⟨7273, 7282, 1024, 41, 14, 1, false⟩, ⟨7282, 7291, 1024, 41, 14, 1, false⟩,
   ⟨7291, 7300, 1024, 41, 14, 1, false⟩, ⟨7300, 7309, 1024, 41, 14, 1, false⟩,
   ⟨7309, 7318, 1024, 41, 14, 1, false⟩, ⟨7318, 7327, 1024, 41, 14, 1, false⟩,
   ⟨7327, 7336, 1024, 41, 14, 1, false⟩, ⟨7336, 7345, 1024, 41, 13, 1, false⟩,
   ⟨7345, 7354, 1024, 41, 13, 1, false⟩, ⟨7354, 7363, 1024, 41, 13, 1, false⟩]
private theorem b6r1_03bbba_od5_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_03bbba_pPos b6r1_03bbba_pNeg b6r1_03bbba_pPosCol b6r1_03bbba_pNegCol
      41458 41465 111780 111800 80000 5 48 1 7363 1024 7219 1024 b6r1_03bbba_od5_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od5_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od5_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od5_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od5_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od5_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od5_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od5_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od5_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od5_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od5_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od5_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od5_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od5_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od5_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od5_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od5_g1_15 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_03bbba_od5_g1 :
    OnRect 41458 41465 111780 111800 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_03bbba_alpha 48 1 5
        7219 1024 7363 1024) :=
  b6r1_03bbba_gOddSeg 5 7219 1024 (by decide) 7363 1024 (by decide)
    b6r1_03bbba_od5_g1_boxes rfl b6r1_03bbba_od5_g1_ok

private theorem b6r1_03bbba_od6_g0_0 :
    b6r1_03bbba_odBoxOk 6
      ⟨8109, 8113, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_g0_1 :
    b6r1_03bbba_odBoxOk 6
      ⟨8113, 8117, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_g0_2 :
    b6r1_03bbba_odBoxOk 6
      ⟨8117, 8121, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_g0_3 :
    b6r1_03bbba_odBoxOk 6
      ⟨8121, 8125, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_g0_4 :
    b6r1_03bbba_odBoxOk 6
      ⟨8125, 8133, 1024, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od6_g0_5 :
    b6r1_03bbba_odBoxOk 6
      ⟨8133, 8141, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private def b6r1_03bbba_od6_g0_boxes : List OddFastBox :=
  [⟨8109, 8113, 1024, 47, 13, 1, false⟩, ⟨8113, 8117, 1024, 47, 13, 1, false⟩,
   ⟨8117, 8121, 1024, 47, 13, 1, false⟩, ⟨8121, 8125, 1024, 47, 13, 1, false⟩,
   ⟨8125, 8133, 1024, 41, 15, 1, false⟩, ⟨8133, 8141, 1024, 41, 13, 1, false⟩]
private theorem b6r1_03bbba_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_03bbba_pPos b6r1_03bbba_pNeg b6r1_03bbba_pPosCol b6r1_03bbba_pNegCol
      41458 41465 111780 111800 80000 6 48 1 8141 1024 8109 1024 b6r1_03bbba_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od6_g0_5 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_03bbba_od6_g0 :
    OnRect 41458 41465 111780 111800 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_03bbba_alpha 48 1 6
        8109 1024 8141 1024) :=
  b6r1_03bbba_gOddSeg 6 8109 1024 (by decide) 8141 1024 (by decide)
    b6r1_03bbba_od6_g0_boxes rfl b6r1_03bbba_od6_g0_ok

private theorem b6r1_03bbba_od7_g0_0 :
    b6r1_03bbba_odBoxOk 7
      ⟨4547, 4551, 512, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od7_g0_1 :
    b6r1_03bbba_odBoxOk 7
      ⟨4551, 4555, 512, 40, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r1_03bbba_od7_g0_boxes : List OddFastBox :=
  [⟨4547, 4551, 512, 40, 14, 1, false⟩, ⟨4551, 4555, 512, 40, 14, 1, false⟩]
private theorem b6r1_03bbba_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_03bbba_pPos b6r1_03bbba_pNeg b6r1_03bbba_pPosCol b6r1_03bbba_pNegCol
      41458 41465 111780 111800 80000 7 48 1 4555 512 4547 512 b6r1_03bbba_od7_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od7_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od7_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_03bbba_od7_g0 :
    OnRect 41458 41465 111780 111800 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_03bbba_alpha 48 1 7
        4547 512 4555 512) :=
  b6r1_03bbba_gOddSeg 7 4547 512 (by decide) 4555 512 (by decide)
    b6r1_03bbba_od7_g0_boxes rfl b6r1_03bbba_od7_g0_ok

private theorem b6r1_03bbba_od8_g0_0 :
    b6r1_03bbba_odBoxOk 8
      ⟨10387, 10395, 1024, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od8_g0_1 :
    b6r1_03bbba_odBoxOk 8
      ⟨10395, 10403, 1024, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od8_g0_2 :
    b6r1_03bbba_odBoxOk 8
      ⟨10403, 10411, 1024, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbba_od8_g0_3 :
    b6r1_03bbba_odBoxOk 8
      ⟨10411, 10419, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
private def b6r1_03bbba_od8_g0_boxes : List OddFastBox :=
  [⟨10387, 10395, 1024, 38, 12, 1, false⟩, ⟨10395, 10403, 1024, 38, 12, 1, false⟩,
   ⟨10403, 10411, 1024, 38, 12, 1, false⟩, ⟨10411, 10419, 1024, 38, 11, 1, false⟩]
private theorem b6r1_03bbba_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_03bbba_pPos b6r1_03bbba_pNeg b6r1_03bbba_pPosCol b6r1_03bbba_pNegCol
      41458 41465 111780 111800 80000 8 48 1 10419 1024 10387 1024 b6r1_03bbba_od8_g0_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od8_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od8_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bbba_od8_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_03bbba_od8_g0 :
    OnRect 41458 41465 111780 111800 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_03bbba_alpha 48 1 8
        10387 1024 10419 1024) :=
  b6r1_03bbba_gOddSeg 8 10387 1024 (by decide) 10419 1024 (by decide)
    b6r1_03bbba_od8_g0_boxes rfl b6r1_03bbba_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
