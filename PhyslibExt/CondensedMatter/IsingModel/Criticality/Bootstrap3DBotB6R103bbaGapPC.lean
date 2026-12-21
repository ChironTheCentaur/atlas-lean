/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R103bbaCore

/-!
# Tile-level gap boxes for `b6r1_03bba` (windows the parent `pcp011` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b6r1_03bba_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b6r1_03bba_m11 b6r1_03bba_m12 b6r1_03bba_m22
      b6r1_03bba_m11Col b6r1_03bba_m12Col b6r1_03bba_m22Col
      b6r1_03bba_hsI b6r1_03bba_hσI b6r1_03bba_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 20729 20736 55880 55890 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r1_03bba_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6r1_03bba_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b6r1_03bba_m11 b6r1_03bba_m12 b6r1_03bba_m22
    b6r1_03bba_m11Col b6r1_03bba_m12Col b6r1_03bba_m22Col
    (by decide) (by decide) (by decide) b6r1_03bba_mat_ok
    b6r1_03bba_m11Col_ok b6r1_03bba_m12Col_ok b6r1_03bba_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b6r1_03bba_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b6r1_03bba_pPos b6r1_03bba_pNeg
      b6r1_03bba_pPosCol b6r1_03bba_pNegCol
      20729 20736 55880 55890 40000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 20729 20736 55880 55890 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_03bba_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b6r1_03bba_δ0I.Mem s35_scale
      (((55880 + 55890 - (20729 + 20736) : ℤ) : ℝ) / ((2 * 40000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b6r1_03bba_hδI.Mem s35_scale
      (((55890 - 55880 + (20736 - 20729) : ℤ) : ℝ) / ((2 * 40000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r1_03bba_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r1_03bba_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b6r1_03bba_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b6r1_03bba_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6r1_03bba_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b6r1_03bba_psi_ok
    b6r1_03bba_pPosCol_ok b6r1_03bba_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b6r1_03bba_ev2_g0_0 :
    b6r1_03bba_evBoxOk 2
      ⟨768, 769, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev2_g0_1 :
    b6r1_03bba_evBoxOk 2
      ⟨769, 771, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev2_g0_2 :
    b6r1_03bba_evBoxOk 2
      ⟨771, 772, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private def b6r1_03bba_ev2_g0_boxes : List EvenFastBox :=
  [⟨768, 769, 256, 27, 8, 1⟩, ⟨769, 771, 256, 23, 7, 1⟩, ⟨771, 772, 256, 27, 7, 1⟩]
private theorem b6r1_03bba_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b6r1_03bba_m11 b6r1_03bba_m12 b6r1_03bba_m22
      b6r1_03bba_m11Col b6r1_03bba_m12Col b6r1_03bba_m22Col
      b6r1_03bba_hsI b6r1_03bba_hσI b6r1_03bba_heI
      2 48 1 772 256 768 256 b6r1_03bba_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b6r1_03bba_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r1_03bba_ev2_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r1_03bba_ev2_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem b6r1_03bba_ev2_g0 :
    OnRect 20729 20736 55880 55890 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r1_03bba_alpha 48 1 2
        768 256 772 256) :=
  b6r1_03bba_gEvenSeg 2 768 256 (by decide) 772 256 (by decide)
    b6r1_03bba_ev2_g0_boxes rfl b6r1_03bba_ev2_g0_ok

private theorem b6r1_03bba_ev4_g0_0 :
    b6r1_03bba_evBoxOk 4
      ⟨1280, 1281, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev4_g0_1 :
    b6r1_03bba_evBoxOk 4
      ⟨1281, 1282, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_ev4_g0_2 :
    b6r1_03bba_evBoxOk 4
      ⟨641, 642, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private def b6r1_03bba_ev4_g0_boxes : List EvenFastBox :=
  [⟨1280, 1281, 256, 26, 7, 1⟩, ⟨1281, 1282, 256, 26, 7, 1⟩, ⟨641, 642, 128, 22, 7, 1⟩]
private theorem b6r1_03bba_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b6r1_03bba_m11 b6r1_03bba_m12 b6r1_03bba_m22
      b6r1_03bba_m11Col b6r1_03bba_m12Col b6r1_03bba_m22Col
      b6r1_03bba_hsI b6r1_03bba_hσI b6r1_03bba_heI
      4 48 1 642 128 1280 256 b6r1_03bba_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b6r1_03bba_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r1_03bba_ev4_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r1_03bba_ev4_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem b6r1_03bba_ev4_g0 :
    OnRect 20729 20736 55880 55890 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r1_03bba_alpha 48 1 4
        1280 256 642 128) :=
  b6r1_03bba_gEvenSeg 4 1280 256 (by decide) 642 128 (by decide)
    b6r1_03bba_ev4_g0_boxes rfl b6r1_03bba_ev4_g0_ok

private theorem b6r1_03bba_od0_g0_0 :
    b6r1_03bba_odBoxOk 0
      ⟨384, 385, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od0_g0_1 :
    b6r1_03bba_odBoxOk 0
      ⟨385, 386, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private def b6r1_03bba_od0_g0_boxes : List OddFastBox :=
  [⟨384, 385, 128, 45, 14, 1, false⟩, ⟨385, 386, 128, 45, 11, 1, false⟩]
private theorem b6r1_03bba_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_03bba_pPos b6r1_03bba_pNeg b6r1_03bba_pPosCol b6r1_03bba_pNegCol
      20729 20736 55880 55890 40000 0 48 1 386 128 384 128 b6r1_03bba_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od0_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_03bba_od0_g0 :
    OnRect 20729 20736 55880 55890 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_03bba_alpha 48 1 0
        384 128 386 128) :=
  b6r1_03bba_gOddSeg 0 384 128 (by decide) 386 128 (by decide)
    b6r1_03bba_od0_g0_boxes rfl b6r1_03bba_od0_g0_ok

private theorem b6r1_03bba_od0_g1_0 :
    b6r1_03bba_odBoxOk 0
      ⟨6599, 6607, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od0_g1_1 :
    b6r1_03bba_odBoxOk 0
      ⟨6607, 6615, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private def b6r1_03bba_od0_g1_boxes : List OddFastBox :=
  [⟨6599, 6607, 1024, 42, 13, 1, false⟩, ⟨6607, 6615, 1024, 42, 13, 1, false⟩]
private theorem b6r1_03bba_od0_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_03bba_pPos b6r1_03bba_pNeg b6r1_03bba_pPosCol b6r1_03bba_pNegCol
      20729 20736 55880 55890 40000 0 48 1 6615 1024 6599 1024 b6r1_03bba_od0_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od0_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od0_g1_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_03bba_od0_g1 :
    OnRect 20729 20736 55880 55890 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_03bba_alpha 48 1 0
        6599 1024 6615 1024) :=
  b6r1_03bba_gOddSeg 0 6599 1024 (by decide) 6615 1024 (by decide)
    b6r1_03bba_od0_g1_boxes rfl b6r1_03bba_od0_g1_ok

private theorem b6r1_03bba_od1_g0_0 :
    b6r1_03bba_odBoxOk 1
      ⟨256, 257, 128, 46, 18, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od1_g0_1 :
    b6r1_03bba_odBoxOk 1
      ⟨257, 258, 128, 46, 10, 1, true⟩ = true := by
  decide +kernel
private def b6r1_03bba_od1_g0_boxes : List OddFastBox :=
  [⟨256, 257, 128, 46, 18, 1, true⟩, ⟨257, 258, 128, 46, 10, 1, true⟩]
private theorem b6r1_03bba_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_03bba_pPos b6r1_03bba_pNeg b6r1_03bba_pPosCol b6r1_03bba_pNegCol
      20729 20736 55880 55890 40000 1 48 1 258 128 256 128 b6r1_03bba_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od1_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_03bba_od1_g0 :
    OnRect 20729 20736 55880 55890 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_03bba_alpha 48 1 1
        256 128 258 128) :=
  b6r1_03bba_gOddSeg 1 256 128 (by decide) 258 128 (by decide)
    b6r1_03bba_od1_g0_boxes rfl b6r1_03bba_od1_g0_ok

private theorem b6r1_03bba_od2_g0_0 :
    b6r1_03bba_odBoxOk 2
      ⟨4150, 4159, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g0_1 :
    b6r1_03bba_odBoxOk 2
      ⟨4159, 4168, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g0_2 :
    b6r1_03bba_odBoxOk 2
      ⟨4168, 4177, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g0_3 :
    b6r1_03bba_odBoxOk 2
      ⟨4177, 4186, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g0_4 :
    b6r1_03bba_odBoxOk 2
      ⟨4186, 4195, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g0_5 :
    b6r1_03bba_odBoxOk 2
      ⟨4195, 4204, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g0_6 :
    b6r1_03bba_odBoxOk 2
      ⟨4204, 4213, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g0_7 :
    b6r1_03bba_odBoxOk 2
      ⟨4213, 4222, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g0_8 :
    b6r1_03bba_odBoxOk 2
      ⟨4222, 4231, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g0_9 :
    b6r1_03bba_odBoxOk 2
      ⟨4231, 4240, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g0_10 :
    b6r1_03bba_odBoxOk 2
      ⟨4240, 4249, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g0_11 :
    b6r1_03bba_odBoxOk 2
      ⟨4249, 4258, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g0_12 :
    b6r1_03bba_odBoxOk 2
      ⟨4258, 4267, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g0_13 :
    b6r1_03bba_odBoxOk 2
      ⟨4267, 4276, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g0_14 :
    b6r1_03bba_odBoxOk 2
      ⟨4276, 4285, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g0_15 :
    b6r1_03bba_odBoxOk 2
      ⟨4285, 4294, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private def b6r1_03bba_od2_g0_boxes : List OddFastBox :=
  [⟨4150, 4159, 1024, 44, 14, 1, false⟩, ⟨4159, 4168, 1024, 44, 14, 1, false⟩,
   ⟨4168, 4177, 1024, 44, 15, 1, false⟩, ⟨4177, 4186, 1024, 44, 15, 1, false⟩,
   ⟨4186, 4195, 1024, 44, 15, 1, false⟩, ⟨4195, 4204, 1024, 44, 15, 1, false⟩,
   ⟨4204, 4213, 1024, 44, 15, 1, false⟩, ⟨4213, 4222, 1024, 44, 15, 1, false⟩,
   ⟨4222, 4231, 1024, 44, 15, 1, false⟩, ⟨4231, 4240, 1024, 44, 15, 1, false⟩,
   ⟨4240, 4249, 1024, 44, 15, 1, false⟩, ⟨4249, 4258, 1024, 44, 15, 1, false⟩,
   ⟨4258, 4267, 1024, 44, 14, 1, false⟩, ⟨4267, 4276, 1024, 44, 14, 1, false⟩,
   ⟨4276, 4285, 1024, 44, 14, 1, false⟩, ⟨4285, 4294, 1024, 44, 13, 1, false⟩]
private theorem b6r1_03bba_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_03bba_pPos b6r1_03bba_pNeg b6r1_03bba_pPosCol b6r1_03bba_pNegCol
      20729 20736 55880 55890 40000 2 48 1 4294 1024 4150 1024 b6r1_03bba_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_03bba_od2_g0 :
    OnRect 20729 20736 55880 55890 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_03bba_alpha 48 1 2
        4150 1024 4294 1024) :=
  b6r1_03bba_gOddSeg 2 4150 1024 (by decide) 4294 1024 (by decide)
    b6r1_03bba_od2_g0_boxes rfl b6r1_03bba_od2_g0_ok

private theorem b6r1_03bba_od2_g1_0 :
    b6r1_03bba_odBoxOk 2
      ⟨5848, 5859, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g1_1 :
    b6r1_03bba_odBoxOk 2
      ⟨5859, 5870, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g1_2 :
    b6r1_03bba_odBoxOk 2
      ⟨11740, 11751, 2048, 49, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g1_3 :
    b6r1_03bba_odBoxOk 2
      ⟨11751, 11762, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g1_4 :
    b6r1_03bba_odBoxOk 2
      ⟨11762, 11773, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g1_5 :
    b6r1_03bba_odBoxOk 2
      ⟨11773, 11784, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g1_6 :
    b6r1_03bba_odBoxOk 2
      ⟨11784, 11795, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g1_7 :
    b6r1_03bba_odBoxOk 2
      ⟨11795, 11806, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g1_8 :
    b6r1_03bba_odBoxOk 2
      ⟨11806, 11817, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g1_9 :
    b6r1_03bba_odBoxOk 2
      ⟨11817, 11828, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g1_10 :
    b6r1_03bba_odBoxOk 2
      ⟨11828, 11839, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g1_11 :
    b6r1_03bba_odBoxOk 2
      ⟨11839, 11850, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g1_12 :
    b6r1_03bba_odBoxOk 2
      ⟨11850, 11861, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g1_13 :
    b6r1_03bba_odBoxOk 2
      ⟨11861, 11872, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g1_14 :
    b6r1_03bba_odBoxOk 2
      ⟨11872, 11883, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g1_15 :
    b6r1_03bba_odBoxOk 2
      ⟨11883, 11894, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g1_16 :
    b6r1_03bba_odBoxOk 2
      ⟨11894, 11905, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g1_17 :
    b6r1_03bba_odBoxOk 2
      ⟨11905, 11916, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g1_18 :
    b6r1_03bba_odBoxOk 2
      ⟨11916, 11927, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g1_19 :
    b6r1_03bba_odBoxOk 2
      ⟨11927, 11938, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g1_20 :
    b6r1_03bba_odBoxOk 2
      ⟨11938, 11949, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g1_21 :
    b6r1_03bba_odBoxOk 2
      ⟨11949, 11960, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g1_22 :
    b6r1_03bba_odBoxOk 2
      ⟨11960, 11971, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g1_23 :
    b6r1_03bba_odBoxOk 2
      ⟨11971, 11982, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g1_24 :
    b6r1_03bba_odBoxOk 2
      ⟨11982, 11993, 2048, 49, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g1_25 :
    b6r1_03bba_odBoxOk 2
      ⟨11993, 12015, 2048, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g1_26 :
    b6r1_03bba_odBoxOk 2
      ⟨24030, 24063, 4096, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od2_g1_27 :
    b6r1_03bba_odBoxOk 2
      ⟨24063, 24096, 4096, 43, 13, 1, false⟩ = true := by
  decide +kernel
private def b6r1_03bba_od2_g1_boxes : List OddFastBox :=
  [⟨5848, 5859, 1024, 43, 15, 1, false⟩, ⟨5859, 5870, 1024, 43, 15, 1, false⟩,
   ⟨11740, 11751, 2048, 49, 13, 1, false⟩, ⟨11751, 11762, 2048, 49, 14, 1, false⟩,
   ⟨11762, 11773, 2048, 49, 14, 1, false⟩, ⟨11773, 11784, 2048, 49, 14, 1, false⟩,
   ⟨11784, 11795, 2048, 49, 14, 1, false⟩, ⟨11795, 11806, 2048, 49, 14, 1, false⟩,
   ⟨11806, 11817, 2048, 49, 14, 1, false⟩, ⟨11817, 11828, 2048, 49, 15, 1, false⟩,
   ⟨11828, 11839, 2048, 49, 15, 1, false⟩, ⟨11839, 11850, 2048, 49, 15, 1, false⟩,
   ⟨11850, 11861, 2048, 49, 15, 1, false⟩, ⟨11861, 11872, 2048, 49, 15, 1, false⟩,
   ⟨11872, 11883, 2048, 49, 15, 1, false⟩, ⟨11883, 11894, 2048, 49, 15, 1, false⟩,
   ⟨11894, 11905, 2048, 49, 15, 1, false⟩, ⟨11905, 11916, 2048, 49, 15, 1, false⟩,
   ⟨11916, 11927, 2048, 49, 14, 1, false⟩, ⟨11927, 11938, 2048, 49, 14, 1, false⟩,
   ⟨11938, 11949, 2048, 49, 14, 1, false⟩, ⟨11949, 11960, 2048, 49, 14, 1, false⟩,
   ⟨11960, 11971, 2048, 49, 14, 1, false⟩, ⟨11971, 11982, 2048, 49, 14, 1, false⟩,
   ⟨11982, 11993, 2048, 49, 13, 1, false⟩, ⟨11993, 12015, 2048, 43, 15, 1, false⟩,
   ⟨24030, 24063, 4096, 43, 14, 1, false⟩, ⟨24063, 24096, 4096, 43, 13, 1, false⟩]
private theorem b6r1_03bba_od2_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_03bba_pPos b6r1_03bba_pNeg b6r1_03bba_pPosCol b6r1_03bba_pNegCol
      20729 20736 55880 55890 40000 2 48 1 24096 4096 5848 1024 b6r1_03bba_od2_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od2_g1_27 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_03bba_od2_g1 :
    OnRect 20729 20736 55880 55890 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_03bba_alpha 48 1 2
        5848 1024 24096 4096) :=
  b6r1_03bba_gOddSeg 2 5848 1024 (by decide) 24096 4096 (by decide)
    b6r1_03bba_od2_g1_boxes rfl b6r1_03bba_od2_g1_ok

private theorem b6r1_03bba_od3_g0_0 :
    b6r1_03bba_odBoxOk 3
      ⟨9380, 9389, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_g0_1 :
    b6r1_03bba_odBoxOk 3
      ⟨9389, 9398, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_g0_2 :
    b6r1_03bba_odBoxOk 3
      ⟨9398, 9407, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_g0_3 :
    b6r1_03bba_odBoxOk 3
      ⟨9407, 9416, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_g0_4 :
    b6r1_03bba_odBoxOk 3
      ⟨9416, 9425, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_g0_5 :
    b6r1_03bba_odBoxOk 3
      ⟨9425, 9434, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_g0_6 :
    b6r1_03bba_odBoxOk 3
      ⟨9434, 9443, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_g0_7 :
    b6r1_03bba_odBoxOk 3
      ⟨9443, 9452, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_g0_8 :
    b6r1_03bba_odBoxOk 3
      ⟨9452, 9461, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_g0_9 :
    b6r1_03bba_odBoxOk 3
      ⟨9461, 9470, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_g0_10 :
    b6r1_03bba_odBoxOk 3
      ⟨18940, 18949, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_g0_11 :
    b6r1_03bba_odBoxOk 3
      ⟨18949, 18958, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_g0_12 :
    b6r1_03bba_odBoxOk 3
      ⟨18958, 18967, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_g0_13 :
    b6r1_03bba_odBoxOk 3
      ⟨18967, 18976, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_g0_14 :
    b6r1_03bba_odBoxOk 3
      ⟨18976, 18985, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_g0_15 :
    b6r1_03bba_odBoxOk 3
      ⟨18985, 18994, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_g0_16 :
    b6r1_03bba_odBoxOk 3
      ⟨18994, 19003, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_g0_17 :
    b6r1_03bba_odBoxOk 3
      ⟨19003, 19012, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_g0_18 :
    b6r1_03bba_odBoxOk 3
      ⟨19012, 19021, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_g0_19 :
    b6r1_03bba_odBoxOk 3
      ⟨19021, 19030, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_g0_20 :
    b6r1_03bba_odBoxOk 3
      ⟨19030, 19039, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_g0_21 :
    b6r1_03bba_odBoxOk 3
      ⟨19039, 19048, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_g0_22 :
    b6r1_03bba_odBoxOk 3
      ⟨19048, 19057, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_g0_23 :
    b6r1_03bba_odBoxOk 3
      ⟨19057, 19066, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_g0_24 :
    b6r1_03bba_odBoxOk 3
      ⟨19066, 19075, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_g0_25 :
    b6r1_03bba_odBoxOk 3
      ⟨19075, 19084, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_g0_26 :
    b6r1_03bba_odBoxOk 3
      ⟨19084, 19093, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_g0_27 :
    b6r1_03bba_odBoxOk 3
      ⟨19093, 19111, 4096, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_g0_28 :
    b6r1_03bba_odBoxOk 3
      ⟨19111, 19129, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_g0_29 :
    b6r1_03bba_odBoxOk 3
      ⟨19129, 19147, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_g0_30 :
    b6r1_03bba_odBoxOk 3
      ⟨19147, 19165, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_g0_31 :
    b6r1_03bba_odBoxOk 3
      ⟨19165, 19183, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_g0_32 :
    b6r1_03bba_odBoxOk 3
      ⟨19183, 19201, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_g0_33 :
    b6r1_03bba_odBoxOk 3
      ⟨19201, 19219, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_g0_34 :
    b6r1_03bba_odBoxOk 3
      ⟨19219, 19237, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_g0_35 :
    b6r1_03bba_odBoxOk 3
      ⟨19237, 19255, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_g0_36 :
    b6r1_03bba_odBoxOk 3
      ⟨19255, 19291, 4096, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_g0_37 :
    b6r1_03bba_odBoxOk 3
      ⟨38582, 38627, 8192, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od3_g0_38 :
    b6r1_03bba_odBoxOk 3
      ⟨38627, 38672, 8192, 50, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r1_03bba_od3_g0_boxes : List OddFastBox :=
  [⟨9380, 9389, 2048, 50, 14, 1, false⟩, ⟨9389, 9398, 2048, 50, 14, 1, false⟩,
   ⟨9398, 9407, 2048, 50, 14, 1, false⟩, ⟨9407, 9416, 2048, 50, 14, 1, false⟩,
   ⟨9416, 9425, 2048, 50, 15, 1, false⟩, ⟨9425, 9434, 2048, 50, 15, 1, false⟩,
   ⟨9434, 9443, 2048, 50, 15, 1, false⟩, ⟨9443, 9452, 2048, 50, 16, 1, false⟩,
   ⟨9452, 9461, 2048, 50, 16, 1, false⟩, ⟨9461, 9470, 2048, 50, 16, 1, false⟩,
   ⟨18940, 18949, 4096, 50, 16, 1, false⟩, ⟨18949, 18958, 4096, 50, 16, 1, false⟩,
   ⟨18958, 18967, 4096, 50, 16, 1, false⟩, ⟨18967, 18976, 4096, 50, 16, 1, false⟩,
   ⟨18976, 18985, 4096, 50, 16, 1, false⟩, ⟨18985, 18994, 4096, 50, 16, 1, false⟩,
   ⟨18994, 19003, 4096, 50, 16, 1, false⟩, ⟨19003, 19012, 4096, 50, 16, 1, false⟩,
   ⟨19012, 19021, 4096, 50, 16, 1, false⟩, ⟨19021, 19030, 4096, 50, 16, 1, false⟩,
   ⟨19030, 19039, 4096, 50, 16, 1, false⟩, ⟨19039, 19048, 4096, 50, 16, 1, false⟩,
   ⟨19048, 19057, 4096, 50, 16, 1, false⟩, ⟨19057, 19066, 4096, 50, 16, 1, false⟩,
   ⟨19066, 19075, 4096, 50, 16, 1, false⟩, ⟨19075, 19084, 4096, 50, 16, 1, false⟩,
   ⟨19084, 19093, 4096, 50, 16, 1, false⟩, ⟨19093, 19111, 4096, 50, 18, 1, false⟩,
   ⟨19111, 19129, 4096, 50, 16, 1, false⟩, ⟨19129, 19147, 4096, 50, 16, 1, false⟩,
   ⟨19147, 19165, 4096, 50, 16, 1, false⟩, ⟨19165, 19183, 4096, 50, 15, 1, false⟩,
   ⟨19183, 19201, 4096, 50, 15, 1, false⟩, ⟨19201, 19219, 4096, 50, 14, 1, false⟩,
   ⟨19219, 19237, 4096, 50, 14, 1, false⟩, ⟨19237, 19255, 4096, 50, 14, 1, false⟩,
   ⟨19255, 19291, 4096, 44, 16, 1, false⟩, ⟨38582, 38627, 8192, 50, 14, 1, false⟩,
   ⟨38627, 38672, 8192, 50, 14, 1, false⟩]
private theorem b6r1_03bba_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_03bba_pPos b6r1_03bba_pNeg b6r1_03bba_pPosCol b6r1_03bba_pNegCol
      20729 20736 55880 55890 40000 3 48 1 38672 8192 9380 2048 b6r1_03bba_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od3_g0_38 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_03bba_od3_g0 :
    OnRect 20729 20736 55880 55890 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_03bba_alpha 48 1 3
        9380 2048 38672 8192) :=
  b6r1_03bba_gOddSeg 3 9380 2048 (by decide) 38672 8192 (by decide)
    b6r1_03bba_od3_g0_boxes rfl b6r1_03bba_od3_g0_ok

private theorem b6r1_03bba_od4_g0_0 :
    b6r1_03bba_odBoxOk 4
      ⟨3129, 3132, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od4_g0_1 :
    b6r1_03bba_odBoxOk 4
      ⟨3132, 3135, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od4_g0_2 :
    b6r1_03bba_odBoxOk 4
      ⟨3135, 3138, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od4_g0_3 :
    b6r1_03bba_odBoxOk 4
      ⟨3138, 3141, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od4_g0_4 :
    b6r1_03bba_odBoxOk 4
      ⟨3141, 3144, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od4_g0_5 :
    b6r1_03bba_odBoxOk 4
      ⟨3144, 3147, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od4_g0_6 :
    b6r1_03bba_odBoxOk 4
      ⟨3147, 3150, 512, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od4_g0_7 :
    b6r1_03bba_odBoxOk 4
      ⟨3150, 3153, 512, 48, 13, 1, false⟩ = true := by
  decide +kernel
private def b6r1_03bba_od4_g0_boxes : List OddFastBox :=
  [⟨3129, 3132, 512, 48, 14, 1, false⟩, ⟨3132, 3135, 512, 48, 15, 1, false⟩,
   ⟨3135, 3138, 512, 48, 15, 1, false⟩, ⟨3138, 3141, 512, 48, 15, 1, false⟩,
   ⟨3141, 3144, 512, 48, 15, 1, false⟩, ⟨3144, 3147, 512, 48, 14, 1, false⟩,
   ⟨3147, 3150, 512, 48, 13, 1, false⟩, ⟨3150, 3153, 512, 48, 13, 1, false⟩]
private theorem b6r1_03bba_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_03bba_pPos b6r1_03bba_pNeg b6r1_03bba_pPosCol b6r1_03bba_pNegCol
      20729 20736 55880 55890 40000 4 48 1 3153 512 3129 512 b6r1_03bba_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od4_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_03bba_od4_g0 :
    OnRect 20729 20736 55880 55890 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_03bba_alpha 48 1 4
        3129 512 3153 512) :=
  b6r1_03bba_gOddSeg 4 3129 512 (by decide) 3153 512 (by decide)
    b6r1_03bba_od4_g0_boxes rfl b6r1_03bba_od4_g0_ok

private theorem b6r1_03bba_od5_g0_0 :
    b6r1_03bba_odBoxOk 5
      ⟨6724, 6733, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od5_g0_1 :
    b6r1_03bba_odBoxOk 5
      ⟨6733, 6742, 1024, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od5_g0_2 :
    b6r1_03bba_odBoxOk 5
      ⟨13484, 13493, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od5_g0_3 :
    b6r1_03bba_odBoxOk 5
      ⟨13493, 13502, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od5_g0_4 :
    b6r1_03bba_odBoxOk 5
      ⟨13502, 13511, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od5_g0_5 :
    b6r1_03bba_odBoxOk 5
      ⟨13511, 13520, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od5_g0_6 :
    b6r1_03bba_odBoxOk 5
      ⟨13520, 13529, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od5_g0_7 :
    b6r1_03bba_odBoxOk 5
      ⟨13529, 13538, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od5_g0_8 :
    b6r1_03bba_odBoxOk 5
      ⟨13538, 13547, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od5_g0_9 :
    b6r1_03bba_odBoxOk 5
      ⟨13547, 13556, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od5_g0_10 :
    b6r1_03bba_odBoxOk 5
      ⟨13556, 13565, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od5_g0_11 :
    b6r1_03bba_odBoxOk 5
      ⟨13565, 13574, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od5_g0_12 :
    b6r1_03bba_odBoxOk 5
      ⟨13574, 13583, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od5_g0_13 :
    b6r1_03bba_odBoxOk 5
      ⟨13583, 13592, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od5_g0_14 :
    b6r1_03bba_odBoxOk 5
      ⟨13592, 13601, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od5_g0_15 :
    b6r1_03bba_odBoxOk 5
      ⟨13601, 13610, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od5_g0_16 :
    b6r1_03bba_odBoxOk 5
      ⟨13610, 13619, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od5_g0_17 :
    b6r1_03bba_odBoxOk 5
      ⟨13619, 13637, 2048, 42, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od5_g0_18 :
    b6r1_03bba_odBoxOk 5
      ⟨13637, 13655, 2048, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od5_g0_19 :
    b6r1_03bba_odBoxOk 5
      ⟨13655, 13673, 2048, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od5_g0_20 :
    b6r1_03bba_odBoxOk 5
      ⟨13673, 13691, 2048, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od5_g0_21 :
    b6r1_03bba_odBoxOk 5
      ⟨13691, 13709, 2048, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od5_g0_22 :
    b6r1_03bba_odBoxOk 5
      ⟨27418, 27445, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od5_g0_23 :
    b6r1_03bba_odBoxOk 5
      ⟨27445, 27472, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r1_03bba_od5_g0_boxes : List OddFastBox :=
  [⟨6724, 6733, 1024, 42, 15, 1, false⟩, ⟨6733, 6742, 1024, 42, 16, 1, false⟩,
   ⟨13484, 13493, 2048, 48, 14, 1, false⟩, ⟨13493, 13502, 2048, 48, 14, 1, false⟩,
   ⟨13502, 13511, 2048, 48, 14, 1, false⟩, ⟨13511, 13520, 2048, 48, 14, 1, false⟩,
   ⟨13520, 13529, 2048, 48, 14, 1, false⟩, ⟨13529, 13538, 2048, 48, 14, 1, false⟩,
   ⟨13538, 13547, 2048, 48, 14, 1, false⟩, ⟨13547, 13556, 2048, 48, 14, 1, false⟩,
   ⟨13556, 13565, 2048, 48, 14, 1, false⟩, ⟨13565, 13574, 2048, 48, 14, 1, false⟩,
   ⟨13574, 13583, 2048, 48, 14, 1, false⟩, ⟨13583, 13592, 2048, 48, 14, 1, false⟩,
   ⟨13592, 13601, 2048, 48, 14, 1, false⟩, ⟨13601, 13610, 2048, 48, 14, 1, false⟩,
   ⟨13610, 13619, 2048, 48, 14, 1, false⟩, ⟨13619, 13637, 2048, 42, 17, 1, false⟩,
   ⟨13637, 13655, 2048, 42, 16, 1, false⟩, ⟨13655, 13673, 2048, 42, 15, 1, false⟩,
   ⟨13673, 13691, 2048, 42, 15, 1, false⟩, ⟨13691, 13709, 2048, 42, 14, 1, false⟩,
   ⟨27418, 27445, 4096, 48, 14, 1, false⟩, ⟨27445, 27472, 4096, 48, 14, 1, false⟩]
private theorem b6r1_03bba_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_03bba_pPos b6r1_03bba_pNeg b6r1_03bba_pPosCol b6r1_03bba_pNegCol
      20729 20736 55880 55890 40000 5 48 1 27472 4096 6724 1024 b6r1_03bba_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od5_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od5_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od5_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od5_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od5_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od5_g0_23 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_03bba_od5_g0 :
    OnRect 20729 20736 55880 55890 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_03bba_alpha 48 1 5
        6724 1024 27472 4096) :=
  b6r1_03bba_gOddSeg 5 6724 1024 (by decide) 27472 4096 (by decide)
    b6r1_03bba_od5_g0_boxes rfl b6r1_03bba_od5_g0_ok

private theorem b6r1_03bba_od5_g1_0 :
    b6r1_03bba_odBoxOk 5
      ⟨7219, 7228, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od5_g1_1 :
    b6r1_03bba_odBoxOk 5
      ⟨7228, 7237, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od5_g1_2 :
    b6r1_03bba_odBoxOk 5
      ⟨7237, 7246, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od5_g1_3 :
    b6r1_03bba_odBoxOk 5
      ⟨7246, 7255, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od5_g1_4 :
    b6r1_03bba_odBoxOk 5
      ⟨7255, 7264, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od5_g1_5 :
    b6r1_03bba_odBoxOk 5
      ⟨7264, 7273, 1024, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od5_g1_6 :
    b6r1_03bba_odBoxOk 5
      ⟨7273, 7282, 1024, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od5_g1_7 :
    b6r1_03bba_odBoxOk 5
      ⟨7282, 7291, 1024, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od5_g1_8 :
    b6r1_03bba_odBoxOk 5
      ⟨7291, 7300, 1024, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od5_g1_9 :
    b6r1_03bba_odBoxOk 5
      ⟨7300, 7309, 1024, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od5_g1_10 :
    b6r1_03bba_odBoxOk 5
      ⟨7309, 7318, 1024, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od5_g1_11 :
    b6r1_03bba_odBoxOk 5
      ⟨7318, 7327, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od5_g1_12 :
    b6r1_03bba_odBoxOk 5
      ⟨7327, 7336, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od5_g1_13 :
    b6r1_03bba_odBoxOk 5
      ⟨7336, 7345, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od5_g1_14 :
    b6r1_03bba_odBoxOk 5
      ⟨7345, 7354, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od5_g1_15 :
    b6r1_03bba_odBoxOk 5
      ⟨7354, 7363, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r1_03bba_od5_g1_boxes : List OddFastBox :=
  [⟨7219, 7228, 1024, 41, 14, 1, false⟩, ⟨7228, 7237, 1024, 41, 14, 1, false⟩,
   ⟨7237, 7246, 1024, 41, 14, 1, false⟩, ⟨7246, 7255, 1024, 41, 14, 1, false⟩,
   ⟨7255, 7264, 1024, 41, 14, 1, false⟩, ⟨7264, 7273, 1024, 41, 15, 1, false⟩,
   ⟨7273, 7282, 1024, 41, 15, 1, false⟩, ⟨7282, 7291, 1024, 41, 15, 1, false⟩,
   ⟨7291, 7300, 1024, 41, 15, 1, false⟩, ⟨7300, 7309, 1024, 41, 15, 1, false⟩,
   ⟨7309, 7318, 1024, 41, 15, 1, false⟩, ⟨7318, 7327, 1024, 41, 14, 1, false⟩,
   ⟨7327, 7336, 1024, 41, 14, 1, false⟩, ⟨7336, 7345, 1024, 41, 14, 1, false⟩,
   ⟨7345, 7354, 1024, 41, 14, 1, false⟩, ⟨7354, 7363, 1024, 41, 14, 1, false⟩]
private theorem b6r1_03bba_od5_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_03bba_pPos b6r1_03bba_pNeg b6r1_03bba_pPosCol b6r1_03bba_pNegCol
      20729 20736 55880 55890 40000 5 48 1 7363 1024 7219 1024 b6r1_03bba_od5_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od5_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od5_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od5_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od5_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od5_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od5_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od5_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od5_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od5_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od5_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od5_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od5_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od5_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od5_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od5_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od5_g1_15 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_03bba_od5_g1 :
    OnRect 20729 20736 55880 55890 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_03bba_alpha 48 1 5
        7219 1024 7363 1024) :=
  b6r1_03bba_gOddSeg 5 7219 1024 (by decide) 7363 1024 (by decide)
    b6r1_03bba_od5_g1_boxes rfl b6r1_03bba_od5_g1_ok

private theorem b6r1_03bba_od6_g0_0 :
    b6r1_03bba_odBoxOk 6
      ⟨8109, 8113, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od6_g0_1 :
    b6r1_03bba_odBoxOk 6
      ⟨8113, 8117, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od6_g0_2 :
    b6r1_03bba_odBoxOk 6
      ⟨8117, 8121, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od6_g0_3 :
    b6r1_03bba_odBoxOk 6
      ⟨8121, 8125, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od6_g0_4 :
    b6r1_03bba_odBoxOk 6
      ⟨8125, 8133, 1024, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od6_g0_5 :
    b6r1_03bba_odBoxOk 6
      ⟨8133, 8141, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private def b6r1_03bba_od6_g0_boxes : List OddFastBox :=
  [⟨8109, 8113, 1024, 47, 13, 1, false⟩, ⟨8113, 8117, 1024, 47, 13, 1, false⟩,
   ⟨8117, 8121, 1024, 47, 13, 1, false⟩, ⟨8121, 8125, 1024, 47, 13, 1, false⟩,
   ⟨8125, 8133, 1024, 41, 15, 1, false⟩, ⟨8133, 8141, 1024, 41, 13, 1, false⟩]
private theorem b6r1_03bba_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_03bba_pPos b6r1_03bba_pNeg b6r1_03bba_pPosCol b6r1_03bba_pNegCol
      20729 20736 55880 55890 40000 6 48 1 8141 1024 8109 1024 b6r1_03bba_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od6_g0_5 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_03bba_od6_g0 :
    OnRect 20729 20736 55880 55890 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_03bba_alpha 48 1 6
        8109 1024 8141 1024) :=
  b6r1_03bba_gOddSeg 6 8109 1024 (by decide) 8141 1024 (by decide)
    b6r1_03bba_od6_g0_boxes rfl b6r1_03bba_od6_g0_ok

private theorem b6r1_03bba_od7_g0_0 :
    b6r1_03bba_odBoxOk 7
      ⟨4547, 4549, 512, 46, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od7_g0_1 :
    b6r1_03bba_odBoxOk 7
      ⟨4549, 4551, 512, 46, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od7_g0_2 :
    b6r1_03bba_odBoxOk 7
      ⟨4551, 4553, 512, 46, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od7_g0_3 :
    b6r1_03bba_odBoxOk 7
      ⟨4553, 4555, 512, 46, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r1_03bba_od7_g0_boxes : List OddFastBox :=
  [⟨4547, 4549, 512, 46, 14, 1, false⟩, ⟨4549, 4551, 512, 46, 14, 1, false⟩,
   ⟨4551, 4553, 512, 46, 14, 1, false⟩, ⟨4553, 4555, 512, 46, 14, 1, false⟩]
private theorem b6r1_03bba_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_03bba_pPos b6r1_03bba_pNeg b6r1_03bba_pPosCol b6r1_03bba_pNegCol
      20729 20736 55880 55890 40000 7 48 1 4555 512 4547 512 b6r1_03bba_od7_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od7_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od7_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od7_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od7_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_03bba_od7_g0 :
    OnRect 20729 20736 55880 55890 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_03bba_alpha 48 1 7
        4547 512 4555 512) :=
  b6r1_03bba_gOddSeg 7 4547 512 (by decide) 4555 512 (by decide)
    b6r1_03bba_od7_g0_boxes rfl b6r1_03bba_od7_g0_ok

private theorem b6r1_03bba_od8_g0_0 :
    b6r1_03bba_odBoxOk 8
      ⟨10387, 10395, 1024, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od8_g0_1 :
    b6r1_03bba_odBoxOk 8
      ⟨10395, 10403, 1024, 38, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od8_g0_2 :
    b6r1_03bba_odBoxOk 8
      ⟨10403, 10411, 1024, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bba_od8_g0_3 :
    b6r1_03bba_odBoxOk 8
      ⟨10411, 10419, 1024, 38, 12, 1, false⟩ = true := by
  decide +kernel
private def b6r1_03bba_od8_g0_boxes : List OddFastBox :=
  [⟨10387, 10395, 1024, 38, 13, 1, false⟩, ⟨10395, 10403, 1024, 38, 14, 1, false⟩,
   ⟨10403, 10411, 1024, 38, 13, 1, false⟩, ⟨10411, 10419, 1024, 38, 12, 1, false⟩]
private theorem b6r1_03bba_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r1_03bba_pPos b6r1_03bba_pNeg b6r1_03bba_pPosCol b6r1_03bba_pNegCol
      20729 20736 55880 55890 40000 8 48 1 10419 1024 10387 1024 b6r1_03bba_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od8_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od8_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r1_03bba_od8_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b6r1_03bba_od8_g0 :
    OnRect 20729 20736 55880 55890 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r1_03bba_alpha 48 1 8
        10387 1024 10419 1024) :=
  b6r1_03bba_gOddSeg 8 10387 1024 (by decide) 10419 1024 (by decide)
    b6r1_03bba_od8_g0_boxes rfl b6r1_03bba_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
