/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB6AS00baCore

/-!
# Tile-level gap boxes for `b6as_00ba` (windows the parent `pcp065` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b6as_00ba_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b6as_00ba_m11 b6as_00ba_m12 b6as_00ba_m22
      b6as_00ba_m11Col b6as_00ba_m12Col b6as_00ba_m22Col
      b6as_00ba_hsI b6as_00ba_hσI b6as_00ba_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 20722 20729 55680 55700 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6as_00ba_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6as_00ba_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b6as_00ba_m11 b6as_00ba_m12 b6as_00ba_m22
    b6as_00ba_m11Col b6as_00ba_m12Col b6as_00ba_m22Col
    (by decide) (by decide) (by decide) b6as_00ba_mat_ok
    b6as_00ba_m11Col_ok b6as_00ba_m12Col_ok b6as_00ba_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b6as_00ba_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b6as_00ba_pPos b6as_00ba_pNeg
      b6as_00ba_pPosCol b6as_00ba_pNegCol
      20722 20729 55680 55700 40000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 20722 20729 55680 55700 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6as_00ba_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b6as_00ba_δ0I.Mem s35_scale
      (((55680 + 55700 - (20722 + 20729) : ℤ) : ℝ) / ((2 * 40000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b6as_00ba_hδI.Mem s35_scale
      (((55700 - 55680 + (20729 - 20722) : ℤ) : ℝ) / ((2 * 40000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6as_00ba_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6as_00ba_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b6as_00ba_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b6as_00ba_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6as_00ba_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b6as_00ba_psi_ok
    b6as_00ba_pPosCol_ok b6as_00ba_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b6as_00ba_od0_g0_0 :
    b6as_00ba_odBoxOk 0
      ⟨384, 385, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od0_g0_1 :
    b6as_00ba_odBoxOk 0
      ⟨385, 386, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private def b6as_00ba_od0_g0_boxes : List OddFastBox :=
  [⟨384, 385, 128, 45, 14, 1, false⟩, ⟨385, 386, 128, 45, 11, 1, false⟩]
private theorem b6as_00ba_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6as_00ba_pPos b6as_00ba_pNeg b6as_00ba_pPosCol b6as_00ba_pNegCol
      20722 20729 55680 55700 40000 0 48 1 386 128 384 128 b6as_00ba_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6as_00ba_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00ba_od0_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6as_00ba_od0_g0 :
    OnRect 20722 20729 55680 55700 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6as_00ba_alpha 48 1 0
        384 128 386 128) :=
  b6as_00ba_gOddSeg 0 384 128 (by decide) 386 128 (by decide)
    b6as_00ba_od0_g0_boxes rfl b6as_00ba_od0_g0_ok

private theorem b6as_00ba_od1_g0_0 :
    b6as_00ba_odBoxOk 1
      ⟨256, 257, 128, 46, 20, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od1_g0_1 :
    b6as_00ba_odBoxOk 1
      ⟨257, 258, 128, 46, 10, 1, true⟩ = true := by
  decide +kernel
private def b6as_00ba_od1_g0_boxes : List OddFastBox :=
  [⟨256, 257, 128, 46, 20, 1, true⟩, ⟨257, 258, 128, 46, 10, 1, true⟩]
private theorem b6as_00ba_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6as_00ba_pPos b6as_00ba_pNeg b6as_00ba_pPosCol b6as_00ba_pNegCol
      20722 20729 55680 55700 40000 1 48 1 258 128 256 128 b6as_00ba_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6as_00ba_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00ba_od1_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6as_00ba_od1_g0 :
    OnRect 20722 20729 55680 55700 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6as_00ba_alpha 48 1 1
        256 128 258 128) :=
  b6as_00ba_gOddSeg 1 256 128 (by decide) 258 128 (by decide)
    b6as_00ba_od1_g0_boxes rfl b6as_00ba_od1_g0_ok

private theorem b6as_00ba_od2_g0_0 :
    b6as_00ba_odBoxOk 2
      ⟨1041, 1043, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od2_g0_1 :
    b6as_00ba_odBoxOk 2
      ⟨1043, 1045, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od2_g0_2 :
    b6as_00ba_odBoxOk 2
      ⟨1045, 1047, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od2_g0_3 :
    b6as_00ba_odBoxOk 2
      ⟨1047, 1049, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od2_g0_4 :
    b6as_00ba_odBoxOk 2
      ⟨1049, 1051, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od2_g0_5 :
    b6as_00ba_odBoxOk 2
      ⟨1051, 1053, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od2_g0_6 :
    b6as_00ba_odBoxOk 2
      ⟨1053, 1055, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od2_g0_7 :
    b6as_00ba_odBoxOk 2
      ⟨1055, 1057, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private def b6as_00ba_od2_g0_boxes : List OddFastBox :=
  [⟨1041, 1043, 256, 44, 15, 1, false⟩, ⟨1043, 1045, 256, 44, 15, 1, false⟩,
   ⟨1045, 1047, 256, 44, 15, 1, false⟩, ⟨1047, 1049, 256, 44, 15, 1, false⟩,
   ⟨1049, 1051, 256, 44, 15, 1, false⟩, ⟨1051, 1053, 256, 44, 15, 1, false⟩,
   ⟨1053, 1055, 256, 44, 15, 1, false⟩, ⟨1055, 1057, 256, 44, 15, 1, false⟩]
private theorem b6as_00ba_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6as_00ba_pPos b6as_00ba_pNeg b6as_00ba_pPosCol b6as_00ba_pNegCol
      20722 20729 55680 55700 40000 2 48 1 1057 256 1041 256 b6as_00ba_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6as_00ba_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00ba_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00ba_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00ba_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00ba_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00ba_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00ba_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00ba_od2_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem b6as_00ba_od2_g0 :
    OnRect 20722 20729 55680 55700 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6as_00ba_alpha 48 1 2
        1041 256 1057 256) :=
  b6as_00ba_gOddSeg 2 1041 256 (by decide) 1057 256 (by decide)
    b6as_00ba_od2_g0_boxes rfl b6as_00ba_od2_g0_ok

private theorem b6as_00ba_od3_g0_0 :
    b6as_00ba_odBoxOk 3
      ⟨4707, 4711, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od3_g0_1 :
    b6as_00ba_odBoxOk 3
      ⟨4711, 4715, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od3_g0_2 :
    b6as_00ba_odBoxOk 3
      ⟨4715, 4717, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od3_g0_3 :
    b6as_00ba_odBoxOk 3
      ⟨4717, 4719, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od3_g0_4 :
    b6as_00ba_odBoxOk 3
      ⟨4719, 4721, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od3_g0_5 :
    b6as_00ba_odBoxOk 3
      ⟨4721, 4723, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od3_g0_6 :
    b6as_00ba_odBoxOk 3
      ⟨4723, 4725, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od3_g0_7 :
    b6as_00ba_odBoxOk 3
      ⟨4725, 4727, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od3_g0_8 :
    b6as_00ba_odBoxOk 3
      ⟨4727, 4729, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od3_g0_9 :
    b6as_00ba_odBoxOk 3
      ⟨4729, 4731, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od3_g0_10 :
    b6as_00ba_odBoxOk 3
      ⟨4731, 4733, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od3_g0_11 :
    b6as_00ba_odBoxOk 3
      ⟨4733, 4735, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od3_g0_12 :
    b6as_00ba_odBoxOk 3
      ⟨4735, 4737, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od3_g0_13 :
    b6as_00ba_odBoxOk 3
      ⟨4737, 4739, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od3_g0_14 :
    b6as_00ba_odBoxOk 3
      ⟨4739, 4741, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od3_g0_15 :
    b6as_00ba_odBoxOk 3
      ⟨4741, 4743, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od3_g0_16 :
    b6as_00ba_odBoxOk 3
      ⟨4743, 4745, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od3_g0_17 :
    b6as_00ba_odBoxOk 3
      ⟨4745, 4747, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od3_g0_18 :
    b6as_00ba_odBoxOk 3
      ⟨4747, 4749, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od3_g0_19 :
    b6as_00ba_odBoxOk 3
      ⟨4749, 4753, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od3_g0_20 :
    b6as_00ba_odBoxOk 3
      ⟨4753, 4757, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od3_g0_21 :
    b6as_00ba_odBoxOk 3
      ⟨4757, 4761, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od3_g0_22 :
    b6as_00ba_odBoxOk 3
      ⟨4761, 4765, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od3_g0_23 :
    b6as_00ba_odBoxOk 3
      ⟨4765, 4771, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private def b6as_00ba_od3_g0_boxes : List OddFastBox :=
  [⟨4707, 4711, 1024, 50, 16, 1, false⟩, ⟨4711, 4715, 1024, 50, 16, 1, false⟩,
   ⟨4715, 4717, 1024, 50, 16, 1, false⟩, ⟨4717, 4719, 1024, 50, 16, 1, false⟩,
   ⟨4719, 4721, 1024, 50, 16, 1, false⟩, ⟨4721, 4723, 1024, 50, 16, 1, false⟩,
   ⟨4723, 4725, 1024, 50, 16, 1, false⟩, ⟨4725, 4727, 1024, 50, 16, 1, false⟩,
   ⟨4727, 4729, 1024, 50, 17, 1, false⟩, ⟨4729, 4731, 1024, 50, 17, 1, false⟩,
   ⟨4731, 4733, 1024, 50, 17, 1, false⟩, ⟨4733, 4735, 1024, 50, 17, 1, false⟩,
   ⟨4735, 4737, 1024, 50, 17, 1, false⟩, ⟨4737, 4739, 1024, 50, 17, 1, false⟩,
   ⟨4739, 4741, 1024, 50, 17, 1, false⟩, ⟨4741, 4743, 1024, 50, 16, 1, false⟩,
   ⟨4743, 4745, 1024, 50, 16, 1, false⟩, ⟨4745, 4747, 1024, 50, 16, 1, false⟩,
   ⟨4747, 4749, 1024, 50, 16, 1, false⟩, ⟨4749, 4753, 1024, 50, 18, 1, false⟩,
   ⟨4753, 4757, 1024, 50, 16, 1, false⟩, ⟨4757, 4761, 1024, 50, 16, 1, false⟩,
   ⟨4761, 4765, 1024, 50, 16, 1, false⟩, ⟨4765, 4771, 1024, 50, 18, 1, false⟩]
private theorem b6as_00ba_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6as_00ba_pPos b6as_00ba_pNeg b6as_00ba_pPosCol b6as_00ba_pNegCol
      20722 20729 55680 55700 40000 3 48 1 4771 1024 4707 1024 b6as_00ba_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6as_00ba_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00ba_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00ba_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00ba_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00ba_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00ba_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00ba_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00ba_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00ba_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00ba_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00ba_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00ba_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00ba_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00ba_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00ba_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00ba_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00ba_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00ba_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00ba_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00ba_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00ba_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00ba_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00ba_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00ba_od3_g0_23 <|
  checkOddSegFast_nil (by decide)

private theorem b6as_00ba_od3_g0 :
    OnRect 20722 20729 55680 55700 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6as_00ba_alpha 48 1 3
        4707 1024 4771 1024) :=
  b6as_00ba_gOddSeg 3 4707 1024 (by decide) 4771 1024 (by decide)
    b6as_00ba_od3_g0_boxes rfl b6as_00ba_od3_g0_ok

private theorem b6as_00ba_od5_g0_0 :
    b6as_00ba_odBoxOk 5
      ⟨836, 837, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od5_g0_1 :
    b6as_00ba_odBoxOk 5
      ⟨837, 838, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od5_g0_2 :
    b6as_00ba_odBoxOk 5
      ⟨838, 839, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00ba_od5_g0_3 :
    b6as_00ba_odBoxOk 5
      ⟨839, 840, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private def b6as_00ba_od5_g0_boxes : List OddFastBox :=
  [⟨836, 837, 128, 42, 15, 1, false⟩, ⟨837, 838, 128, 42, 15, 1, false⟩,
   ⟨838, 839, 128, 42, 15, 1, false⟩, ⟨839, 840, 128, 42, 14, 1, false⟩]
private theorem b6as_00ba_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6as_00ba_pPos b6as_00ba_pNeg b6as_00ba_pPosCol b6as_00ba_pNegCol
      20722 20729 55680 55700 40000 5 48 1 840 128 836 128 b6as_00ba_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6as_00ba_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00ba_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00ba_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00ba_od5_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b6as_00ba_od5_g0 :
    OnRect 20722 20729 55680 55700 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6as_00ba_alpha 48 1 5
        836 128 840 128) :=
  b6as_00ba_gOddSeg 5 836 128 (by decide) 840 128 (by decide)
    b6as_00ba_od5_g0_boxes rfl b6as_00ba_od5_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
