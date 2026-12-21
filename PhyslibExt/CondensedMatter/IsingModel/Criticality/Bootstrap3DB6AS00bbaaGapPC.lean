/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB6AS00bbaaCore

/-!
# Tile-level gap boxes for `b6as_00bbaa` (windows the parent `pcp065` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b6as_00bbaa_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b6as_00bbaa_m11 b6as_00bbaa_m12 b6as_00bbaa_m22
      b6as_00bbaa_m11Col b6as_00bbaa_m12Col b6as_00bbaa_m22Col
      b6as_00bbaa_hsI b6as_00bbaa_hσI b6as_00bbaa_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 41458 41465 111360 111380 80000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6as_00bbaa_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6as_00bbaa_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b6as_00bbaa_m11 b6as_00bbaa_m12 b6as_00bbaa_m22
    b6as_00bbaa_m11Col b6as_00bbaa_m12Col b6as_00bbaa_m22Col
    (by decide) (by decide) (by decide) b6as_00bbaa_mat_ok
    b6as_00bbaa_m11Col_ok b6as_00bbaa_m12Col_ok b6as_00bbaa_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b6as_00bbaa_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b6as_00bbaa_pPos b6as_00bbaa_pNeg
      b6as_00bbaa_pPosCol b6as_00bbaa_pNegCol
      41458 41465 111360 111380 80000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 41458 41465 111360 111380 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6as_00bbaa_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b6as_00bbaa_δ0I.Mem s35_scale
      (((111360 + 111380 - (41458 + 41465) : ℤ) : ℝ) / ((2 * 80000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b6as_00bbaa_hδI.Mem s35_scale
      (((111380 - 111360 + (41465 - 41458) : ℤ) : ℝ) / ((2 * 80000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6as_00bbaa_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6as_00bbaa_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b6as_00bbaa_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b6as_00bbaa_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6as_00bbaa_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b6as_00bbaa_psi_ok
    b6as_00bbaa_pPosCol_ok b6as_00bbaa_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b6as_00bbaa_od0_g0_0 :
    b6as_00bbaa_odBoxOk 0
      ⟨384, 385, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaa_od0_g0_1 :
    b6as_00bbaa_odBoxOk 0
      ⟨385, 386, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private def b6as_00bbaa_od0_g0_boxes : List OddFastBox :=
  [⟨384, 385, 128, 45, 15, 1, false⟩, ⟨385, 386, 128, 45, 11, 1, false⟩]
private theorem b6as_00bbaa_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6as_00bbaa_pPos b6as_00bbaa_pNeg b6as_00bbaa_pPosCol b6as_00bbaa_pNegCol
      41458 41465 111360 111380 80000 0 48 1 386 128 384 128 b6as_00bbaa_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od0_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6as_00bbaa_od0_g0 :
    OnRect 41458 41465 111360 111380 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6as_00bbaa_alpha 48 1 0
        384 128 386 128) :=
  b6as_00bbaa_gOddSeg 0 384 128 (by decide) 386 128 (by decide)
    b6as_00bbaa_od0_g0_boxes rfl b6as_00bbaa_od0_g0_ok

private theorem b6as_00bbaa_od1_g0_0 :
    b6as_00bbaa_odBoxOk 1
      ⟨256, 257, 128, 46, 17, 4, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbaa_od1_g0_1 :
    b6as_00bbaa_odBoxOk 1
      ⟨257, 258, 128, 46, 10, 1, true⟩ = true := by
  decide +kernel
private def b6as_00bbaa_od1_g0_boxes : List OddFastBox :=
  [⟨256, 257, 128, 46, 17, 4, true⟩, ⟨257, 258, 128, 46, 10, 1, true⟩]
private theorem b6as_00bbaa_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6as_00bbaa_pPos b6as_00bbaa_pNeg b6as_00bbaa_pPosCol b6as_00bbaa_pNegCol
      41458 41465 111360 111380 80000 1 48 1 258 128 256 128 b6as_00bbaa_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od1_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6as_00bbaa_od1_g0 :
    OnRect 41458 41465 111360 111380 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6as_00bbaa_alpha 48 1 1
        256 128 258 128) :=
  b6as_00bbaa_gOddSeg 1 256 128 (by decide) 258 128 (by decide)
    b6as_00bbaa_od1_g0_boxes rfl b6as_00bbaa_od1_g0_ok

private theorem b6as_00bbaa_od2_g0_0 :
    b6as_00bbaa_odBoxOk 2
      ⟨1041, 1043, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaa_od2_g0_1 :
    b6as_00bbaa_odBoxOk 2
      ⟨1043, 1045, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaa_od2_g0_2 :
    b6as_00bbaa_odBoxOk 2
      ⟨1045, 1046, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaa_od2_g0_3 :
    b6as_00bbaa_odBoxOk 2
      ⟨1046, 1047, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaa_od2_g0_4 :
    b6as_00bbaa_odBoxOk 2
      ⟨1047, 1048, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaa_od2_g0_5 :
    b6as_00bbaa_odBoxOk 2
      ⟨1048, 1049, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaa_od2_g0_6 :
    b6as_00bbaa_odBoxOk 2
      ⟨1049, 1051, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaa_od2_g0_7 :
    b6as_00bbaa_odBoxOk 2
      ⟨1051, 1053, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaa_od2_g0_8 :
    b6as_00bbaa_odBoxOk 2
      ⟨1053, 1055, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaa_od2_g0_9 :
    b6as_00bbaa_odBoxOk 2
      ⟨1055, 1057, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private def b6as_00bbaa_od2_g0_boxes : List OddFastBox :=
  [⟨1041, 1043, 256, 44, 16, 1, false⟩, ⟨1043, 1045, 256, 44, 17, 1, false⟩,
   ⟨1045, 1046, 256, 50, 15, 1, false⟩, ⟨1046, 1047, 256, 50, 15, 1, false⟩,
   ⟨1047, 1048, 256, 50, 15, 1, false⟩, ⟨1048, 1049, 256, 50, 15, 1, false⟩,
   ⟨1049, 1051, 256, 44, 17, 1, false⟩, ⟨1051, 1053, 256, 44, 16, 1, false⟩,
   ⟨1053, 1055, 256, 44, 15, 1, false⟩, ⟨1055, 1057, 256, 44, 15, 1, false⟩]
private theorem b6as_00bbaa_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6as_00bbaa_pPos b6as_00bbaa_pNeg b6as_00bbaa_pPosCol b6as_00bbaa_pNegCol
      41458 41465 111360 111380 80000 2 48 1 1057 256 1041 256 b6as_00bbaa_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od2_g0_9 <|
  checkOddSegFast_nil (by decide)

private theorem b6as_00bbaa_od2_g0 :
    OnRect 41458 41465 111360 111380 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6as_00bbaa_alpha 48 1 2
        1041 256 1057 256) :=
  b6as_00bbaa_gOddSeg 2 1041 256 (by decide) 1057 256 (by decide)
    b6as_00bbaa_od2_g0_boxes rfl b6as_00bbaa_od2_g0_ok

private theorem b6as_00bbaa_od3_g0_0 :
    b6as_00bbaa_odBoxOk 3
      ⟨4707, 4711, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaa_od3_g0_1 :
    b6as_00bbaa_odBoxOk 3
      ⟨4711, 4715, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaa_od3_g0_2 :
    b6as_00bbaa_odBoxOk 3
      ⟨4715, 4719, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaa_od3_g0_3 :
    b6as_00bbaa_odBoxOk 3
      ⟨4719, 4721, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaa_od3_g0_4 :
    b6as_00bbaa_odBoxOk 3
      ⟨4721, 4723, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaa_od3_g0_5 :
    b6as_00bbaa_odBoxOk 3
      ⟨4723, 4725, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaa_od3_g0_6 :
    b6as_00bbaa_odBoxOk 3
      ⟨4725, 4727, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaa_od3_g0_7 :
    b6as_00bbaa_odBoxOk 3
      ⟨4727, 4729, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaa_od3_g0_8 :
    b6as_00bbaa_odBoxOk 3
      ⟨4729, 4731, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaa_od3_g0_9 :
    b6as_00bbaa_odBoxOk 3
      ⟨4731, 4733, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaa_od3_g0_10 :
    b6as_00bbaa_odBoxOk 3
      ⟨4733, 4735, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaa_od3_g0_11 :
    b6as_00bbaa_odBoxOk 3
      ⟨4735, 4737, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaa_od3_g0_12 :
    b6as_00bbaa_odBoxOk 3
      ⟨4737, 4739, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaa_od3_g0_13 :
    b6as_00bbaa_odBoxOk 3
      ⟨4739, 4741, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaa_od3_g0_14 :
    b6as_00bbaa_odBoxOk 3
      ⟨4741, 4743, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaa_od3_g0_15 :
    b6as_00bbaa_odBoxOk 3
      ⟨4743, 4745, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaa_od3_g0_16 :
    b6as_00bbaa_odBoxOk 3
      ⟨4745, 4747, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaa_od3_g0_17 :
    b6as_00bbaa_odBoxOk 3
      ⟨4747, 4749, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaa_od3_g0_18 :
    b6as_00bbaa_odBoxOk 3
      ⟨4749, 4753, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaa_od3_g0_19 :
    b6as_00bbaa_odBoxOk 3
      ⟨4753, 4757, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaa_od3_g0_20 :
    b6as_00bbaa_odBoxOk 3
      ⟨4757, 4761, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaa_od3_g0_21 :
    b6as_00bbaa_odBoxOk 3
      ⟨4761, 4765, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaa_od3_g0_22 :
    b6as_00bbaa_odBoxOk 3
      ⟨4765, 4771, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private def b6as_00bbaa_od3_g0_boxes : List OddFastBox :=
  [⟨4707, 4711, 1024, 50, 16, 1, false⟩, ⟨4711, 4715, 1024, 50, 16, 1, false⟩,
   ⟨4715, 4719, 1024, 50, 18, 1, false⟩, ⟨4719, 4721, 1024, 50, 16, 1, false⟩,
   ⟨4721, 4723, 1024, 50, 16, 1, false⟩, ⟨4723, 4725, 1024, 50, 16, 1, false⟩,
   ⟨4725, 4727, 1024, 50, 16, 1, false⟩, ⟨4727, 4729, 1024, 50, 16, 1, false⟩,
   ⟨4729, 4731, 1024, 50, 16, 1, false⟩, ⟨4731, 4733, 1024, 50, 16, 1, false⟩,
   ⟨4733, 4735, 1024, 50, 16, 1, false⟩, ⟨4735, 4737, 1024, 50, 16, 1, false⟩,
   ⟨4737, 4739, 1024, 50, 16, 1, false⟩, ⟨4739, 4741, 1024, 50, 16, 1, false⟩,
   ⟨4741, 4743, 1024, 50, 16, 1, false⟩, ⟨4743, 4745, 1024, 50, 16, 1, false⟩,
   ⟨4745, 4747, 1024, 50, 16, 1, false⟩, ⟨4747, 4749, 1024, 50, 16, 1, false⟩,
   ⟨4749, 4753, 1024, 50, 18, 1, false⟩, ⟨4753, 4757, 1024, 50, 16, 1, false⟩,
   ⟨4757, 4761, 1024, 50, 16, 1, false⟩, ⟨4761, 4765, 1024, 50, 16, 1, false⟩,
   ⟨4765, 4771, 1024, 50, 17, 1, false⟩]
private theorem b6as_00bbaa_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6as_00bbaa_pPos b6as_00bbaa_pNeg b6as_00bbaa_pPosCol b6as_00bbaa_pNegCol
      41458 41465 111360 111380 80000 3 48 1 4771 1024 4707 1024 b6as_00bbaa_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od3_g0_22 <|
  checkOddSegFast_nil (by decide)

private theorem b6as_00bbaa_od3_g0 :
    OnRect 41458 41465 111360 111380 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6as_00bbaa_alpha 48 1 3
        4707 1024 4771 1024) :=
  b6as_00bbaa_gOddSeg 3 4707 1024 (by decide) 4771 1024 (by decide)
    b6as_00bbaa_od3_g0_boxes rfl b6as_00bbaa_od3_g0_ok

private theorem b6as_00bbaa_od5_g0_0 :
    b6as_00bbaa_odBoxOk 5
      ⟨1672, 1673, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaa_od5_g0_1 :
    b6as_00bbaa_odBoxOk 5
      ⟨1673, 1674, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaa_od5_g0_2 :
    b6as_00bbaa_odBoxOk 5
      ⟨1674, 1675, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaa_od5_g0_3 :
    b6as_00bbaa_odBoxOk 5
      ⟨1675, 1676, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaa_od5_g0_4 :
    b6as_00bbaa_odBoxOk 5
      ⟨1676, 1677, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaa_od5_g0_5 :
    b6as_00bbaa_odBoxOk 5
      ⟨1677, 1678, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaa_od5_g0_6 :
    b6as_00bbaa_odBoxOk 5
      ⟨1678, 1679, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbaa_od5_g0_7 :
    b6as_00bbaa_odBoxOk 5
      ⟨1679, 1680, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private def b6as_00bbaa_od5_g0_boxes : List OddFastBox :=
  [⟨1672, 1673, 256, 48, 14, 1, false⟩, ⟨1673, 1674, 256, 48, 14, 1, false⟩,
   ⟨1674, 1675, 256, 48, 14, 1, false⟩, ⟨1675, 1676, 256, 48, 14, 1, false⟩,
   ⟨1676, 1677, 256, 48, 14, 1, false⟩, ⟨1677, 1678, 256, 48, 14, 1, false⟩,
   ⟨1678, 1679, 256, 48, 14, 1, false⟩, ⟨1679, 1680, 256, 48, 14, 1, false⟩]
private theorem b6as_00bbaa_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6as_00bbaa_pPos b6as_00bbaa_pNeg b6as_00bbaa_pPosCol b6as_00bbaa_pNegCol
      41458 41465 111360 111380 80000 5 48 1 1680 256 1672 256 b6as_00bbaa_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6as_00bbaa_od5_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem b6as_00bbaa_od5_g0 :
    OnRect 41458 41465 111360 111380 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6as_00bbaa_alpha 48 1 5
        1672 256 1680 256) :=
  b6as_00bbaa_gOddSeg 5 1672 256 (by decide) 1680 256 (by decide)
    b6as_00bbaa_od5_g0_boxes rfl b6as_00bbaa_od5_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
