/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2B02aCore

/-!
# Tile-level gap boxes for `b6r2b_02a` (windows the parent `pcp012` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b6r2b_02a_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b6r2b_02a_m11 b6r2b_02a_m12 b6r2b_02a_m22
      b6r2b_02a_m11Col b6r2b_02a_m12Col b6r2b_02a_m22Col
      b6r2b_02a_hsI b6r2b_02a_hσI b6r2b_02a_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 20722 20729 55900 55920 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r2b_02a_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6r2b_02a_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b6r2b_02a_m11 b6r2b_02a_m12 b6r2b_02a_m22
    b6r2b_02a_m11Col b6r2b_02a_m12Col b6r2b_02a_m22Col
    (by decide) (by decide) (by decide) b6r2b_02a_mat_ok
    b6r2b_02a_m11Col_ok b6r2b_02a_m12Col_ok b6r2b_02a_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b6r2b_02a_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b6r2b_02a_pPos b6r2b_02a_pNeg
      b6r2b_02a_pPosCol b6r2b_02a_pNegCol
      20722 20729 55900 55920 40000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 20722 20729 55900 55920 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r2b_02a_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b6r2b_02a_δ0I.Mem s35_scale
      (((55900 + 55920 - (20722 + 20729) : ℤ) : ℝ) / ((2 * 40000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b6r2b_02a_hδI.Mem s35_scale
      (((55920 - 55900 + (20729 - 20722) : ℤ) : ℝ) / ((2 * 40000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r2b_02a_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r2b_02a_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b6r2b_02a_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b6r2b_02a_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6r2b_02a_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b6r2b_02a_psi_ok
    b6r2b_02a_pPosCol_ok b6r2b_02a_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b6r2b_02a_od0_g0_0 :
    b6r2b_02a_odBoxOk 0
      ⟨384, 385, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od0_g0_1 :
    b6r2b_02a_odBoxOk 0
      ⟨385, 386, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private def b6r2b_02a_od0_g0_boxes : List OddFastBox :=
  [⟨384, 385, 128, 45, 15, 1, false⟩, ⟨385, 386, 128, 45, 11, 1, false⟩]
private theorem b6r2b_02a_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r2b_02a_pPos b6r2b_02a_pNeg b6r2b_02a_pPosCol b6r2b_02a_pNegCol
      20722 20729 55900 55920 40000 0 48 1 386 128 384 128 b6r2b_02a_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od0_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6r2b_02a_od0_g0 :
    OnRect 20722 20729 55900 55920 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r2b_02a_alpha 48 1 0
        384 128 386 128) :=
  b6r2b_02a_gOddSeg 0 384 128 (by decide) 386 128 (by decide)
    b6r2b_02a_od0_g0_boxes rfl b6r2b_02a_od0_g0_ok

private theorem b6r2b_02a_od1_g0_0 :
    b6r2b_02a_odBoxOk 1
      ⟨256, 257, 128, 46, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od1_g0_1 :
    b6r2b_02a_odBoxOk 1
      ⟨257, 258, 128, 46, 10, 1, true⟩ = true := by
  decide +kernel
private def b6r2b_02a_od1_g0_boxes : List OddFastBox :=
  [⟨256, 257, 128, 46, 16, 4, true⟩, ⟨257, 258, 128, 46, 10, 1, true⟩]
private theorem b6r2b_02a_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r2b_02a_pPos b6r2b_02a_pNeg b6r2b_02a_pPosCol b6r2b_02a_pNegCol
      20722 20729 55900 55920 40000 1 48 1 258 128 256 128 b6r2b_02a_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od1_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6r2b_02a_od1_g0 :
    OnRect 20722 20729 55900 55920 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r2b_02a_alpha 48 1 1
        256 128 258 128) :=
  b6r2b_02a_gOddSeg 1 256 128 (by decide) 258 128 (by decide)
    b6r2b_02a_od1_g0_boxes rfl b6r2b_02a_od1_g0_ok

private theorem b6r2b_02a_od2_g0_0 :
    b6r2b_02a_odBoxOk 2
      ⟨4089, 4098, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od2_g0_1 :
    b6r2b_02a_odBoxOk 2
      ⟨4098, 4107, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od2_g0_2 :
    b6r2b_02a_odBoxOk 2
      ⟨4107, 4116, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od2_g0_3 :
    b6r2b_02a_odBoxOk 2
      ⟨4116, 4125, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od2_g0_4 :
    b6r2b_02a_odBoxOk 2
      ⟨4125, 4134, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od2_g0_5 :
    b6r2b_02a_odBoxOk 2
      ⟨4134, 4143, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od2_g0_6 :
    b6r2b_02a_odBoxOk 2
      ⟨4143, 4152, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od2_g0_7 :
    b6r2b_02a_odBoxOk 2
      ⟨4152, 4161, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od2_g0_8 :
    b6r2b_02a_odBoxOk 2
      ⟨4161, 4170, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od2_g0_9 :
    b6r2b_02a_odBoxOk 2
      ⟨4170, 4179, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od2_g0_10 :
    b6r2b_02a_odBoxOk 2
      ⟨4179, 4188, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od2_g0_11 :
    b6r2b_02a_odBoxOk 2
      ⟨4188, 4197, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od2_g0_12 :
    b6r2b_02a_odBoxOk 2
      ⟨4197, 4206, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od2_g0_13 :
    b6r2b_02a_odBoxOk 2
      ⟨4206, 4215, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od2_g0_14 :
    b6r2b_02a_odBoxOk 2
      ⟨4215, 4224, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od2_g0_15 :
    b6r2b_02a_odBoxOk 2
      ⟨4224, 4233, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r2b_02a_od2_g0_boxes : List OddFastBox :=
  [⟨4089, 4098, 1024, 45, 15, 1, false⟩, ⟨4098, 4107, 1024, 44, 15, 1, false⟩,
   ⟨4107, 4116, 1024, 44, 15, 1, false⟩, ⟨4116, 4125, 1024, 44, 15, 1, false⟩,
   ⟨4125, 4134, 1024, 44, 15, 1, false⟩, ⟨4134, 4143, 1024, 44, 15, 1, false⟩,
   ⟨4143, 4152, 1024, 44, 15, 1, false⟩, ⟨4152, 4161, 1024, 44, 15, 1, false⟩,
   ⟨4161, 4170, 1024, 44, 15, 1, false⟩, ⟨4170, 4179, 1024, 44, 15, 1, false⟩,
   ⟨4179, 4188, 1024, 44, 15, 1, false⟩, ⟨4188, 4197, 1024, 44, 15, 1, false⟩,
   ⟨4197, 4206, 1024, 44, 15, 1, false⟩, ⟨4206, 4215, 1024, 44, 14, 1, false⟩,
   ⟨4215, 4224, 1024, 44, 14, 1, false⟩, ⟨4224, 4233, 1024, 44, 14, 1, false⟩]
private theorem b6r2b_02a_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r2b_02a_pPos b6r2b_02a_pNeg b6r2b_02a_pPosCol b6r2b_02a_pNegCol
      20722 20729 55900 55920 40000 2 48 1 4233 1024 4089 1024 b6r2b_02a_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od2_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem b6r2b_02a_od2_g0 :
    OnRect 20722 20729 55900 55920 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r2b_02a_alpha 48 1 2
        4089 1024 4233 1024) :=
  b6r2b_02a_gOddSeg 2 4089 1024 (by decide) 4233 1024 (by decide)
    b6r2b_02a_od2_g0_boxes rfl b6r2b_02a_od2_g0_ok

private theorem b6r2b_02a_od3_g0_0 :
    b6r2b_02a_odBoxOk 3
      ⟨4664, 4671, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_g0_1 :
    b6r2b_02a_odBoxOk 3
      ⟨4671, 4678, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_g0_2 :
    b6r2b_02a_odBoxOk 3
      ⟨9356, 9363, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_g0_3 :
    b6r2b_02a_odBoxOk 3
      ⟨9363, 9370, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_g0_4 :
    b6r2b_02a_odBoxOk 3
      ⟨9370, 9377, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_g0_5 :
    b6r2b_02a_odBoxOk 3
      ⟨9377, 9384, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_g0_6 :
    b6r2b_02a_odBoxOk 3
      ⟨9384, 9391, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_g0_7 :
    b6r2b_02a_odBoxOk 3
      ⟨9391, 9398, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_g0_8 :
    b6r2b_02a_odBoxOk 3
      ⟨9398, 9405, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_g0_9 :
    b6r2b_02a_odBoxOk 3
      ⟨9405, 9412, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_g0_10 :
    b6r2b_02a_odBoxOk 3
      ⟨9412, 9419, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_g0_11 :
    b6r2b_02a_odBoxOk 3
      ⟨9419, 9426, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_g0_12 :
    b6r2b_02a_odBoxOk 3
      ⟨9426, 9433, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_g0_13 :
    b6r2b_02a_odBoxOk 3
      ⟨9433, 9440, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_g0_14 :
    b6r2b_02a_odBoxOk 3
      ⟨9440, 9447, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_g0_15 :
    b6r2b_02a_odBoxOk 3
      ⟨9447, 9454, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_g0_16 :
    b6r2b_02a_odBoxOk 3
      ⟨9454, 9461, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_g0_17 :
    b6r2b_02a_odBoxOk 3
      ⟨9461, 9475, 2048, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_g0_18 :
    b6r2b_02a_odBoxOk 3
      ⟨9475, 9489, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_g0_19 :
    b6r2b_02a_odBoxOk 3
      ⟨9489, 9503, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_g0_20 :
    b6r2b_02a_odBoxOk 3
      ⟨9503, 9517, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_g0_21 :
    b6r2b_02a_odBoxOk 3
      ⟨9517, 9531, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_g0_22 :
    b6r2b_02a_odBoxOk 3
      ⟨19062, 19083, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od3_g0_23 :
    b6r2b_02a_odBoxOk 3
      ⟨19083, 19104, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r2b_02a_od3_g0_boxes : List OddFastBox :=
  [⟨4664, 4671, 1024, 50, 16, 1, false⟩, ⟨4671, 4678, 1024, 50, 16, 1, false⟩,
   ⟨9356, 9363, 2048, 50, 14, 1, false⟩, ⟨9363, 9370, 2048, 50, 14, 1, false⟩,
   ⟨9370, 9377, 2048, 50, 14, 1, false⟩, ⟨9377, 9384, 2048, 50, 15, 1, false⟩,
   ⟨9384, 9391, 2048, 50, 15, 1, false⟩, ⟨9391, 9398, 2048, 50, 15, 1, false⟩,
   ⟨9398, 9405, 2048, 50, 15, 1, false⟩, ⟨9405, 9412, 2048, 50, 15, 1, false⟩,
   ⟨9412, 9419, 2048, 50, 15, 1, false⟩, ⟨9419, 9426, 2048, 50, 15, 1, false⟩,
   ⟨9426, 9433, 2048, 50, 15, 1, false⟩, ⟨9433, 9440, 2048, 50, 15, 1, false⟩,
   ⟨9440, 9447, 2048, 50, 15, 1, false⟩, ⟨9447, 9454, 2048, 50, 15, 1, false⟩,
   ⟨9454, 9461, 2048, 50, 15, 1, false⟩, ⟨9461, 9475, 2048, 50, 18, 1, false⟩,
   ⟨9475, 9489, 2048, 50, 16, 1, false⟩, ⟨9489, 9503, 2048, 50, 16, 1, false⟩,
   ⟨9503, 9517, 2048, 50, 15, 1, false⟩, ⟨9517, 9531, 2048, 50, 15, 1, false⟩,
   ⟨19062, 19083, 4096, 50, 14, 1, false⟩, ⟨19083, 19104, 4096, 50, 14, 1, false⟩]
private theorem b6r2b_02a_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r2b_02a_pPos b6r2b_02a_pNeg b6r2b_02a_pPosCol b6r2b_02a_pNegCol
      20722 20729 55900 55920 40000 3 48 1 19104 4096 4664 1024 b6r2b_02a_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od3_g0_23 <|
  checkOddSegFast_nil (by decide)

private theorem b6r2b_02a_od3_g0 :
    OnRect 20722 20729 55900 55920 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r2b_02a_alpha 48 1 3
        4664 1024 19104 4096) :=
  b6r2b_02a_gOddSeg 3 4664 1024 (by decide) 19104 4096 (by decide)
    b6r2b_02a_od3_g0_boxes rfl b6r2b_02a_od3_g0_ok

private theorem b6r2b_02a_od4_g0_0 :
    b6r2b_02a_odBoxOk 4
      ⟨785, 786, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od4_g0_1 :
    b6r2b_02a_odBoxOk 4
      ⟨786, 787, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od4_g0_2 :
    b6r2b_02a_odBoxOk 4
      ⟨787, 788, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od4_g0_3 :
    b6r2b_02a_odBoxOk 4
      ⟨788, 789, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private def b6r2b_02a_od4_g0_boxes : List OddFastBox :=
  [⟨785, 786, 128, 42, 14, 1, false⟩, ⟨786, 787, 128, 42, 14, 1, false⟩,
   ⟨787, 788, 128, 42, 13, 1, false⟩, ⟨788, 789, 128, 42, 13, 1, false⟩]
private theorem b6r2b_02a_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r2b_02a_pPos b6r2b_02a_pNeg b6r2b_02a_pPosCol b6r2b_02a_pNegCol
      20722 20729 55900 55920 40000 4 48 1 789 128 785 128 b6r2b_02a_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od4_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b6r2b_02a_od4_g0 :
    OnRect 20722 20729 55900 55920 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r2b_02a_alpha 48 1 4
        785 128 789 128) :=
  b6r2b_02a_gOddSeg 4 785 128 (by decide) 789 128 (by decide)
    b6r2b_02a_od4_g0_boxes rfl b6r2b_02a_od4_g0_ok

private theorem b6r2b_02a_od5_g0_0 :
    b6r2b_02a_odBoxOk 5
      ⟨3551, 3555, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od5_g0_1 :
    b6r2b_02a_odBoxOk 5
      ⟨3555, 3559, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od5_g0_2 :
    b6r2b_02a_odBoxOk 5
      ⟨3559, 3563, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02a_od5_g0_3 :
    b6r2b_02a_odBoxOk 5
      ⟨3563, 3567, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private def b6r2b_02a_od5_g0_boxes : List OddFastBox :=
  [⟨3551, 3555, 512, 42, 13, 1, false⟩, ⟨3555, 3559, 512, 42, 13, 1, false⟩,
   ⟨3559, 3563, 512, 42, 13, 1, false⟩, ⟨3563, 3567, 512, 42, 13, 1, false⟩]
private theorem b6r2b_02a_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r2b_02a_pPos b6r2b_02a_pNeg b6r2b_02a_pPosCol b6r2b_02a_pNegCol
      20722 20729 55900 55920 40000 5 48 1 3567 512 3551 512 b6r2b_02a_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2b_02a_od5_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b6r2b_02a_od5_g0 :
    OnRect 20722 20729 55900 55920 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r2b_02a_alpha 48 1 5
        3551 512 3567 512) :=
  b6r2b_02a_gOddSeg 5 3551 512 (by decide) 3567 512 (by decide)
    b6r2b_02a_od5_g0_boxes rfl b6r2b_02a_od5_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
