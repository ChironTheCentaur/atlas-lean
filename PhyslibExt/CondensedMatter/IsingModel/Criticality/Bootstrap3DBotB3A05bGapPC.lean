/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A05bCore

/-!
# Tile-level gap boxes for `b3a_05b` (windows the parent `pcp066` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b3a_05b_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b3a_05b_m11 b3a_05b_m12 b3a_05b_m22
      b3a_05b_m11Col b3a_05b_m12Col b3a_05b_m22Col
      b3a_05b_hsI b3a_05b_hσI b3a_05b_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2585 2592 6165 6180 5000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b3a_05b_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b3a_05b_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b3a_05b_m11 b3a_05b_m12 b3a_05b_m22
    b3a_05b_m11Col b3a_05b_m12Col b3a_05b_m22Col
    (by decide) (by decide) (by decide) b3a_05b_mat_ok
    b3a_05b_m11Col_ok b3a_05b_m12Col_ok b3a_05b_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b3a_05b_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b3a_05b_pPos b3a_05b_pNeg
      b3a_05b_pPosCol b3a_05b_pNegCol
      2585 2592 6165 6180 5000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2585 2592 6165 6180 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3a_05b_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b3a_05b_δ0I.Mem s35_scale
      (((6165 + 6180 - (2585 + 2592) : ℤ) : ℝ) / ((2 * 5000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b3a_05b_hδI.Mem s35_scale
      (((6180 - 6165 + (2592 - 2585) : ℤ) : ℝ) / ((2 * 5000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b3a_05b_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b3a_05b_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b3a_05b_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b3a_05b_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b3a_05b_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b3a_05b_psi_ok
    b3a_05b_pPosCol_ok b3a_05b_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b3a_05b_od0_g0_0 :
    b3a_05b_odBoxOk 0
      ⟨192, 193, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private def b3a_05b_od0_g0_boxes : List OddFastBox :=
  [⟨192, 193, 64, 45, 11, 1, false⟩]
private theorem b3a_05b_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3a_05b_pPos b3a_05b_pNeg b3a_05b_pPosCol b3a_05b_pNegCol
      2585 2592 6165 6180 5000 0 48 1 193 64 192 64 b3a_05b_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3a_05b_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b3a_05b_od0_g0 :
    OnRect 2585 2592 6165 6180 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3a_05b_alpha 48 1 0
        192 64 193 64) :=
  b3a_05b_gOddSeg 0 192 64 (by decide) 193 64 (by decide)
    b3a_05b_od0_g0_boxes rfl b3a_05b_od0_g0_ok

private theorem b3a_05b_od1_g0_0 :
    b3a_05b_odBoxOk 1
      ⟨256, 259, 128, 46, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_05b_od1_g0_1 :
    b3a_05b_odBoxOk 1
      ⟨259, 262, 128, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_05b_od1_g0_2 :
    b3a_05b_odBoxOk 1
      ⟨131, 134, 64, 46, 15, 4, true⟩ = true := by
  decide +kernel
private def b3a_05b_od1_g0_boxes : List OddFastBox :=
  [⟨256, 259, 128, 46, 14, 1, true⟩, ⟨259, 262, 128, 46, 13, 1, true⟩,
   ⟨131, 134, 64, 46, 15, 4, true⟩]
private theorem b3a_05b_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3a_05b_pPos b3a_05b_pNeg b3a_05b_pPosCol b3a_05b_pNegCol
      2585 2592 6165 6180 5000 1 48 1 134 64 256 128 b3a_05b_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3a_05b_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_05b_od1_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_05b_od1_g0_2 <|
  checkOddSegFast_nil (by decide)

private theorem b3a_05b_od1_g0 :
    OnRect 2585 2592 6165 6180 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3a_05b_alpha 48 1 1
        256 128 134 64) :=
  b3a_05b_gOddSeg 1 256 128 (by decide) 134 64 (by decide)
    b3a_05b_od1_g0_boxes rfl b3a_05b_od1_g0_ok

private theorem b3a_05b_od2_g0_0 :
    b3a_05b_odBoxOk 2
      ⟨1639, 1653, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_05b_od2_g0_1 :
    b3a_05b_odBoxOk 2
      ⟨1653, 1667, 512, 45, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_05b_od2_g0_2 :
    b3a_05b_odBoxOk 2
      ⟨1667, 1674, 512, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_05b_od2_g0_3 :
    b3a_05b_odBoxOk 2
      ⟨3348, 3355, 1024, 51, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_05b_od2_g0_4 :
    b3a_05b_odBoxOk 2
      ⟨3355, 3362, 1024, 51, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_05b_od2_g0_5 :
    b3a_05b_odBoxOk 2
      ⟨3362, 3369, 1024, 51, 17, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_05b_od2_g0_6 :
    b3a_05b_odBoxOk 2
      ⟨3369, 3376, 1024, 51, 19, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_05b_od2_g0_7 :
    b3a_05b_odBoxOk 2
      ⟨3376, 3383, 1024, 51, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_05b_od2_g0_8 :
    b3a_05b_odBoxOk 2
      ⟨3383, 3397, 1024, 45, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_05b_od2_g0_9 :
    b3a_05b_odBoxOk 2
      ⟨3397, 3411, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_05b_od2_g0_10 :
    b3a_05b_odBoxOk 2
      ⟨3411, 3439, 1024, 45, 21, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_05b_od2_g0_11 :
    b3a_05b_odBoxOk 2
      ⟨3439, 3467, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_05b_od2_g0_12 :
    b3a_05b_odBoxOk 2
      ⟨3467, 3502, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private def b3a_05b_od2_g0_boxes : List OddFastBox :=
  [⟨1639, 1653, 512, 45, 13, 1, true⟩, ⟨1653, 1667, 512, 45, 14, 4, true⟩,
   ⟨1667, 1674, 512, 45, 16, 1, true⟩, ⟨3348, 3355, 1024, 51, 14, 4, true⟩,
   ⟨3355, 3362, 1024, 51, 15, 4, true⟩, ⟨3362, 3369, 1024, 51, 17, 4, true⟩,
   ⟨3369, 3376, 1024, 51, 19, 4, true⟩, ⟨3376, 3383, 1024, 51, 16, 4, true⟩,
   ⟨3383, 3397, 1024, 45, 16, 4, true⟩, ⟨3397, 3411, 1024, 45, 15, 1, true⟩,
   ⟨3411, 3439, 1024, 45, 21, 1, true⟩, ⟨3439, 3467, 1024, 45, 13, 1, true⟩,
   ⟨3467, 3502, 1024, 45, 13, 1, true⟩]
private theorem b3a_05b_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3a_05b_pPos b3a_05b_pNeg b3a_05b_pPosCol b3a_05b_pNegCol
      2585 2592 6165 6180 5000 2 48 1 3502 1024 1639 512 b3a_05b_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3a_05b_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_05b_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_05b_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_05b_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_05b_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_05b_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_05b_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_05b_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_05b_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_05b_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_05b_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_05b_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_05b_od2_g0_12 <|
  checkOddSegFast_nil (by decide)

private theorem b3a_05b_od2_g0 :
    OnRect 2585 2592 6165 6180 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3a_05b_alpha 48 1 2
        1639 512 3502 1024) :=
  b3a_05b_gOddSeg 2 1639 512 (by decide) 3502 1024 (by decide)
    b3a_05b_od2_g0_boxes rfl b3a_05b_od2_g0_ok

private theorem b3a_05b_od3_g0_0 :
    b3a_05b_odBoxOk 3
      ⟨4493, 4535, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_05b_od3_g0_1 :
    b3a_05b_odBoxOk 3
      ⟨4535, 4577, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_05b_od3_g0_2 :
    b3a_05b_odBoxOk 3
      ⟨4577, 4619, 1024, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_05b_od3_g0_3 :
    b3a_05b_odBoxOk 3
      ⟨4619, 4640, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05b_od3_g0_4 :
    b3a_05b_odBoxOk 3
      ⟨4640, 4661, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05b_od3_g0_5 :
    b3a_05b_odBoxOk 3
      ⟨4661, 4682, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05b_od3_g0_6 :
    b3a_05b_odBoxOk 3
      ⟨4682, 4703, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05b_od3_g0_7 :
    b3a_05b_odBoxOk 3
      ⟨4703, 4724, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05b_od3_g0_8 :
    b3a_05b_odBoxOk 3
      ⟨4724, 4745, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05b_od3_g0_9 :
    b3a_05b_odBoxOk 3
      ⟨4745, 4766, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05b_od3_g0_10 :
    b3a_05b_odBoxOk 3
      ⟨4766, 4787, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05b_od3_g0_11 :
    b3a_05b_odBoxOk 3
      ⟨4787, 4808, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_05b_od3_g0_12 :
    b3a_05b_odBoxOk 3
      ⟨4808, 4829, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def b3a_05b_od3_g0_boxes : List OddFastBox :=
  [⟨4493, 4535, 1024, 44, 13, 1, true⟩, ⟨4535, 4577, 1024, 44, 14, 1, true⟩,
   ⟨4577, 4619, 1024, 44, 15, 1, true⟩, ⟨4619, 4640, 1024, 44, 12, 1, false⟩,
   ⟨4640, 4661, 1024, 44, 12, 1, false⟩, ⟨4661, 4682, 1024, 44, 12, 1, false⟩,
   ⟨4682, 4703, 1024, 44, 12, 1, false⟩, ⟨4703, 4724, 1024, 44, 12, 1, false⟩,
   ⟨4724, 4745, 1024, 44, 12, 1, false⟩, ⟨4745, 4766, 1024, 44, 12, 1, false⟩,
   ⟨4766, 4787, 1024, 44, 12, 1, false⟩, ⟨4787, 4808, 1024, 44, 11, 1, false⟩,
   ⟨4808, 4829, 1024, 44, 11, 1, false⟩]
private theorem b3a_05b_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3a_05b_pPos b3a_05b_pNeg b3a_05b_pPosCol b3a_05b_pNegCol
      2585 2592 6165 6180 5000 3 48 1 4829 1024 4493 1024 b3a_05b_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3a_05b_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_05b_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_05b_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_05b_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_05b_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_05b_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_05b_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_05b_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_05b_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_05b_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_05b_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_05b_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_05b_od3_g0_12 <|
  checkOddSegFast_nil (by decide)

private theorem b3a_05b_od3_g0 :
    OnRect 2585 2592 6165 6180 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3a_05b_alpha 48 1 3
        4493 1024 4829 1024) :=
  b3a_05b_gOddSeg 3 4493 1024 (by decide) 4829 1024 (by decide)
    b3a_05b_od3_g0_boxes rfl b3a_05b_od3_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
