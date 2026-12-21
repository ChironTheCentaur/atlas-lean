/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A06abCore

/-!
# Tile-level gap boxes for `b3a_06ab` (windows the parent `pcp066` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b3a_06ab_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b3a_06ab_m11 b3a_06ab_m12 b3a_06ab_m22
      b3a_06ab_m11Col b3a_06ab_m12Col b3a_06ab_m22Col
      b3a_06ab_hsI b3a_06ab_hσI b3a_06ab_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 5170 5184 12375 12390 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b3a_06ab_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b3a_06ab_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b3a_06ab_m11 b3a_06ab_m12 b3a_06ab_m22
    b3a_06ab_m11Col b3a_06ab_m12Col b3a_06ab_m22Col
    (by decide) (by decide) (by decide) b3a_06ab_mat_ok
    b3a_06ab_m11Col_ok b3a_06ab_m12Col_ok b3a_06ab_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b3a_06ab_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b3a_06ab_pPos b3a_06ab_pNeg
      b3a_06ab_pPosCol b3a_06ab_pNegCol
      5170 5184 12375 12390 10000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 5170 5184 12375 12390 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3a_06ab_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b3a_06ab_δ0I.Mem s35_scale
      (((12375 + 12390 - (5170 + 5184) : ℤ) : ℝ) / ((2 * 10000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b3a_06ab_hδI.Mem s35_scale
      (((12390 - 12375 + (5184 - 5170) : ℤ) : ℝ) / ((2 * 10000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b3a_06ab_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b3a_06ab_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b3a_06ab_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b3a_06ab_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b3a_06ab_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b3a_06ab_psi_ok
    b3a_06ab_pPosCol_ok b3a_06ab_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b3a_06ab_od0_g0_0 :
    b3a_06ab_odBoxOk 0
      ⟨192, 193, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private def b3a_06ab_od0_g0_boxes : List OddFastBox :=
  [⟨192, 193, 64, 45, 10, 1, false⟩]
private theorem b3a_06ab_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3a_06ab_pPos b3a_06ab_pNeg b3a_06ab_pPosCol b3a_06ab_pNegCol
      5170 5184 12375 12390 10000 0 48 1 193 64 192 64 b3a_06ab_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3a_06ab_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b3a_06ab_od0_g0 :
    OnRect 5170 5184 12375 12390 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3a_06ab_alpha 48 1 0
        192 64 193 64) :=
  b3a_06ab_gOddSeg 0 192 64 (by decide) 193 64 (by decide)
    b3a_06ab_od0_g0_boxes rfl b3a_06ab_od0_g0_ok

private theorem b3a_06ab_od1_g0_0 :
    b3a_06ab_odBoxOk 1
      ⟨256, 259, 128, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_06ab_od1_g0_1 :
    b3a_06ab_odBoxOk 1
      ⟨259, 262, 128, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_06ab_od1_g0_2 :
    b3a_06ab_odBoxOk 1
      ⟨131, 134, 64, 46, 15, 4, true⟩ = true := by
  decide +kernel
private def b3a_06ab_od1_g0_boxes : List OddFastBox :=
  [⟨256, 259, 128, 46, 13, 1, true⟩, ⟨259, 262, 128, 46, 13, 1, true⟩,
   ⟨131, 134, 64, 46, 15, 4, true⟩]
private theorem b3a_06ab_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3a_06ab_pPos b3a_06ab_pNeg b3a_06ab_pPosCol b3a_06ab_pNegCol
      5170 5184 12375 12390 10000 1 48 1 134 64 256 128 b3a_06ab_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3a_06ab_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_06ab_od1_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_06ab_od1_g0_2 <|
  checkOddSegFast_nil (by decide)

private theorem b3a_06ab_od1_g0 :
    OnRect 5170 5184 12375 12390 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3a_06ab_alpha 48 1 1
        256 128 134 64) :=
  b3a_06ab_gOddSeg 1 256 128 (by decide) 134 64 (by decide)
    b3a_06ab_od1_g0_boxes rfl b3a_06ab_od1_g0_ok

private theorem b3a_06ab_od2_g0_0 :
    b3a_06ab_odBoxOk 2
      ⟨1639, 1653, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_06ab_od2_g0_1 :
    b3a_06ab_odBoxOk 2
      ⟨1653, 1667, 512, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_06ab_od2_g0_2 :
    b3a_06ab_odBoxOk 2
      ⟨1667, 1674, 512, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_06ab_od2_g0_3 :
    b3a_06ab_odBoxOk 2
      ⟨1674, 1681, 512, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_06ab_od2_g0_4 :
    b3a_06ab_odBoxOk 2
      ⟨1681, 1688, 512, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_06ab_od2_g0_5 :
    b3a_06ab_odBoxOk 2
      ⟨1688, 1695, 512, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_06ab_od2_g0_6 :
    b3a_06ab_odBoxOk 2
      ⟨1695, 1709, 512, 45, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_06ab_od2_g0_7 :
    b3a_06ab_odBoxOk 2
      ⟨1709, 1723, 512, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_06ab_od2_g0_8 :
    b3a_06ab_odBoxOk 2
      ⟨1723, 1737, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_06ab_od2_g0_9 :
    b3a_06ab_odBoxOk 2
      ⟨1737, 1751, 512, 45, 12, 1, true⟩ = true := by
  decide +kernel
private def b3a_06ab_od2_g0_boxes : List OddFastBox :=
  [⟨1639, 1653, 512, 45, 13, 1, true⟩, ⟨1653, 1667, 512, 45, 15, 1, true⟩,
   ⟨1667, 1674, 512, 45, 14, 1, true⟩, ⟨1674, 1681, 512, 45, 15, 1, true⟩,
   ⟨1681, 1688, 512, 45, 15, 1, true⟩, ⟨1688, 1695, 512, 45, 15, 1, true⟩,
   ⟨1695, 1709, 512, 45, 16, 4, true⟩, ⟨1709, 1723, 512, 45, 14, 1, true⟩,
   ⟨1723, 1737, 512, 45, 13, 1, true⟩, ⟨1737, 1751, 512, 45, 12, 1, true⟩]
private theorem b3a_06ab_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3a_06ab_pPos b3a_06ab_pNeg b3a_06ab_pPosCol b3a_06ab_pNegCol
      5170 5184 12375 12390 10000 2 48 1 1751 512 1639 512 b3a_06ab_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3a_06ab_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_06ab_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_06ab_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_06ab_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_06ab_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_06ab_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_06ab_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_06ab_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_06ab_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_06ab_od2_g0_9 <|
  checkOddSegFast_nil (by decide)

private theorem b3a_06ab_od2_g0 :
    OnRect 5170 5184 12375 12390 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3a_06ab_alpha 48 1 2
        1639 512 1751 512) :=
  b3a_06ab_gOddSeg 2 1639 512 (by decide) 1751 512 (by decide)
    b3a_06ab_od2_g0_boxes rfl b3a_06ab_od2_g0_ok

private theorem b3a_06ab_od3_g0_0 :
    b3a_06ab_odBoxOk 3
      ⟨4493, 4535, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_06ab_od3_g0_1 :
    b3a_06ab_odBoxOk 3
      ⟨4535, 4577, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_06ab_od3_g0_2 :
    b3a_06ab_odBoxOk 3
      ⟨4577, 4619, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_06ab_od3_g0_3 :
    b3a_06ab_odBoxOk 3
      ⟨4619, 4640, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06ab_od3_g0_4 :
    b3a_06ab_odBoxOk 3
      ⟨4640, 4661, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06ab_od3_g0_5 :
    b3a_06ab_odBoxOk 3
      ⟨4661, 4682, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06ab_od3_g0_6 :
    b3a_06ab_odBoxOk 3
      ⟨4682, 4703, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06ab_od3_g0_7 :
    b3a_06ab_odBoxOk 3
      ⟨4703, 4724, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06ab_od3_g0_8 :
    b3a_06ab_odBoxOk 3
      ⟨4724, 4745, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06ab_od3_g0_9 :
    b3a_06ab_odBoxOk 3
      ⟨4745, 4766, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06ab_od3_g0_10 :
    b3a_06ab_odBoxOk 3
      ⟨4766, 4787, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06ab_od3_g0_11 :
    b3a_06ab_odBoxOk 3
      ⟨4787, 4808, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06ab_od3_g0_12 :
    b3a_06ab_odBoxOk 3
      ⟨4808, 4829, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def b3a_06ab_od3_g0_boxes : List OddFastBox :=
  [⟨4493, 4535, 1024, 44, 13, 1, true⟩, ⟨4535, 4577, 1024, 44, 14, 1, true⟩,
   ⟨4577, 4619, 1024, 44, 14, 1, true⟩, ⟨4619, 4640, 1024, 44, 12, 1, false⟩,
   ⟨4640, 4661, 1024, 44, 12, 1, false⟩, ⟨4661, 4682, 1024, 44, 12, 1, false⟩,
   ⟨4682, 4703, 1024, 44, 12, 1, false⟩, ⟨4703, 4724, 1024, 44, 12, 1, false⟩,
   ⟨4724, 4745, 1024, 44, 12, 1, false⟩, ⟨4745, 4766, 1024, 44, 12, 1, false⟩,
   ⟨4766, 4787, 1024, 44, 11, 1, false⟩, ⟨4787, 4808, 1024, 44, 11, 1, false⟩,
   ⟨4808, 4829, 1024, 44, 11, 1, false⟩]
private theorem b3a_06ab_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3a_06ab_pPos b3a_06ab_pNeg b3a_06ab_pPosCol b3a_06ab_pNegCol
      5170 5184 12375 12390 10000 3 48 1 4829 1024 4493 1024 b3a_06ab_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3a_06ab_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_06ab_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_06ab_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_06ab_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_06ab_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_06ab_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_06ab_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_06ab_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_06ab_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_06ab_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_06ab_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_06ab_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_06ab_od3_g0_12 <|
  checkOddSegFast_nil (by decide)

private theorem b3a_06ab_od3_g0 :
    OnRect 5170 5184 12375 12390 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3a_06ab_alpha 48 1 3
        4493 1024 4829 1024) :=
  b3a_06ab_gOddSeg 3 4493 1024 (by decide) 4829 1024 (by decide)
    b3a_06ab_od3_g0_boxes rfl b3a_06ab_od3_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
