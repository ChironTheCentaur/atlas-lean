/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A00aCore

/-!
# Tile-level gap boxes for `b3a_00a` (windows the parent `pcp107` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b3a_00a_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b3a_00a_m11 b3a_00a_m12 b3a_00a_m22
      b3a_00a_m11Col b3a_00a_m12Col b3a_00a_m22Col
      b3a_00a_hsI b3a_00a_hσI b3a_00a_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2585 2592 6000 6015 5000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b3a_00a_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b3a_00a_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b3a_00a_m11 b3a_00a_m12 b3a_00a_m22
    b3a_00a_m11Col b3a_00a_m12Col b3a_00a_m22Col
    (by decide) (by decide) (by decide) b3a_00a_mat_ok
    b3a_00a_m11Col_ok b3a_00a_m12Col_ok b3a_00a_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b3a_00a_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b3a_00a_pPos b3a_00a_pNeg
      b3a_00a_pPosCol b3a_00a_pNegCol
      2585 2592 6000 6015 5000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2585 2592 6000 6015 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3a_00a_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b3a_00a_δ0I.Mem s35_scale
      (((6000 + 6015 - (2585 + 2592) : ℤ) : ℝ) / ((2 * 5000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b3a_00a_hδI.Mem s35_scale
      (((6015 - 6000 + (2592 - 2585) : ℤ) : ℝ) / ((2 * 5000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b3a_00a_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b3a_00a_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b3a_00a_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b3a_00a_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b3a_00a_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b3a_00a_psi_ok
    b3a_00a_pPosCol_ok b3a_00a_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b3a_00a_od2_g0_0 :
    b3a_00a_odBoxOk 2
      ⟨1639, 1652, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_00a_od2_g0_1 :
    b3a_00a_odBoxOk 2
      ⟨1652, 1665, 512, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_00a_od2_g0_2 :
    b3a_00a_odBoxOk 2
      ⟨3330, 3343, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_00a_od2_g0_3 :
    b3a_00a_odBoxOk 2
      ⟨3343, 3356, 1024, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_00a_od2_g0_4 :
    b3a_00a_odBoxOk 2
      ⟨3356, 3369, 1024, 45, 17, 5, true⟩ = true := by
  decide +kernel
private theorem b3a_00a_od2_g0_5 :
    b3a_00a_odBoxOk 2
      ⟨3369, 3382, 1024, 45, 16, 5, true⟩ = true := by
  decide +kernel
private theorem b3a_00a_od2_g0_6 :
    b3a_00a_odBoxOk 2
      ⟨3382, 3395, 1024, 45, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_00a_od2_g0_7 :
    b3a_00a_odBoxOk 2
      ⟨3395, 3421, 1024, 45, 17, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_00a_od2_g0_8 :
    b3a_00a_odBoxOk 2
      ⟨3421, 3447, 1024, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_00a_od2_g0_9 :
    b3a_00a_odBoxOk 2
      ⟨3447, 3486, 1024, 45, 14, 1, true⟩ = true := by
  decide +kernel
private def b3a_00a_od2_g0_boxes : List OddFastBox :=
  [⟨1639, 1652, 512, 45, 13, 1, true⟩, ⟨1652, 1665, 512, 45, 15, 1, true⟩,
   ⟨3330, 3343, 1024, 45, 15, 1, true⟩, ⟨3343, 3356, 1024, 45, 15, 4, true⟩,
   ⟨3356, 3369, 1024, 45, 17, 5, true⟩, ⟨3369, 3382, 1024, 45, 16, 5, true⟩,
   ⟨3382, 3395, 1024, 45, 14, 4, true⟩, ⟨3395, 3421, 1024, 45, 17, 4, true⟩,
   ⟨3421, 3447, 1024, 45, 14, 1, true⟩, ⟨3447, 3486, 1024, 45, 14, 1, true⟩]
private theorem b3a_00a_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3a_00a_pPos b3a_00a_pNeg b3a_00a_pPosCol b3a_00a_pNegCol
      2585 2592 6000 6015 5000 2 48 1 3486 1024 1639 512 b3a_00a_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3a_00a_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_00a_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_00a_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_00a_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_00a_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_00a_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_00a_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_00a_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_00a_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_00a_od2_g0_9 <|
  checkOddSegFast_nil (by decide)

private theorem b3a_00a_od2_g0 :
    OnRect 2585 2592 6000 6015 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3a_00a_alpha 48 1 2
        1639 512 3486 1024) :=
  b3a_00a_gOddSeg 2 1639 512 (by decide) 3486 1024 (by decide)
    b3a_00a_od2_g0_boxes rfl b3a_00a_od2_g0_ok

private theorem b3a_00a_od3_g0_0 :
    b3a_00a_odBoxOk 3
      ⟨576, 579, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od3_g0_1 :
    b3a_00a_odBoxOk 3
      ⟨579, 582, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od3_g0_2 :
    b3a_00a_odBoxOk 3
      ⟨582, 585, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_00a_od3_g0_3 :
    b3a_00a_odBoxOk 3
      ⟨585, 588, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def b3a_00a_od3_g0_boxes : List OddFastBox :=
  [⟨576, 579, 128, 44, 12, 1, false⟩, ⟨579, 582, 128, 44, 12, 1, false⟩,
   ⟨582, 585, 128, 44, 11, 1, false⟩, ⟨585, 588, 128, 44, 11, 1, false⟩]
private theorem b3a_00a_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3a_00a_pPos b3a_00a_pNeg b3a_00a_pPosCol b3a_00a_pNegCol
      2585 2592 6000 6015 5000 3 48 1 588 128 576 128 b3a_00a_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3a_00a_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_00a_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_00a_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_00a_od3_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b3a_00a_od3_g0 :
    OnRect 2585 2592 6000 6015 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3a_00a_alpha 48 1 3
        576 128 588 128) :=
  b3a_00a_gOddSeg 3 576 128 (by decide) 588 128 (by decide)
    b3a_00a_od3_g0_boxes rfl b3a_00a_od3_g0_ok

private theorem b3a_00a_od5_g0_0 :
    b3a_00a_odBoxOk 5
      ⟨1651, 1656, 256, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_00a_od5_g0_1 :
    b3a_00a_odBoxOk 5
      ⟨1656, 1661, 256, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_00a_od5_g0_2 :
    b3a_00a_odBoxOk 5
      ⟨1661, 1666, 256, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_00a_od5_g0_3 :
    b3a_00a_odBoxOk 5
      ⟨1666, 1671, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def b3a_00a_od5_g0_boxes : List OddFastBox :=
  [⟨1651, 1656, 256, 42, 12, 1, true⟩, ⟨1656, 1661, 256, 42, 12, 1, true⟩,
   ⟨1661, 1666, 256, 42, 12, 1, true⟩, ⟨1666, 1671, 256, 42, 12, 1, false⟩]
private theorem b3a_00a_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3a_00a_pPos b3a_00a_pNeg b3a_00a_pPosCol b3a_00a_pNegCol
      2585 2592 6000 6015 5000 5 48 1 1671 256 1651 256 b3a_00a_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3a_00a_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_00a_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_00a_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_00a_od5_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b3a_00a_od5_g0 :
    OnRect 2585 2592 6000 6015 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3a_00a_alpha 48 1 5
        1651 256 1671 256) :=
  b3a_00a_gOddSeg 5 1651 256 (by decide) 1671 256 (by decide)
    b3a_00a_od5_g0_boxes rfl b3a_00a_od5_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
