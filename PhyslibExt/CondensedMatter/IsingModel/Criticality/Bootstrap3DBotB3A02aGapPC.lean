/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A02aCore

/-!
# Tile-level gap boxes for `b3a_02a` (windows the parent `pcp108` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b3a_02a_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b3a_02a_m11 b3a_02a_m12 b3a_02a_m22
      b3a_02a_m11Col b3a_02a_m12Col b3a_02a_m22Col
      b3a_02a_hsI b3a_02a_hσI b3a_02a_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2585 2592 6060 6075 5000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b3a_02a_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b3a_02a_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b3a_02a_m11 b3a_02a_m12 b3a_02a_m22
    b3a_02a_m11Col b3a_02a_m12Col b3a_02a_m22Col
    (by decide) (by decide) (by decide) b3a_02a_mat_ok
    b3a_02a_m11Col_ok b3a_02a_m12Col_ok b3a_02a_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b3a_02a_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b3a_02a_pPos b3a_02a_pNeg
      b3a_02a_pPosCol b3a_02a_pNegCol
      2585 2592 6060 6075 5000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2585 2592 6060 6075 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3a_02a_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b3a_02a_δ0I.Mem s35_scale
      (((6060 + 6075 - (2585 + 2592) : ℤ) : ℝ) / ((2 * 5000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b3a_02a_hδI.Mem s35_scale
      (((6075 - 6060 + (2592 - 2585) : ℤ) : ℝ) / ((2 * 5000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b3a_02a_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b3a_02a_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b3a_02a_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b3a_02a_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b3a_02a_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b3a_02a_psi_ok
    b3a_02a_pPosCol_ok b3a_02a_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b3a_02a_od2_g0_0 :
    b3a_02a_odBoxOk 2
      ⟨829, 833, 256, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_02a_od2_g0_1 :
    b3a_02a_odBoxOk 2
      ⟨833, 837, 256, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_02a_od2_g0_2 :
    b3a_02a_odBoxOk 2
      ⟨837, 841, 256, 45, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_02a_od2_g0_3 :
    b3a_02a_odBoxOk 2
      ⟨841, 843, 256, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_02a_od2_g0_4 :
    b3a_02a_odBoxOk 2
      ⟨843, 847, 256, 45, 16, 5, true⟩ = true := by
  decide +kernel
private theorem b3a_02a_od2_g0_5 :
    b3a_02a_odBoxOk 2
      ⟨847, 851, 256, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_02a_od2_g0_6 :
    b3a_02a_odBoxOk 2
      ⟨851, 855, 256, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_02a_od2_g0_7 :
    b3a_02a_odBoxOk 2
      ⟨855, 861, 256, 45, 14, 1, true⟩ = true := by
  decide +kernel
private def b3a_02a_od2_g0_boxes : List OddFastBox :=
  [⟨829, 833, 256, 45, 14, 1, true⟩, ⟨833, 837, 256, 45, 16, 1, true⟩,
   ⟨837, 841, 256, 45, 16, 4, true⟩, ⟨841, 843, 256, 45, 15, 4, true⟩,
   ⟨843, 847, 256, 45, 16, 5, true⟩, ⟨847, 851, 256, 45, 17, 1, true⟩,
   ⟨851, 855, 256, 45, 14, 1, true⟩, ⟨855, 861, 256, 45, 14, 1, true⟩]
private theorem b3a_02a_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3a_02a_pPos b3a_02a_pNeg b3a_02a_pPosCol b3a_02a_pNegCol
      2585 2592 6060 6075 5000 2 48 1 861 256 829 256 b3a_02a_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3a_02a_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_02a_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_02a_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_02a_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_02a_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_02a_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_02a_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_02a_od2_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem b3a_02a_od2_g0 :
    OnRect 2585 2592 6060 6075 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3a_02a_alpha 48 1 2
        829 256 861 256) :=
  b3a_02a_gOddSeg 2 829 256 (by decide) 861 256 (by decide)
    b3a_02a_od2_g0_boxes rfl b3a_02a_od2_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
