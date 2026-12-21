/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB406abCore

/-!
# Tile-level gap boxes for `b4_06ab` (windows the parent `pcp112` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b4_06ab_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b4_06ab_m11 b4_06ab_m12 b4_06ab_m22
      b4_06ab_m11Col b4_06ab_m12Col b4_06ab_m22Col
      b4_06ab_hsI b4_06ab_hσI b4_06ab_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 5177 5184 13500 13525 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b4_06ab_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b4_06ab_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b4_06ab_m11 b4_06ab_m12 b4_06ab_m22
    b4_06ab_m11Col b4_06ab_m12Col b4_06ab_m22Col
    (by decide) (by decide) (by decide) b4_06ab_mat_ok
    b4_06ab_m11Col_ok b4_06ab_m12Col_ok b4_06ab_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b4_06ab_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b4_06ab_pPos b4_06ab_pNeg
      b4_06ab_pPosCol b4_06ab_pNegCol
      5177 5184 13500 13525 10000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 5177 5184 13500 13525 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b4_06ab_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b4_06ab_δ0I.Mem s35_scale
      (((13500 + 13525 - (5177 + 5184) : ℤ) : ℝ) / ((2 * 10000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b4_06ab_hδI.Mem s35_scale
      (((13525 - 13500 + (5184 - 5177) : ℤ) : ℝ) / ((2 * 10000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b4_06ab_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b4_06ab_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b4_06ab_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b4_06ab_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b4_06ab_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b4_06ab_psi_ok
    b4_06ab_pPosCol_ok b4_06ab_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b4_06ab_od4_g0_0 :
    b4_06ab_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06ab_od4_g0_1 :
    b4_06ab_odBoxOk 4
      ⟨783, 784, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06ab_od4_g0_2 :
    b4_06ab_odBoxOk 4
      ⟨784, 785, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06ab_od4_g0_3 :
    b4_06ab_odBoxOk 4
      ⟨785, 786, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06ab_od4_g0_4 :
    b4_06ab_odBoxOk 4
      ⟨786, 787, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06ab_od4_g0_5 :
    b4_06ab_odBoxOk 4
      ⟨787, 788, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06ab_od4_g0_6 :
    b4_06ab_odBoxOk 4
      ⟨788, 789, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06ab_od4_g0_7 :
    b4_06ab_odBoxOk 4
      ⟨789, 790, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def b4_06ab_od4_g0_boxes : List OddFastBox :=
  [⟨782, 783, 128, 42, 13, 1, false⟩, ⟨783, 784, 128, 42, 13, 1, false⟩,
   ⟨784, 785, 128, 42, 13, 1, false⟩, ⟨785, 786, 128, 42, 13, 1, false⟩,
   ⟨786, 787, 128, 42, 13, 1, false⟩, ⟨787, 788, 128, 42, 13, 1, false⟩,
   ⟨788, 789, 128, 42, 13, 1, false⟩, ⟨789, 790, 128, 42, 12, 1, false⟩]
private theorem b4_06ab_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b4_06ab_pPos b4_06ab_pNeg b4_06ab_pPosCol b4_06ab_pNegCol
      5177 5184 13500 13525 10000 4 48 1 790 128 782 128 b4_06ab_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b4_06ab_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b4_06ab_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b4_06ab_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b4_06ab_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b4_06ab_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b4_06ab_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b4_06ab_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b4_06ab_od4_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem b4_06ab_od4_g0 :
    OnRect 5177 5184 13500 13525 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b4_06ab_alpha 48 1 4
        782 128 790 128) :=
  b4_06ab_gOddSeg 4 782 128 (by decide) 790 128 (by decide)
    b4_06ab_od4_g0_boxes rfl b4_06ab_od4_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
