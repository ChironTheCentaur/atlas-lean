/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB406aaCore

/-!
# Tile-level gap boxes for `b4_06aa` (windows the parent `pcp112` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b4_06aa_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b4_06aa_m11 b4_06aa_m12 b4_06aa_m22
      b4_06aa_m11Col b4_06aa_m12Col b4_06aa_m22Col
      b4_06aa_hsI b4_06aa_hσI b4_06aa_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 5170 5177 13500 13525 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b4_06aa_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b4_06aa_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b4_06aa_m11 b4_06aa_m12 b4_06aa_m22
    b4_06aa_m11Col b4_06aa_m12Col b4_06aa_m22Col
    (by decide) (by decide) (by decide) b4_06aa_mat_ok
    b4_06aa_m11Col_ok b4_06aa_m12Col_ok b4_06aa_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b4_06aa_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b4_06aa_pPos b4_06aa_pNeg
      b4_06aa_pPosCol b4_06aa_pNegCol
      5170 5177 13500 13525 10000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 5170 5177 13500 13525 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b4_06aa_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b4_06aa_δ0I.Mem s35_scale
      (((13500 + 13525 - (5170 + 5177) : ℤ) : ℝ) / ((2 * 10000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b4_06aa_hδI.Mem s35_scale
      (((13525 - 13500 + (5177 - 5170) : ℤ) : ℝ) / ((2 * 10000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b4_06aa_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b4_06aa_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b4_06aa_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b4_06aa_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b4_06aa_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b4_06aa_psi_ok
    b4_06aa_pPosCol_ok b4_06aa_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b4_06aa_od4_g0_0 :
    b4_06aa_odBoxOk 4
      ⟨391, 392, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06aa_od4_g0_1 :
    b4_06aa_odBoxOk 4
      ⟨392, 393, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06aa_od4_g0_2 :
    b4_06aa_odBoxOk 4
      ⟨393, 394, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_06aa_od4_g0_3 :
    b4_06aa_odBoxOk 4
      ⟨394, 395, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private def b4_06aa_od4_g0_boxes : List OddFastBox :=
  [⟨391, 392, 64, 42, 14, 1, false⟩, ⟨392, 393, 64, 42, 15, 1, false⟩,
   ⟨393, 394, 64, 42, 14, 1, false⟩, ⟨394, 395, 64, 42, 13, 1, false⟩]
private theorem b4_06aa_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b4_06aa_pPos b4_06aa_pNeg b4_06aa_pPosCol b4_06aa_pNegCol
      5170 5177 13500 13525 10000 4 48 1 395 64 391 64 b4_06aa_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b4_06aa_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b4_06aa_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b4_06aa_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b4_06aa_od4_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b4_06aa_od4_g0 :
    OnRect 5170 5177 13500 13525 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b4_06aa_alpha 48 1 4
        391 64 395 64) :=
  b4_06aa_gOddSeg 4 391 64 (by decide) 395 64 (by decide)
    b4_06aa_od4_g0_boxes rfl b4_06aa_od4_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
