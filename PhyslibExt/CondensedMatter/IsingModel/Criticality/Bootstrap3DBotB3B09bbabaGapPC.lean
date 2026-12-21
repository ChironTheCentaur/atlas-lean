/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbabaCore

/-!
# Tile-level gap boxes for `b3b_09bbaba` (windows the parent `pcp111` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b3b_09bbaba_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b3b_09bbaba_m11 b3b_09bbaba_m12 b3b_09bbaba_m22
      b3b_09bbaba_m11Col b3b_09bbaba_m12Col b3b_09bbaba_m22Col
      b3b_09bbaba_hsI b3b_09bbaba_hσI b3b_09bbaba_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 10340 10347 26385 26400 20000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b3b_09bbaba_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b3b_09bbaba_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b3b_09bbaba_m11 b3b_09bbaba_m12 b3b_09bbaba_m22
    b3b_09bbaba_m11Col b3b_09bbaba_m12Col b3b_09bbaba_m22Col
    (by decide) (by decide) (by decide) b3b_09bbaba_mat_ok
    b3b_09bbaba_m11Col_ok b3b_09bbaba_m12Col_ok b3b_09bbaba_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b3b_09bbaba_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b3b_09bbaba_pPos b3b_09bbaba_pNeg
      b3b_09bbaba_pPosCol b3b_09bbaba_pNegCol
      10340 10347 26385 26400 20000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 10340 10347 26385 26400 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_09bbaba_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b3b_09bbaba_δ0I.Mem s35_scale
      (((26385 + 26400 - (10340 + 10347) : ℤ) : ℝ) / ((2 * 20000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b3b_09bbaba_hδI.Mem s35_scale
      (((26400 - 26385 + (10347 - 10340) : ℤ) : ℝ) / ((2 * 20000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b3b_09bbaba_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b3b_09bbaba_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b3b_09bbaba_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b3b_09bbaba_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b3b_09bbaba_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b3b_09bbaba_psi_ok
    b3b_09bbaba_pPosCol_ok b3b_09bbaba_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b3b_09bbaba_od2_g0_0 :
    b3b_09bbaba_odBoxOk 2
      ⟨3541, 3557, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private def b3b_09bbaba_od2_g0_boxes : List OddFastBox :=
  [⟨3541, 3557, 1024, 45, 13, 1, true⟩]
private theorem b3b_09bbaba_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3b_09bbaba_pPos b3b_09bbaba_pNeg b3b_09bbaba_pPosCol b3b_09bbaba_pNegCol
      10340 10347 26385 26400 20000 2 48 1 3557 1024 3541 1024 b3b_09bbaba_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3b_09bbaba_od2_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b3b_09bbaba_od2_g0 :
    OnRect 10340 10347 26385 26400 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_09bbaba_alpha 48 1 2
        3541 1024 3557 1024) :=
  b3b_09bbaba_gOddSeg 2 3541 1024 (by decide) 3557 1024 (by decide)
    b3b_09bbaba_od2_g0_boxes rfl b3b_09bbaba_od2_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
