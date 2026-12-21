/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5B01aabaCore

/-!
# Tile-level gap boxes for `b6r5b_01aaba` (windows the parent `pcp050` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b6r5b_01aaba_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b6r5b_01aaba_m11 b6r5b_01aaba_m12 b6r5b_01aaba_m22
      b6r5b_01aaba_m11Col b6r5b_01aaba_m12Col b6r5b_01aaba_m22Col
      b6r5b_01aaba_hsI b6r5b_01aaba_hσI b6r5b_01aaba_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 82832 82839 223952 223968 160000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r5b_01aaba_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6r5b_01aaba_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b6r5b_01aaba_m11 b6r5b_01aaba_m12 b6r5b_01aaba_m22
    b6r5b_01aaba_m11Col b6r5b_01aaba_m12Col b6r5b_01aaba_m22Col
    (by decide) (by decide) (by decide) b6r5b_01aaba_mat_ok
    b6r5b_01aaba_m11Col_ok b6r5b_01aaba_m12Col_ok b6r5b_01aaba_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b6r5b_01aaba_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b6r5b_01aaba_pPos b6r5b_01aaba_pNeg
      b6r5b_01aaba_pPosCol b6r5b_01aaba_pNegCol
      82832 82839 223952 223968 160000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 82832 82839 223952 223968 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r5b_01aaba_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b6r5b_01aaba_δ0I.Mem s35_scale
      (((223952 + 223968 - (82832 + 82839) : ℤ) : ℝ) / ((2 * 160000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b6r5b_01aaba_hδI.Mem s35_scale
      (((223968 - 223952 + (82839 - 82832) : ℤ) : ℝ) / ((2 * 160000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r5b_01aaba_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r5b_01aaba_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b6r5b_01aaba_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b6r5b_01aaba_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6r5b_01aaba_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b6r5b_01aaba_psi_ok
    b6r5b_01aaba_pPosCol_ok b6r5b_01aaba_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b6r5b_01aaba_od4_g0_0 :
    b6r5b_01aaba_odBoxOk 4
      ⟨6289, 6297, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aaba_od4_g0_1 :
    b6r5b_01aaba_odBoxOk 4
      ⟨6297, 6305, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private def b6r5b_01aaba_od4_g0_boxes : List OddFastBox :=
  [⟨6289, 6297, 1024, 42, 13, 1, false⟩, ⟨6297, 6305, 1024, 42, 13, 1, false⟩]
private theorem b6r5b_01aaba_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r5b_01aaba_pPos b6r5b_01aaba_pNeg b6r5b_01aaba_pPosCol b6r5b_01aaba_pNegCol
      82832 82839 223952 223968 160000 4 48 1 6305 1024 6289 1024 b6r5b_01aaba_od4_g0_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b6r5b_01aaba_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5b_01aaba_od4_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6r5b_01aaba_od4_g0 :
    OnRect 82832 82839 223952 223968 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r5b_01aaba_alpha 48 1 4
        6289 1024 6305 1024) :=
  b6r5b_01aaba_gOddSeg 4 6289 1024 (by decide) 6305 1024 (by decide)
    b6r5b_01aaba_od4_g0_boxes rfl b6r5b_01aaba_od4_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
