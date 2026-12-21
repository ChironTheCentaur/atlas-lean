/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R6B03Core

/-!
# Tile-level gap boxes for `b6r6b_03` (windows the parent `pcp061` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b6r6b_03_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b6r6b_03_m11 b6r6b_03_m12 b6r6b_03_m22
      b6r6b_03_m11Col b6r6b_03_m12Col b6r6b_03_m22Col
      b6r6b_03_hsI b6r6b_03_hσI b6r6b_03_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 10361 10368 27996 27998 20000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r6b_03_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6r6b_03_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b6r6b_03_m11 b6r6b_03_m12 b6r6b_03_m22
    b6r6b_03_m11Col b6r6b_03_m12Col b6r6b_03_m22Col
    (by decide) (by decide) (by decide) b6r6b_03_mat_ok
    b6r6b_03_m11Col_ok b6r6b_03_m12Col_ok b6r6b_03_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b6r6b_03_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b6r6b_03_pPos b6r6b_03_pNeg
      b6r6b_03_pPosCol b6r6b_03_pNegCol
      10361 10368 27996 27998 20000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 10361 10368 27996 27998 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r6b_03_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b6r6b_03_δ0I.Mem s35_scale
      (((27996 + 27998 - (10361 + 10368) : ℤ) : ℝ) / ((2 * 20000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b6r6b_03_hδI.Mem s35_scale
      (((27998 - 27996 + (10368 - 10361) : ℤ) : ℝ) / ((2 * 20000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r6b_03_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r6b_03_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b6r6b_03_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b6r6b_03_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6r6b_03_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b6r6b_03_psi_ok
    b6r6b_03_pPosCol_ok b6r6b_03_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b6r6b_03_od3_g0_0 :
    b6r6b_03_odBoxOk 3
      ⟨4725, 4727, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od3_g0_1 :
    b6r6b_03_odBoxOk 3
      ⟨4727, 4729, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od3_g0_2 :
    b6r6b_03_odBoxOk 3
      ⟨4729, 4731, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od3_g0_3 :
    b6r6b_03_odBoxOk 3
      ⟨4731, 4733, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od3_g0_4 :
    b6r6b_03_odBoxOk 3
      ⟨4733, 4735, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od3_g0_5 :
    b6r6b_03_odBoxOk 3
      ⟨4735, 4737, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od3_g0_6 :
    b6r6b_03_odBoxOk 3
      ⟨4737, 4739, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_03_od3_g0_7 :
    b6r6b_03_odBoxOk 3
      ⟨4739, 4741, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private def b6r6b_03_od3_g0_boxes : List OddFastBox :=
  [⟨4725, 4727, 1024, 50, 16, 1, false⟩, ⟨4727, 4729, 1024, 50, 16, 1, false⟩,
   ⟨4729, 4731, 1024, 50, 16, 1, false⟩, ⟨4731, 4733, 1024, 50, 16, 1, false⟩,
   ⟨4733, 4735, 1024, 50, 16, 1, false⟩, ⟨4735, 4737, 1024, 50, 16, 1, false⟩,
   ⟨4737, 4739, 1024, 50, 16, 1, false⟩, ⟨4739, 4741, 1024, 50, 16, 1, false⟩]
private theorem b6r6b_03_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r6b_03_pPos b6r6b_03_pNeg b6r6b_03_pPosCol b6r6b_03_pNegCol
      10361 10368 27996 27998 20000 3 48 1 4741 1024 4725 1024 b6r6b_03_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r6b_03_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r6b_03_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r6b_03_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r6b_03_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r6b_03_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r6b_03_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r6b_03_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r6b_03_od3_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem b6r6b_03_od3_g0 :
    OnRect 10361 10368 27996 27998 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r6b_03_alpha 48 1 3
        4725 1024 4741 1024) :=
  b6r6b_03_gOddSeg 3 4725 1024 (by decide) 4741 1024 (by decide)
    b6r6b_03_od3_g0_boxes rfl b6r6b_03_od3_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
