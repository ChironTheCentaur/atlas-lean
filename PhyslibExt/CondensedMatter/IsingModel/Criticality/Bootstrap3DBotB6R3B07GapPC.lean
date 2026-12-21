/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3B07Core

/-!
# Tile-level gap boxes for `b6r3b_07` (windows the parent `pcp031` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b6r3b_07_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b6r3b_07_m11 b6r3b_07_m12 b6r3b_07_m22
      b6r3b_07_m11Col b6r3b_07_m12Col b6r3b_07_m22Col
      b6r3b_07_hsI b6r3b_07_hσI b6r3b_07_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 10361 10368 27975 27980 20000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r3b_07_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6r3b_07_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b6r3b_07_m11 b6r3b_07_m12 b6r3b_07_m22
    b6r3b_07_m11Col b6r3b_07_m12Col b6r3b_07_m22Col
    (by decide) (by decide) (by decide) b6r3b_07_mat_ok
    b6r3b_07_m11Col_ok b6r3b_07_m12Col_ok b6r3b_07_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b6r3b_07_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b6r3b_07_pPos b6r3b_07_pNeg
      b6r3b_07_pPosCol b6r3b_07_pNegCol
      10361 10368 27975 27980 20000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 10361 10368 27975 27980 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r3b_07_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b6r3b_07_δ0I.Mem s35_scale
      (((27975 + 27980 - (10361 + 10368) : ℤ) : ℝ) / ((2 * 20000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b6r3b_07_hδI.Mem s35_scale
      (((27980 - 27975 + (10368 - 10361) : ℤ) : ℝ) / ((2 * 20000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r3b_07_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r3b_07_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b6r3b_07_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b6r3b_07_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6r3b_07_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b6r3b_07_psi_ok
    b6r3b_07_pPosCol_ok b6r3b_07_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b6r3b_07_od4_g0_0 :
    b6r3b_07_odBoxOk 4
      ⟨6285, 6287, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_g0_1 :
    b6r3b_07_odBoxOk 4
      ⟨6287, 6289, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_g0_2 :
    b6r3b_07_odBoxOk 4
      ⟨6289, 6291, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_g0_3 :
    b6r3b_07_odBoxOk 4
      ⟨6291, 6293, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_g0_4 :
    b6r3b_07_odBoxOk 4
      ⟨6293, 6297, 1024, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_07_od4_g0_5 :
    b6r3b_07_odBoxOk 4
      ⟨6297, 6301, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
private def b6r3b_07_od4_g0_boxes : List OddFastBox :=
  [⟨6285, 6287, 1024, 48, 15, 1, false⟩, ⟨6287, 6289, 1024, 48, 15, 1, false⟩,
   ⟨6289, 6291, 1024, 48, 16, 1, false⟩, ⟨6291, 6293, 1024, 48, 16, 1, false⟩,
   ⟨6293, 6297, 1024, 48, 17, 1, false⟩, ⟨6297, 6301, 1024, 48, 15, 1, false⟩]
private theorem b6r3b_07_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r3b_07_pPos b6r3b_07_pNeg b6r3b_07_pPosCol b6r3b_07_pNegCol
      10361 10368 27975 27980 20000 4 48 1 6301 1024 6285 1024 b6r3b_07_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r3b_07_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3b_07_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3b_07_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3b_07_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3b_07_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r3b_07_od4_g0_5 <|
  checkOddSegFast_nil (by decide)

private theorem b6r3b_07_od4_g0 :
    OnRect 10361 10368 27975 27980 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r3b_07_alpha 48 1 4
        6285 1024 6301 1024) :=
  b6r3b_07_gOddSeg 4 6285 1024 (by decide) 6301 1024 (by decide)
    b6r3b_07_od4_g0_boxes rfl b6r3b_07_od4_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
