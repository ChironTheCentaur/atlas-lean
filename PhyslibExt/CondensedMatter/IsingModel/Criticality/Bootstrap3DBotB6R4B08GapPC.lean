/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4B08Core

/-!
# Tile-level gap boxes for `b6r4b_08` (windows the parent `pcp023` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b6r4b_08_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b6r4b_08_m11 b6r4b_08_m12 b6r4b_08_m22
      b6r4b_08_m11Col b6r4b_08_m12Col b6r4b_08_m22Col
      b6r4b_08_hsI b6r4b_08_hσI b6r4b_08_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 10361 10368 27984 27988 20000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r4b_08_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6r4b_08_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b6r4b_08_m11 b6r4b_08_m12 b6r4b_08_m22
    b6r4b_08_m11Col b6r4b_08_m12Col b6r4b_08_m22Col
    (by decide) (by decide) (by decide) b6r4b_08_mat_ok
    b6r4b_08_m11Col_ok b6r4b_08_m12Col_ok b6r4b_08_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b6r4b_08_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b6r4b_08_pPos b6r4b_08_pNeg
      b6r4b_08_pPosCol b6r4b_08_pNegCol
      10361 10368 27984 27988 20000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 10361 10368 27984 27988 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r4b_08_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b6r4b_08_δ0I.Mem s35_scale
      (((27984 + 27988 - (10361 + 10368) : ℤ) : ℝ) / ((2 * 20000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b6r4b_08_hδI.Mem s35_scale
      (((27988 - 27984 + (10368 - 10361) : ℤ) : ℝ) / ((2 * 20000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r4b_08_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r4b_08_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b6r4b_08_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b6r4b_08_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6r4b_08_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b6r4b_08_psi_ok
    b6r4b_08_pPosCol_ok b6r4b_08_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b6r4b_08_od4_g0_0 :
    b6r4b_08_odBoxOk 4
      ⟨6285, 6289, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od4_g0_1 :
    b6r4b_08_odBoxOk 4
      ⟨6289, 6293, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od4_g0_2 :
    b6r4b_08_odBoxOk 4
      ⟨6293, 6297, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od4_g0_3 :
    b6r4b_08_odBoxOk 4
      ⟨6297, 6301, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r4b_08_od4_g0_boxes : List OddFastBox :=
  [⟨6285, 6289, 1024, 48, 15, 1, false⟩, ⟨6289, 6293, 1024, 48, 15, 1, false⟩,
   ⟨6293, 6297, 1024, 48, 14, 1, false⟩, ⟨6297, 6301, 1024, 48, 14, 1, false⟩]
private theorem b6r4b_08_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r4b_08_pPos b6r4b_08_pNeg b6r4b_08_pPosCol b6r4b_08_pNegCol
      10361 10368 27984 27988 20000 4 48 1 6301 1024 6285 1024 b6r4b_08_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r4b_08_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4b_08_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4b_08_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4b_08_od4_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b6r4b_08_od4_g0 :
    OnRect 10361 10368 27984 27988 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r4b_08_alpha 48 1 4
        6285 1024 6301 1024) :=
  b6r4b_08_gOddSeg 4 6285 1024 (by decide) 6301 1024 (by decide)
    b6r4b_08_od4_g0_boxes rfl b6r4b_08_od4_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
