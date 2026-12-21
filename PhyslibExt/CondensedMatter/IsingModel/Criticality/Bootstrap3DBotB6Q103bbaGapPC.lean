/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103bbaCore

/-!
# Tile-level gap boxes for `b6q1_03bba` (windows the parent `pcp114` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b6q1_03bba_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b6q1_03bba_m11 b6q1_03bba_m12 b6q1_03bba_m22
      b6q1_03bba_m11Col b6q1_03bba_m12Col b6q1_03bba_m22Col
      b6q1_03bba_hsI b6q1_03bba_hσI b6q1_03bba_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 20729 20736 55840 55850 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6q1_03bba_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6q1_03bba_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b6q1_03bba_m11 b6q1_03bba_m12 b6q1_03bba_m22
    b6q1_03bba_m11Col b6q1_03bba_m12Col b6q1_03bba_m22Col
    (by decide) (by decide) (by decide) b6q1_03bba_mat_ok
    b6q1_03bba_m11Col_ok b6q1_03bba_m12Col_ok b6q1_03bba_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b6q1_03bba_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b6q1_03bba_pPos b6q1_03bba_pNeg
      b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 20729 20736 55840 55850 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6q1_03bba_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b6q1_03bba_δ0I.Mem s35_scale
      (((55840 + 55850 - (20729 + 20736) : ℤ) : ℝ) / ((2 * 40000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b6q1_03bba_hδI.Mem s35_scale
      (((55850 - 55840 + (20736 - 20729) : ℤ) : ℝ) / ((2 * 40000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6q1_03bba_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6q1_03bba_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b6q1_03bba_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b6q1_03bba_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6q1_03bba_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b6q1_03bba_psi_ok
    b6q1_03bba_pPosCol_ok b6q1_03bba_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b6q1_03bba_od4_g0_0 :
    b6q1_03bba_odBoxOk 4
      ⟨6279, 6283, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_g0_1 :
    b6q1_03bba_odBoxOk 4
      ⟨6283, 6291, 1024, 42, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bba_od4_g0_2 :
    b6q1_03bba_odBoxOk 4
      ⟨6291, 6295, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private def b6q1_03bba_od4_g0_boxes : List OddFastBox :=
  [⟨6279, 6283, 1024, 48, 14, 1, false⟩, ⟨6283, 6291, 1024, 42, 17, 1, false⟩,
   ⟨6291, 6295, 1024, 48, 13, 1, false⟩]
private theorem b6q1_03bba_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6q1_03bba_pPos b6q1_03bba_pNeg b6q1_03bba_pPosCol b6q1_03bba_pNegCol
      20729 20736 55840 55850 40000 4 48 1 6295 1024 6279 1024 b6q1_03bba_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6q1_03bba_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6q1_03bba_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6q1_03bba_od4_g0_2 <|
  checkOddSegFast_nil (by decide)

private theorem b6q1_03bba_od4_g0 :
    OnRect 20729 20736 55840 55850 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6q1_03bba_alpha 48 1 4
        6279 1024 6295 1024) :=
  b6q1_03bba_gOddSeg 4 6279 1024 (by decide) 6295 1024 (by decide)
    b6q1_03bba_od4_g0_boxes rfl b6q1_03bba_od4_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
