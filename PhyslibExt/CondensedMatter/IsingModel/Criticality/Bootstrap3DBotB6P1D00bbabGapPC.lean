/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6P1D00bbabCore

/-!
# Tile-level gap boxes for `b6p1d_00bbab` (windows the parent `pcp113` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b6p1d_00bbab_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b6p1d_00bbab_m11 b6p1d_00bbab_m12 b6p1d_00bbab_m22
      b6p1d_00bbab_m11Col b6p1d_00bbab_m12Col b6p1d_00bbab_m22Col
      b6p1d_00bbab_hsI b6p1d_00bbab_hσI b6p1d_00bbab_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 41465 41472 111480 111500 80000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6p1d_00bbab_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6p1d_00bbab_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b6p1d_00bbab_m11 b6p1d_00bbab_m12 b6p1d_00bbab_m22
    b6p1d_00bbab_m11Col b6p1d_00bbab_m12Col b6p1d_00bbab_m22Col
    (by decide) (by decide) (by decide) b6p1d_00bbab_mat_ok
    b6p1d_00bbab_m11Col_ok b6p1d_00bbab_m12Col_ok b6p1d_00bbab_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b6p1d_00bbab_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b6p1d_00bbab_pPos b6p1d_00bbab_pNeg
      b6p1d_00bbab_pPosCol b6p1d_00bbab_pNegCol
      41465 41472 111480 111500 80000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 41465 41472 111480 111500 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6p1d_00bbab_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b6p1d_00bbab_δ0I.Mem s35_scale
      (((111480 + 111500 - (41465 + 41472) : ℤ) : ℝ) / ((2 * 80000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b6p1d_00bbab_hδI.Mem s35_scale
      (((111500 - 111480 + (41472 - 41465) : ℤ) : ℝ) / ((2 * 80000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6p1d_00bbab_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6p1d_00bbab_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b6p1d_00bbab_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b6p1d_00bbab_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6p1d_00bbab_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b6p1d_00bbab_psi_ok
    b6p1d_00bbab_pPosCol_ok b6p1d_00bbab_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b6p1d_00bbab_od3_g0_0 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4721, 4722, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_g0_1 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4722, 4723, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_g0_2 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4723, 4724, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_g0_3 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4724, 4725, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_g0_4 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4725, 4726, 1024, 50, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_g0_5 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4726, 4727, 1024, 50, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_g0_6 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4727, 4728, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_g0_7 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4728, 4729, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_g0_8 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4729, 4730, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_g0_9 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4730, 4731, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_g0_10 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4731, 4733, 1024, 50, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_g0_11 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4733, 4735, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbab_od3_g0_12 :
    b6p1d_00bbab_odBoxOk 3
      ⟨4735, 4737, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private def b6p1d_00bbab_od3_g0_boxes : List OddFastBox :=
  [⟨4721, 4722, 1024, 50, 17, 1, false⟩, ⟨4722, 4723, 1024, 50, 18, 1, false⟩,
   ⟨4723, 4724, 1024, 50, 18, 1, false⟩, ⟨4724, 4725, 1024, 50, 18, 1, false⟩,
   ⟨4725, 4726, 1024, 50, 19, 1, false⟩, ⟨4726, 4727, 1024, 50, 19, 1, false⟩,
   ⟨4727, 4728, 1024, 50, 18, 1, false⟩, ⟨4728, 4729, 1024, 50, 18, 1, false⟩,
   ⟨4729, 4730, 1024, 50, 18, 1, false⟩, ⟨4730, 4731, 1024, 50, 18, 1, false⟩,
   ⟨4731, 4733, 1024, 50, 20, 1, false⟩, ⟨4733, 4735, 1024, 50, 18, 1, false⟩,
   ⟨4735, 4737, 1024, 50, 16, 1, false⟩]
private theorem b6p1d_00bbab_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbab_pPos b6p1d_00bbab_pNeg b6p1d_00bbab_pPosCol b6p1d_00bbab_pNegCol
      41465 41472 111480 111500 80000 3 48 1 4737 1024 4721 1024 b6p1d_00bbab_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6p1d_00bbab_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6p1d_00bbab_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6p1d_00bbab_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6p1d_00bbab_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6p1d_00bbab_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6p1d_00bbab_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6p1d_00bbab_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6p1d_00bbab_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6p1d_00bbab_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6p1d_00bbab_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6p1d_00bbab_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6p1d_00bbab_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6p1d_00bbab_od3_g0_12 <|
  checkOddSegFast_nil (by decide)

private theorem b6p1d_00bbab_od3_g0 :
    OnRect 41465 41472 111480 111500 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6p1d_00bbab_alpha 48 1 3
        4721 1024 4737 1024) :=
  b6p1d_00bbab_gOddSeg 3 4721 1024 (by decide) 4737 1024 (by decide)
    b6p1d_00bbab_od3_g0_boxes rfl b6p1d_00bbab_od3_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
