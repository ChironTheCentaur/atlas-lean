/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A04aCore

/-!
# Tile-level gap boxes for `b3a_04a` (windows the parent `pcp109` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b3a_04a_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b3a_04a_m11 b3a_04a_m12 b3a_04a_m22
      b3a_04a_m11Col b3a_04a_m12Col b3a_04a_m22Col
      b3a_04a_hsI b3a_04a_hσI b3a_04a_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2585 2592 6120 6135 5000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b3a_04a_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b3a_04a_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b3a_04a_m11 b3a_04a_m12 b3a_04a_m22
    b3a_04a_m11Col b3a_04a_m12Col b3a_04a_m22Col
    (by decide) (by decide) (by decide) b3a_04a_mat_ok
    b3a_04a_m11Col_ok b3a_04a_m12Col_ok b3a_04a_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b3a_04a_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b3a_04a_pPos b3a_04a_pNeg
      b3a_04a_pPosCol b3a_04a_pNegCol
      2585 2592 6120 6135 5000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2585 2592 6120 6135 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3a_04a_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b3a_04a_δ0I.Mem s35_scale
      (((6120 + 6135 - (2585 + 2592) : ℤ) : ℝ) / ((2 * 5000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b3a_04a_hδI.Mem s35_scale
      (((6135 - 6120 + (2592 - 2585) : ℤ) : ℝ) / ((2 * 5000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b3a_04a_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b3a_04a_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b3a_04a_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b3a_04a_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b3a_04a_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b3a_04a_psi_ok
    b3a_04a_pPosCol_ok b3a_04a_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b3a_04a_od2_g0_0 :
    b3a_04a_odBoxOk 2
      ⟨3279, 3307, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_04a_od2_g0_1 :
    b3a_04a_odBoxOk 2
      ⟨3307, 3335, 1024, 45, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_04a_od2_g0_2 :
    b3a_04a_odBoxOk 2
      ⟨3335, 3349, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_04a_od2_g0_3 :
    b3a_04a_odBoxOk 2
      ⟨3349, 3363, 1024, 45, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_04a_od2_g0_4 :
    b3a_04a_odBoxOk 2
      ⟨3363, 3370, 1024, 51, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_04a_od2_g0_5 :
    b3a_04a_odBoxOk 2
      ⟨1685, 1692, 512, 45, 16, 5, true⟩ = true := by
  decide +kernel
private theorem b3a_04a_od2_g0_6 :
    b3a_04a_odBoxOk 2
      ⟨1692, 1699, 512, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_04a_od2_g0_7 :
    b3a_04a_odBoxOk 2
      ⟨1699, 1706, 512, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_04a_od2_g0_8 :
    b3a_04a_odBoxOk 2
      ⟨853, 860, 256, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_04a_od2_g0_9 :
    b3a_04a_odBoxOk 2
      ⟨860, 867, 256, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_04a_od2_g0_10 :
    b3a_04a_odBoxOk 2
      ⟨3468, 3503, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private def b3a_04a_od2_g0_boxes : List OddFastBox :=
  [⟨3279, 3307, 1024, 45, 13, 1, true⟩, ⟨3307, 3335, 1024, 45, 14, 4, true⟩,
   ⟨3335, 3349, 1024, 45, 15, 1, true⟩, ⟨3349, 3363, 1024, 45, 16, 4, true⟩,
   ⟨3363, 3370, 1024, 51, 15, 4, true⟩, ⟨1685, 1692, 512, 45, 16, 5, true⟩,
   ⟨1692, 1699, 512, 45, 15, 4, true⟩, ⟨1699, 1706, 512, 45, 14, 1, true⟩,
   ⟨853, 860, 256, 45, 15, 1, true⟩, ⟨860, 867, 256, 45, 13, 1, true⟩,
   ⟨3468, 3503, 1024, 45, 13, 1, true⟩]
private theorem b3a_04a_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3a_04a_pPos b3a_04a_pNeg b3a_04a_pPosCol b3a_04a_pNegCol
      2585 2592 6120 6135 5000 2 48 1 3503 1024 3279 1024 b3a_04a_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3a_04a_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_04a_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_04a_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_04a_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_04a_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_04a_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_04a_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_04a_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_04a_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_04a_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_04a_od2_g0_10 <|
  checkOddSegFast_nil (by decide)

private theorem b3a_04a_od2_g0 :
    OnRect 2585 2592 6120 6135 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3a_04a_alpha 48 1 2
        3279 1024 3503 1024) :=
  b3a_04a_gOddSeg 2 3279 1024 (by decide) 3503 1024 (by decide)
    b3a_04a_od2_g0_boxes rfl b3a_04a_od2_g0_ok

private theorem b3a_04a_od3_g0_0 :
    b3a_04a_odBoxOk 3
      ⟨2263, 2279, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_04a_od3_g0_1 :
    b3a_04a_odBoxOk 3
      ⟨2279, 2295, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_04a_od3_g0_2 :
    b3a_04a_odBoxOk 3
      ⟨2295, 2311, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_04a_od3_g0_3 :
    b3a_04a_odBoxOk 3
      ⟨2311, 2319, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od3_g0_4 :
    b3a_04a_odBoxOk 3
      ⟨2319, 2327, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od3_g0_5 :
    b3a_04a_odBoxOk 3
      ⟨2327, 2335, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od3_g0_6 :
    b3a_04a_odBoxOk 3
      ⟨2335, 2351, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od3_g0_7 :
    b3a_04a_odBoxOk 3
      ⟨2351, 2367, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od3_g0_8 :
    b3a_04a_odBoxOk 3
      ⟨2367, 2379, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od3_g0_9 :
    b3a_04a_odBoxOk 3
      ⟨2379, 2391, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def b3a_04a_od3_g0_boxes : List OddFastBox :=
  [⟨2263, 2279, 512, 44, 12, 1, true⟩, ⟨2279, 2295, 512, 44, 12, 1, true⟩,
   ⟨2295, 2311, 512, 44, 12, 1, true⟩, ⟨2311, 2319, 512, 44, 12, 1, false⟩,
   ⟨2319, 2327, 512, 44, 12, 1, false⟩, ⟨2327, 2335, 512, 44, 12, 1, false⟩,
   ⟨2335, 2351, 512, 44, 14, 1, false⟩, ⟨2351, 2367, 512, 44, 13, 1, false⟩,
   ⟨2367, 2379, 512, 44, 12, 1, false⟩, ⟨2379, 2391, 512, 44, 12, 1, false⟩]
private theorem b3a_04a_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3a_04a_pPos b3a_04a_pNeg b3a_04a_pPosCol b3a_04a_pNegCol
      2585 2592 6120 6135 5000 3 48 1 2391 512 2263 512 b3a_04a_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3a_04a_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_04a_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_04a_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_04a_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_04a_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_04a_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_04a_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_04a_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_04a_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_04a_od3_g0_9 <|
  checkOddSegFast_nil (by decide)

private theorem b3a_04a_od3_g0 :
    OnRect 2585 2592 6120 6135 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3a_04a_alpha 48 1 3
        2263 512 2391 512) :=
  b3a_04a_gOddSeg 3 2263 512 (by decide) 2391 512 (by decide)
    b3a_04a_od3_g0_boxes rfl b3a_04a_od3_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
