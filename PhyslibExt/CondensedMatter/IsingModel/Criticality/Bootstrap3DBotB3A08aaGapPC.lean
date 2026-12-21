/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A08aaCore

/-!
# Tile-level gap boxes for `b3a_08aa` (windows the parent `pcp067` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b3a_08aa_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b3a_08aa_m11 b3a_08aa_m12 b3a_08aa_m22
      b3a_08aa_m11Col b3a_08aa_m12Col b3a_08aa_m22Col
      b3a_08aa_hsI b3a_08aa_hσI b3a_08aa_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 5170 5184 12480 12495 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b3a_08aa_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b3a_08aa_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b3a_08aa_m11 b3a_08aa_m12 b3a_08aa_m22
    b3a_08aa_m11Col b3a_08aa_m12Col b3a_08aa_m22Col
    (by decide) (by decide) (by decide) b3a_08aa_mat_ok
    b3a_08aa_m11Col_ok b3a_08aa_m12Col_ok b3a_08aa_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b3a_08aa_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b3a_08aa_pPos b3a_08aa_pNeg
      b3a_08aa_pPosCol b3a_08aa_pNegCol
      5170 5184 12480 12495 10000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 5170 5184 12480 12495 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3a_08aa_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b3a_08aa_δ0I.Mem s35_scale
      (((12480 + 12495 - (5170 + 5184) : ℤ) : ℝ) / ((2 * 10000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b3a_08aa_hδI.Mem s35_scale
      (((12495 - 12480 + (5184 - 5170) : ℤ) : ℝ) / ((2 * 10000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b3a_08aa_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b3a_08aa_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b3a_08aa_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b3a_08aa_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b3a_08aa_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b3a_08aa_psi_ok
    b3a_08aa_pPosCol_ok b3a_08aa_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b3a_08aa_od0_g0_0 :
    b3a_08aa_odBoxOk 0
      ⟨192, 193, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private def b3a_08aa_od0_g0_boxes : List OddFastBox :=
  [⟨192, 193, 64, 45, 11, 1, false⟩]
private theorem b3a_08aa_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3a_08aa_pPos b3a_08aa_pNeg b3a_08aa_pPosCol b3a_08aa_pNegCol
      5170 5184 12480 12495 10000 0 48 1 193 64 192 64 b3a_08aa_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3a_08aa_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b3a_08aa_od0_g0 :
    OnRect 5170 5184 12480 12495 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3a_08aa_alpha 48 1 0
        192 64 193 64) :=
  b3a_08aa_gOddSeg 0 192 64 (by decide) 193 64 (by decide)
    b3a_08aa_od0_g0_boxes rfl b3a_08aa_od0_g0_ok

private theorem b3a_08aa_od1_g0_0 :
    b3a_08aa_odBoxOk 1
      ⟨64, 65, 32, 46, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_08aa_od1_g0_1 :
    b3a_08aa_odBoxOk 1
      ⟨65, 66, 32, 46, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_08aa_od1_g0_2 :
    b3a_08aa_odBoxOk 1
      ⟨66, 67, 32, 46, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08aa_od1_g0_3 :
    b3a_08aa_odBoxOk 1
      ⟨67, 68, 32, 46, 13, 1, true⟩ = true := by
  decide +kernel
private def b3a_08aa_od1_g0_boxes : List OddFastBox :=
  [⟨64, 65, 32, 46, 14, 4, true⟩, ⟨65, 66, 32, 46, 13, 4, true⟩, ⟨66, 67, 32, 46, 14, 1, true⟩,
   ⟨67, 68, 32, 46, 13, 1, true⟩]
private theorem b3a_08aa_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3a_08aa_pPos b3a_08aa_pNeg b3a_08aa_pPosCol b3a_08aa_pNegCol
      5170 5184 12480 12495 10000 1 48 1 68 32 64 32 b3a_08aa_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3a_08aa_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_08aa_od1_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_08aa_od1_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_08aa_od1_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b3a_08aa_od1_g0 :
    OnRect 5170 5184 12480 12495 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3a_08aa_alpha 48 1 1
        64 32 68 32) :=
  b3a_08aa_gOddSeg 1 64 32 (by decide) 68 32 (by decide)
    b3a_08aa_od1_g0_boxes rfl b3a_08aa_od1_g0_ok

private theorem b3a_08aa_od2_g0_0 :
    b3a_08aa_odBoxOk 2
      ⟨1639, 1653, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08aa_od2_g0_1 :
    b3a_08aa_odBoxOk 2
      ⟨1653, 1667, 512, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08aa_od2_g0_2 :
    b3a_08aa_odBoxOk 2
      ⟨1667, 1674, 512, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08aa_od2_g0_3 :
    b3a_08aa_odBoxOk 2
      ⟨1674, 1681, 512, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08aa_od2_g0_4 :
    b3a_08aa_odBoxOk 2
      ⟨1681, 1688, 512, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08aa_od2_g0_5 :
    b3a_08aa_odBoxOk 2
      ⟨1688, 1695, 512, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08aa_od2_g0_6 :
    b3a_08aa_odBoxOk 2
      ⟨1695, 1702, 512, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08aa_od2_g0_7 :
    b3a_08aa_odBoxOk 2
      ⟨851, 858, 256, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08aa_od2_g0_8 :
    b3a_08aa_odBoxOk 2
      ⟨858, 865, 256, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08aa_od2_g0_9 :
    b3a_08aa_odBoxOk 2
      ⟨1730, 1751, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private def b3a_08aa_od2_g0_boxes : List OddFastBox :=
  [⟨1639, 1653, 512, 45, 13, 1, true⟩, ⟨1653, 1667, 512, 45, 15, 1, true⟩,
   ⟨1667, 1674, 512, 45, 14, 1, true⟩, ⟨1674, 1681, 512, 45, 15, 1, true⟩,
   ⟨1681, 1688, 512, 45, 16, 1, true⟩, ⟨1688, 1695, 512, 45, 15, 1, true⟩,
   ⟨1695, 1702, 512, 45, 14, 1, true⟩, ⟨851, 858, 256, 45, 16, 1, true⟩,
   ⟨858, 865, 256, 45, 13, 1, true⟩, ⟨1730, 1751, 512, 45, 13, 1, true⟩]
private theorem b3a_08aa_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3a_08aa_pPos b3a_08aa_pNeg b3a_08aa_pPosCol b3a_08aa_pNegCol
      5170 5184 12480 12495 10000 2 48 1 1751 512 1639 512 b3a_08aa_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3a_08aa_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_08aa_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_08aa_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_08aa_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_08aa_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_08aa_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_08aa_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_08aa_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_08aa_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_08aa_od2_g0_9 <|
  checkOddSegFast_nil (by decide)

private theorem b3a_08aa_od2_g0 :
    OnRect 5170 5184 12480 12495 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3a_08aa_alpha 48 1 2
        1639 512 1751 512) :=
  b3a_08aa_gOddSeg 2 1639 512 (by decide) 1751 512 (by decide)
    b3a_08aa_od2_g0_boxes rfl b3a_08aa_od2_g0_ok

private theorem b3a_08aa_od2_g1_0 :
    b3a_08aa_odBoxOk 2
      ⟨5235, 5275, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08aa_od2_g1_1 :
    b3a_08aa_odBoxOk 2
      ⟨5275, 5315, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private def b3a_08aa_od2_g1_boxes : List OddFastBox :=
  [⟨5235, 5275, 1024, 43, 11, 1, false⟩, ⟨5275, 5315, 1024, 43, 11, 1, false⟩]
private theorem b3a_08aa_od2_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3a_08aa_pPos b3a_08aa_pNeg b3a_08aa_pPosCol b3a_08aa_pNegCol
      5170 5184 12480 12495 10000 2 48 1 5315 1024 5235 1024 b3a_08aa_od2_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3a_08aa_od2_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_08aa_od2_g1_1 <|
  checkOddSegFast_nil (by decide)

private theorem b3a_08aa_od2_g1 :
    OnRect 5170 5184 12480 12495 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3a_08aa_alpha 48 1 2
        5235 1024 5315 1024) :=
  b3a_08aa_gOddSeg 2 5235 1024 (by decide) 5315 1024 (by decide)
    b3a_08aa_od2_g1_boxes rfl b3a_08aa_od2_g1_ok

private theorem b3a_08aa_od3_g0_0 :
    b3a_08aa_odBoxOk 3
      ⟨2235, 2259, 512, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08aa_od3_g0_1 :
    b3a_08aa_odBoxOk 3
      ⟨2259, 2271, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08aa_od3_g0_2 :
    b3a_08aa_odBoxOk 3
      ⟨2271, 2283, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08aa_od3_g0_3 :
    b3a_08aa_odBoxOk 3
      ⟨2283, 2295, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08aa_od3_g0_4 :
    b3a_08aa_odBoxOk 3
      ⟨2295, 2307, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08aa_od3_g0_5 :
    b3a_08aa_odBoxOk 3
      ⟨2307, 2313, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08aa_od3_g0_6 :
    b3a_08aa_odBoxOk 3
      ⟨2313, 2319, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08aa_od3_g0_7 :
    b3a_08aa_odBoxOk 3
      ⟨2319, 2331, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08aa_od3_g0_8 :
    b3a_08aa_odBoxOk 3
      ⟨2331, 2343, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08aa_od3_g0_9 :
    b3a_08aa_odBoxOk 3
      ⟨2343, 2355, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08aa_od3_g0_10 :
    b3a_08aa_odBoxOk 3
      ⟨2355, 2367, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08aa_od3_g0_11 :
    b3a_08aa_odBoxOk 3
      ⟨2367, 2379, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08aa_od3_g0_12 :
    b3a_08aa_odBoxOk 3
      ⟨2379, 2391, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08aa_od3_g0_13 :
    b3a_08aa_odBoxOk 3
      ⟨2391, 2403, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08aa_od3_g0_14 :
    b3a_08aa_odBoxOk 3
      ⟨2403, 2415, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08aa_od3_g0_15 :
    b3a_08aa_odBoxOk 3
      ⟨2415, 2427, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def b3a_08aa_od3_g0_boxes : List OddFastBox :=
  [⟨2235, 2259, 512, 44, 15, 1, true⟩, ⟨2259, 2271, 512, 44, 12, 1, true⟩,
   ⟨2271, 2283, 512, 44, 12, 1, true⟩, ⟨2283, 2295, 512, 44, 12, 1, true⟩,
   ⟨2295, 2307, 512, 44, 12, 1, true⟩, ⟨2307, 2313, 512, 44, 12, 1, false⟩,
   ⟨2313, 2319, 512, 44, 12, 1, false⟩, ⟨2319, 2331, 512, 44, 15, 1, false⟩,
   ⟨2331, 2343, 512, 44, 14, 1, false⟩, ⟨2343, 2355, 512, 44, 14, 1, false⟩,
   ⟨2355, 2367, 512, 44, 13, 1, false⟩, ⟨2367, 2379, 512, 44, 13, 1, false⟩,
   ⟨2379, 2391, 512, 44, 12, 1, false⟩, ⟨2391, 2403, 512, 44, 12, 1, false⟩,
   ⟨2403, 2415, 512, 44, 12, 1, false⟩, ⟨2415, 2427, 512, 44, 11, 1, false⟩]
private theorem b3a_08aa_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3a_08aa_pPos b3a_08aa_pNeg b3a_08aa_pPosCol b3a_08aa_pNegCol
      5170 5184 12480 12495 10000 3 48 1 2427 512 2235 512 b3a_08aa_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3a_08aa_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_08aa_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_08aa_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_08aa_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_08aa_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_08aa_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_08aa_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_08aa_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_08aa_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_08aa_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_08aa_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_08aa_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_08aa_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_08aa_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_08aa_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_08aa_od3_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem b3a_08aa_od3_g0 :
    OnRect 5170 5184 12480 12495 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3a_08aa_alpha 48 1 3
        2235 512 2427 512) :=
  b3a_08aa_gOddSeg 3 2235 512 (by decide) 2427 512 (by decide)
    b3a_08aa_od3_g0_boxes rfl b3a_08aa_od3_g0_ok

private theorem b3a_08aa_od4_g0_0 :
    b3a_08aa_odBoxOk 4
      ⟨5971, 6011, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08aa_od4_g0_1 :
    b3a_08aa_odBoxOk 4
      ⟨6011, 6051, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private def b3a_08aa_od4_g0_boxes : List OddFastBox :=
  [⟨5971, 6011, 1024, 43, 13, 1, false⟩, ⟨6011, 6051, 1024, 43, 13, 1, false⟩]
private theorem b3a_08aa_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3a_08aa_pPos b3a_08aa_pNeg b3a_08aa_pPosCol b3a_08aa_pNegCol
      5170 5184 12480 12495 10000 4 48 1 6051 1024 5971 1024 b3a_08aa_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3a_08aa_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_08aa_od4_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b3a_08aa_od4_g0 :
    OnRect 5170 5184 12480 12495 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3a_08aa_alpha 48 1 4
        5971 1024 6051 1024) :=
  b3a_08aa_gOddSeg 4 5971 1024 (by decide) 6051 1024 (by decide)
    b3a_08aa_od4_g0_boxes rfl b3a_08aa_od4_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
