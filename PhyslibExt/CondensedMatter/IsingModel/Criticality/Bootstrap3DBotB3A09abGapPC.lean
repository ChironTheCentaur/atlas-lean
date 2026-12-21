/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09abCore

/-!
# Tile-level gap boxes for `b3a_09ab` (windows the parent `pcp068` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b3a_09ab_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b3a_09ab_m11 b3a_09ab_m12 b3a_09ab_m22
      b3a_09ab_m11Col b3a_09ab_m12Col b3a_09ab_m22Col
      b3a_09ab_hsI b3a_09ab_hσI b3a_09ab_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 5170 5184 12555 12570 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b3a_09ab_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b3a_09ab_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b3a_09ab_m11 b3a_09ab_m12 b3a_09ab_m22
    b3a_09ab_m11Col b3a_09ab_m12Col b3a_09ab_m22Col
    (by decide) (by decide) (by decide) b3a_09ab_mat_ok
    b3a_09ab_m11Col_ok b3a_09ab_m12Col_ok b3a_09ab_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b3a_09ab_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b3a_09ab_pPos b3a_09ab_pNeg
      b3a_09ab_pPosCol b3a_09ab_pNegCol
      5170 5184 12555 12570 10000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 5170 5184 12555 12570 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3a_09ab_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b3a_09ab_δ0I.Mem s35_scale
      (((12555 + 12570 - (5170 + 5184) : ℤ) : ℝ) / ((2 * 10000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b3a_09ab_hδI.Mem s35_scale
      (((12570 - 12555 + (5184 - 5170) : ℤ) : ℝ) / ((2 * 10000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b3a_09ab_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b3a_09ab_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b3a_09ab_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b3a_09ab_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b3a_09ab_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b3a_09ab_psi_ok
    b3a_09ab_pPosCol_ok b3a_09ab_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b3a_09ab_od0_g0_0 :
    b3a_09ab_odBoxOk 0
      ⟨192, 193, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private def b3a_09ab_od0_g0_boxes : List OddFastBox :=
  [⟨192, 193, 64, 45, 12, 1, false⟩]
private theorem b3a_09ab_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3a_09ab_pPos b3a_09ab_pNeg b3a_09ab_pPosCol b3a_09ab_pNegCol
      5170 5184 12555 12570 10000 0 48 1 193 64 192 64 b3a_09ab_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3a_09ab_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b3a_09ab_od0_g0 :
    OnRect 5170 5184 12555 12570 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3a_09ab_alpha 48 1 0
        192 64 193 64) :=
  b3a_09ab_gOddSeg 0 192 64 (by decide) 193 64 (by decide)
    b3a_09ab_od0_g0_boxes rfl b3a_09ab_od0_g0_ok

private theorem b3a_09ab_od1_g0_0 :
    b3a_09ab_odBoxOk 1
      ⟨256, 259, 128, 46, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od1_g0_1 :
    b3a_09ab_odBoxOk 1
      ⟨259, 262, 128, 46, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od1_g0_2 :
    b3a_09ab_odBoxOk 1
      ⟨262, 265, 128, 46, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od1_g0_3 :
    b3a_09ab_odBoxOk 1
      ⟨265, 268, 128, 46, 13, 1, true⟩ = true := by
  decide +kernel
private def b3a_09ab_od1_g0_boxes : List OddFastBox :=
  [⟨256, 259, 128, 46, 15, 4, true⟩, ⟨259, 262, 128, 46, 14, 4, true⟩,
   ⟨262, 265, 128, 46, 14, 1, true⟩, ⟨265, 268, 128, 46, 13, 1, true⟩]
private theorem b3a_09ab_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3a_09ab_pPos b3a_09ab_pNeg b3a_09ab_pPosCol b3a_09ab_pNegCol
      5170 5184 12555 12570 10000 1 48 1 268 128 256 128 b3a_09ab_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3a_09ab_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_09ab_od1_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_09ab_od1_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_09ab_od1_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b3a_09ab_od1_g0 :
    OnRect 5170 5184 12555 12570 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3a_09ab_alpha 48 1 1
        256 128 268 128) :=
  b3a_09ab_gOddSeg 1 256 128 (by decide) 268 128 (by decide)
    b3a_09ab_od1_g0_boxes rfl b3a_09ab_od1_g0_ok

private theorem b3a_09ab_od2_g0_0 :
    b3a_09ab_odBoxOk 2
      ⟨3295, 3317, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_g0_1 :
    b3a_09ab_odBoxOk 2
      ⟨3317, 3339, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_g0_2 :
    b3a_09ab_odBoxOk 2
      ⟨3339, 3350, 1024, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_g0_3 :
    b3a_09ab_odBoxOk 2
      ⟨3350, 3361, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_g0_4 :
    b3a_09ab_odBoxOk 2
      ⟨3361, 3372, 1024, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_g0_5 :
    b3a_09ab_odBoxOk 2
      ⟨3372, 3383, 1024, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_g0_6 :
    b3a_09ab_odBoxOk 2
      ⟨3383, 3394, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_g0_7 :
    b3a_09ab_odBoxOk 2
      ⟨1697, 1708, 512, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_g0_8 :
    b3a_09ab_odBoxOk 2
      ⟨1708, 1719, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_g0_9 :
    b3a_09ab_odBoxOk 2
      ⟨3438, 3471, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private def b3a_09ab_od2_g0_boxes : List OddFastBox :=
  [⟨3295, 3317, 1024, 45, 13, 1, true⟩, ⟨3317, 3339, 1024, 45, 15, 1, true⟩,
   ⟨3339, 3350, 1024, 45, 14, 1, true⟩, ⟨3350, 3361, 1024, 45, 15, 1, true⟩,
   ⟨3361, 3372, 1024, 45, 17, 1, true⟩, ⟨3372, 3383, 1024, 45, 17, 1, true⟩,
   ⟨3383, 3394, 1024, 45, 15, 1, true⟩, ⟨1697, 1708, 512, 45, 17, 1, true⟩,
   ⟨1708, 1719, 512, 45, 13, 1, true⟩, ⟨3438, 3471, 1024, 45, 13, 1, true⟩]
private theorem b3a_09ab_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3a_09ab_pPos b3a_09ab_pNeg b3a_09ab_pPosCol b3a_09ab_pNegCol
      5170 5184 12555 12570 10000 2 48 1 3471 1024 3295 1024 b3a_09ab_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3a_09ab_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_09ab_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_09ab_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_09ab_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_09ab_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_09ab_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_09ab_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_09ab_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_09ab_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_09ab_od2_g0_9 <|
  checkOddSegFast_nil (by decide)

private theorem b3a_09ab_od2_g0 :
    OnRect 5170 5184 12555 12570 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3a_09ab_alpha 48 1 2
        3295 1024 3471 1024) :=
  b3a_09ab_gOddSeg 2 3295 1024 (by decide) 3471 1024 (by decide)
    b3a_09ab_od2_g0_boxes rfl b3a_09ab_od2_g0_ok

private theorem b3a_09ab_od2_g1_0 :
    b3a_09ab_odBoxOk 2
      ⟨5243, 5271, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_g1_1 :
    b3a_09ab_odBoxOk 2
      ⟨5271, 5299, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_g1_2 :
    b3a_09ab_odBoxOk 2
      ⟨5299, 5327, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_g1_3 :
    b3a_09ab_odBoxOk 2
      ⟨5327, 5355, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private def b3a_09ab_od2_g1_boxes : List OddFastBox :=
  [⟨5243, 5271, 1024, 43, 11, 1, false⟩, ⟨5271, 5299, 1024, 43, 11, 1, false⟩,
   ⟨5299, 5327, 1024, 43, 11, 1, false⟩, ⟨5327, 5355, 1024, 43, 11, 1, false⟩]
private theorem b3a_09ab_od2_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3a_09ab_pPos b3a_09ab_pNeg b3a_09ab_pPosCol b3a_09ab_pNegCol
      5170 5184 12555 12570 10000 2 48 1 5355 1024 5243 1024 b3a_09ab_od2_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3a_09ab_od2_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_09ab_od2_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_09ab_od2_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_09ab_od2_g1_3 <|
  checkOddSegFast_nil (by decide)

private theorem b3a_09ab_od2_g1 :
    OnRect 5170 5184 12555 12570 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3a_09ab_alpha 48 1 2
        5243 1024 5355 1024) :=
  b3a_09ab_gOddSeg 2 5243 1024 (by decide) 5355 1024 (by decide)
    b3a_09ab_od2_g1_boxes rfl b3a_09ab_od2_g1_ok

private theorem b3a_09ab_od3_g0_0 :
    b3a_09ab_odBoxOk 3
      ⟨2258, 2277, 512, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od3_g0_1 :
    b3a_09ab_odBoxOk 3
      ⟨4554, 4573, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od3_g0_2 :
    b3a_09ab_odBoxOk 3
      ⟨4573, 4592, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od3_g0_3 :
    b3a_09ab_odBoxOk 3
      ⟨4592, 4611, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od3_g0_4 :
    b3a_09ab_odBoxOk 3
      ⟨4611, 4630, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od3_g0_5 :
    b3a_09ab_odBoxOk 3
      ⟨4630, 4649, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od3_g0_6 :
    b3a_09ab_odBoxOk 3
      ⟨4649, 4668, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od3_g0_7 :
    b3a_09ab_odBoxOk 3
      ⟨4668, 4687, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od3_g0_8 :
    b3a_09ab_odBoxOk 3
      ⟨4687, 4706, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od3_g0_9 :
    b3a_09ab_odBoxOk 3
      ⟨4706, 4725, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od3_g0_10 :
    b3a_09ab_odBoxOk 3
      ⟨4725, 4744, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od3_g0_11 :
    b3a_09ab_odBoxOk 3
      ⟨4744, 4763, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od3_g0_12 :
    b3a_09ab_odBoxOk 3
      ⟨4763, 4782, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od3_g0_13 :
    b3a_09ab_odBoxOk 3
      ⟨4782, 4801, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od3_g0_14 :
    b3a_09ab_odBoxOk 3
      ⟨4801, 4820, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def b3a_09ab_od3_g0_boxes : List OddFastBox :=
  [⟨2258, 2277, 512, 44, 14, 1, true⟩, ⟨4554, 4573, 1024, 44, 12, 1, true⟩,
   ⟨4573, 4592, 1024, 44, 12, 1, true⟩, ⟨4592, 4611, 1024, 44, 13, 1, true⟩,
   ⟨4611, 4630, 1024, 44, 14, 1, false⟩, ⟨4630, 4649, 1024, 44, 14, 1, false⟩,
   ⟨4649, 4668, 1024, 44, 14, 1, false⟩, ⟨4668, 4687, 1024, 44, 14, 1, false⟩,
   ⟨4687, 4706, 1024, 44, 14, 1, false⟩, ⟨4706, 4725, 1024, 44, 13, 1, false⟩,
   ⟨4725, 4744, 1024, 44, 13, 1, false⟩, ⟨4744, 4763, 1024, 44, 12, 1, false⟩,
   ⟨4763, 4782, 1024, 44, 12, 1, false⟩, ⟨4782, 4801, 1024, 44, 12, 1, false⟩,
   ⟨4801, 4820, 1024, 44, 12, 1, false⟩]
private theorem b3a_09ab_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3a_09ab_pPos b3a_09ab_pNeg b3a_09ab_pPosCol b3a_09ab_pNegCol
      5170 5184 12555 12570 10000 3 48 1 4820 1024 2258 512 b3a_09ab_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3a_09ab_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_09ab_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_09ab_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_09ab_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_09ab_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_09ab_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_09ab_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_09ab_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_09ab_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_09ab_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_09ab_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_09ab_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_09ab_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_09ab_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b3a_09ab_od3_g0_14 <|
  checkOddSegFast_nil (by decide)

private theorem b3a_09ab_od3_g0 :
    OnRect 5170 5184 12555 12570 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3a_09ab_alpha 48 1 3
        2258 512 4820 1024) :=
  b3a_09ab_gOddSeg 3 2258 512 (by decide) 4820 1024 (by decide)
    b3a_09ab_od3_g0_boxes rfl b3a_09ab_od3_g0_ok

private theorem b3a_09ab_od4_g0_0 :
    b3a_09ab_odBoxOk 4
      ⟨6011, 6043, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private def b3a_09ab_od4_g0_boxes : List OddFastBox :=
  [⟨6011, 6043, 1024, 43, 13, 1, false⟩]
private theorem b3a_09ab_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3a_09ab_pPos b3a_09ab_pNeg b3a_09ab_pPosCol b3a_09ab_pNegCol
      5170 5184 12555 12570 10000 4 48 1 6043 1024 6011 1024 b3a_09ab_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3a_09ab_od4_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b3a_09ab_od4_g0 :
    OnRect 5170 5184 12555 12570 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3a_09ab_alpha 48 1 4
        6011 1024 6043 1024) :=
  b3a_09ab_gOddSeg 4 6011 1024 (by decide) 6043 1024 (by decide)
    b3a_09ab_od4_g0_boxes rfl b3a_09ab_od4_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
