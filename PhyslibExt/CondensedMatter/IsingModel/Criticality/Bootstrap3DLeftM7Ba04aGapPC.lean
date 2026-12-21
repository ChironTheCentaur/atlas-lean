/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba04aCore

/-!
# Tile-level gap boxes for `m7ba_04a` (windows the parent `pcp086` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7ba_04a_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7ba_04a_m11 m7ba_04a_m12 m7ba_04a_m22
      m7ba_04a_m11Col m7ba_04a_m12Col m7ba_04a_m22Col
      m7ba_04a_hsI m7ba_04a_hσI m7ba_04a_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1024 1027 2620 2625 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7ba_04a_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7ba_04a_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7ba_04a_m11 m7ba_04a_m12 m7ba_04a_m22
    m7ba_04a_m11Col m7ba_04a_m12Col m7ba_04a_m22Col
    (by decide) (by decide) (by decide) m7ba_04a_mat_ok
    m7ba_04a_m11Col_ok m7ba_04a_m12Col_ok m7ba_04a_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7ba_04a_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7ba_04a_pPos m7ba_04a_pNeg
      m7ba_04a_pPosCol m7ba_04a_pNegCol
      1024 1027 2620 2625 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1024 1027 2620 2625 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7ba_04a_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7ba_04a_δ0I.Mem s35_scale
      (((2620 + 2625 - (1024 + 1027) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7ba_04a_hδI.Mem s35_scale
      (((2625 - 2620 + (1027 - 1024) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7ba_04a_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7ba_04a_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7ba_04a_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7ba_04a_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7ba_04a_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7ba_04a_psi_ok
    m7ba_04a_pPosCol_ok m7ba_04a_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7ba_04a_od2_g0_0 :
    m7ba_04a_odBoxOk 2
      ⟨417, 425, 128, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_1 :
    m7ba_04a_odBoxOk 2
      ⟨425, 433, 128, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_2 :
    m7ba_04a_odBoxOk 2
      ⟨433, 441, 128, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_3 :
    m7ba_04a_odBoxOk 2
      ⟨441, 449, 128, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_4 :
    m7ba_04a_odBoxOk 2
      ⟨449, 453, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_5 :
    m7ba_04a_odBoxOk 2
      ⟨453, 457, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_6 :
    m7ba_04a_odBoxOk 2
      ⟨457, 461, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_7 :
    m7ba_04a_odBoxOk 2
      ⟨461, 465, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_8 :
    m7ba_04a_odBoxOk 2
      ⟨465, 469, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_9 :
    m7ba_04a_odBoxOk 2
      ⟨469, 473, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_10 :
    m7ba_04a_odBoxOk 2
      ⟨473, 477, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_11 :
    m7ba_04a_odBoxOk 2
      ⟨477, 481, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_12 :
    m7ba_04a_odBoxOk 2
      ⟨481, 485, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_13 :
    m7ba_04a_odBoxOk 2
      ⟨485, 489, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_14 :
    m7ba_04a_odBoxOk 2
      ⟨489, 493, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_15 :
    m7ba_04a_odBoxOk 2
      ⟨493, 497, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_16 :
    m7ba_04a_odBoxOk 2
      ⟨497, 501, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_17 :
    m7ba_04a_odBoxOk 2
      ⟨501, 505, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_18 :
    m7ba_04a_odBoxOk 2
      ⟨505, 509, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_19 :
    m7ba_04a_odBoxOk 2
      ⟨509, 513, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_20 :
    m7ba_04a_odBoxOk 2
      ⟨513, 517, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_21 :
    m7ba_04a_odBoxOk 2
      ⟨517, 521, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_22 :
    m7ba_04a_odBoxOk 2
      ⟨521, 525, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_23 :
    m7ba_04a_odBoxOk 2
      ⟨525, 529, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_24 :
    m7ba_04a_odBoxOk 2
      ⟨529, 533, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_25 :
    m7ba_04a_odBoxOk 2
      ⟨533, 537, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_26 :
    m7ba_04a_odBoxOk 2
      ⟨537, 541, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_27 :
    m7ba_04a_odBoxOk 2
      ⟨541, 545, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_28 :
    m7ba_04a_odBoxOk 2
      ⟨545, 549, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_29 :
    m7ba_04a_odBoxOk 2
      ⟨549, 553, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_30 :
    m7ba_04a_odBoxOk 2
      ⟨553, 557, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_31 :
    m7ba_04a_odBoxOk 2
      ⟨557, 561, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_32 :
    m7ba_04a_odBoxOk 2
      ⟨561, 565, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_33 :
    m7ba_04a_odBoxOk 2
      ⟨565, 569, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_34 :
    m7ba_04a_odBoxOk 2
      ⟨569, 573, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_35 :
    m7ba_04a_odBoxOk 2
      ⟨573, 577, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_36 :
    m7ba_04a_odBoxOk 2
      ⟨577, 581, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_37 :
    m7ba_04a_odBoxOk 2
      ⟨581, 585, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_38 :
    m7ba_04a_odBoxOk 2
      ⟨585, 589, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_39 :
    m7ba_04a_odBoxOk 2
      ⟨589, 593, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_40 :
    m7ba_04a_odBoxOk 2
      ⟨593, 597, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_41 :
    m7ba_04a_odBoxOk 2
      ⟨597, 601, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_42 :
    m7ba_04a_odBoxOk 2
      ⟨601, 605, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_43 :
    m7ba_04a_odBoxOk 2
      ⟨605, 609, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_44 :
    m7ba_04a_odBoxOk 2
      ⟨609, 613, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_45 :
    m7ba_04a_odBoxOk 2
      ⟨613, 617, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_46 :
    m7ba_04a_odBoxOk 2
      ⟨617, 621, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_47 :
    m7ba_04a_odBoxOk 2
      ⟨621, 625, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_48 :
    m7ba_04a_odBoxOk 2
      ⟨625, 629, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_49 :
    m7ba_04a_odBoxOk 2
      ⟨629, 633, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_50 :
    m7ba_04a_odBoxOk 2
      ⟨633, 641, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od2_g0_51 :
    m7ba_04a_odBoxOk 2
      ⟨641, 647, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private def m7ba_04a_od2_g0_boxes : List OddFastBox :=
  [⟨417, 425, 128, 45, 11, 1, true⟩, ⟨425, 433, 128, 45, 12, 1, true⟩,
   ⟨433, 441, 128, 45, 12, 1, true⟩, ⟨441, 449, 128, 45, 13, 1, true⟩,
   ⟨449, 453, 128, 45, 11, 1, false⟩, ⟨453, 457, 128, 45, 11, 1, false⟩,
   ⟨457, 461, 128, 45, 11, 1, false⟩, ⟨461, 465, 128, 45, 11, 1, false⟩,
   ⟨465, 469, 128, 45, 11, 1, false⟩, ⟨469, 473, 128, 45, 11, 1, false⟩,
   ⟨473, 477, 128, 45, 11, 1, false⟩, ⟨477, 481, 128, 45, 11, 1, false⟩,
   ⟨481, 485, 128, 45, 11, 1, false⟩, ⟨485, 489, 128, 45, 11, 1, false⟩,
   ⟨489, 493, 128, 45, 11, 1, false⟩, ⟨493, 497, 128, 45, 11, 1, false⟩,
   ⟨497, 501, 128, 45, 11, 1, false⟩, ⟨501, 505, 128, 45, 11, 1, false⟩,
   ⟨505, 509, 128, 45, 11, 1, false⟩, ⟨509, 513, 128, 45, 11, 1, false⟩,
   ⟨513, 517, 128, 44, 11, 1, false⟩, ⟨517, 521, 128, 44, 11, 1, false⟩,
   ⟨521, 525, 128, 44, 11, 1, false⟩, ⟨525, 529, 128, 44, 11, 1, false⟩,
   ⟨529, 533, 128, 44, 11, 1, false⟩, ⟨533, 537, 128, 44, 11, 1, false⟩,
   ⟨537, 541, 128, 44, 11, 1, false⟩, ⟨541, 545, 128, 44, 11, 1, false⟩,
   ⟨545, 549, 128, 44, 11, 1, false⟩, ⟨549, 553, 128, 44, 11, 1, false⟩,
   ⟨553, 557, 128, 44, 11, 1, false⟩, ⟨557, 561, 128, 44, 11, 1, false⟩,
   ⟨561, 565, 128, 44, 11, 1, false⟩, ⟨565, 569, 128, 44, 11, 1, false⟩,
   ⟨569, 573, 128, 44, 11, 1, false⟩, ⟨573, 577, 128, 44, 11, 1, false⟩,
   ⟨577, 581, 128, 44, 11, 1, false⟩, ⟨581, 585, 128, 44, 11, 1, false⟩,
   ⟨585, 589, 128, 44, 11, 1, false⟩, ⟨589, 593, 128, 44, 11, 1, false⟩,
   ⟨593, 597, 128, 44, 11, 1, false⟩, ⟨597, 601, 128, 44, 11, 1, false⟩,
   ⟨601, 605, 128, 44, 11, 1, false⟩, ⟨605, 609, 128, 44, 10, 1, false⟩,
   ⟨609, 613, 128, 44, 10, 1, false⟩, ⟨613, 617, 128, 44, 10, 1, false⟩,
   ⟨617, 621, 128, 44, 10, 1, false⟩, ⟨621, 625, 128, 44, 10, 1, false⟩,
   ⟨625, 629, 128, 44, 9, 1, false⟩, ⟨629, 633, 128, 44, 9, 1, false⟩,
   ⟨633, 641, 128, 44, 12, 1, false⟩, ⟨641, 647, 128, 43, 10, 1, false⟩]
private theorem m7ba_04a_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7ba_04a_pPos m7ba_04a_pNeg m7ba_04a_pPosCol m7ba_04a_pNegCol
      1024 1027 2620 2625 2000 2 48 1 647 128 417 128 m7ba_04a_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od2_g0_51 <|
  checkOddSegFast_nil (by decide)

private theorem m7ba_04a_od2_g0 :
    OnRect 1024 1027 2620 2625 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7ba_04a_alpha 48 1 2
        417 128 647 128) :=
  m7ba_04a_gOddSeg 2 417 128 (by decide) 647 128 (by decide)
    m7ba_04a_od2_g0_boxes rfl m7ba_04a_od2_g0_ok

private theorem m7ba_04a_od3_g0_0 :
    m7ba_04a_odBoxOk 3
      ⟨64, 65, 16, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od3_g0_1 :
    m7ba_04a_odBoxOk 3
      ⟨130, 131, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od3_g0_2 :
    m7ba_04a_odBoxOk 3
      ⟨131, 132, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od3_g0_3 :
    m7ba_04a_odBoxOk 3
      ⟨132, 133, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od3_g0_4 :
    m7ba_04a_odBoxOk 3
      ⟨133, 134, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od3_g0_5 :
    m7ba_04a_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od3_g0_6 :
    m7ba_04a_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od3_g0_7 :
    m7ba_04a_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od3_g0_8 :
    m7ba_04a_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od3_g0_9 :
    m7ba_04a_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od3_g0_10 :
    m7ba_04a_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od3_g0_11 :
    m7ba_04a_odBoxOk 3
      ⟨140, 141, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od3_g0_12 :
    m7ba_04a_odBoxOk 3
      ⟨141, 142, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od3_g0_13 :
    m7ba_04a_odBoxOk 3
      ⟨142, 143, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od3_g0_14 :
    m7ba_04a_odBoxOk 3
      ⟨143, 144, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od3_g0_15 :
    m7ba_04a_odBoxOk 3
      ⟨144, 145, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od3_g0_16 :
    m7ba_04a_odBoxOk 3
      ⟨145, 146, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od3_g0_17 :
    m7ba_04a_odBoxOk 3
      ⟨146, 147, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od3_g0_18 :
    m7ba_04a_odBoxOk 3
      ⟨147, 148, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od3_g0_19 :
    m7ba_04a_odBoxOk 3
      ⟨148, 149, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od3_g0_20 :
    m7ba_04a_odBoxOk 3
      ⟨149, 150, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od3_g0_21 :
    m7ba_04a_odBoxOk 3
      ⟨150, 151, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od3_g0_22 :
    m7ba_04a_odBoxOk 3
      ⟨151, 152, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od3_g0_23 :
    m7ba_04a_odBoxOk 3
      ⟨152, 153, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od3_g0_24 :
    m7ba_04a_odBoxOk 3
      ⟨153, 154, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od3_g0_25 :
    m7ba_04a_odBoxOk 3
      ⟨154, 155, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od3_g0_26 :
    m7ba_04a_odBoxOk 3
      ⟨155, 156, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od3_g0_27 :
    m7ba_04a_odBoxOk 3
      ⟨156, 157, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od3_g0_28 :
    m7ba_04a_odBoxOk 3
      ⟨157, 158, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od3_g0_29 :
    m7ba_04a_odBoxOk 3
      ⟨158, 159, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od3_g0_30 :
    m7ba_04a_odBoxOk 3
      ⟨159, 160, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od3_g0_31 :
    m7ba_04a_odBoxOk 3
      ⟨160, 161, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od3_g0_32 :
    m7ba_04a_odBoxOk 3
      ⟨161, 162, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od3_g0_33 :
    m7ba_04a_odBoxOk 3
      ⟨162, 163, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od3_g0_34 :
    m7ba_04a_odBoxOk 3
      ⟨163, 164, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od3_g0_35 :
    m7ba_04a_odBoxOk 3
      ⟨164, 165, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od3_g0_36 :
    m7ba_04a_odBoxOk 3
      ⟨165, 166, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od3_g0_37 :
    m7ba_04a_odBoxOk 3
      ⟨166, 167, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od3_g0_38 :
    m7ba_04a_odBoxOk 3
      ⟨167, 169, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od3_g0_39 :
    m7ba_04a_odBoxOk 3
      ⟨338, 339, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private def m7ba_04a_od3_g0_boxes : List OddFastBox :=
  [⟨64, 65, 16, 44, 16, 1, true⟩, ⟨130, 131, 32, 44, 11, 1, true⟩,
   ⟨131, 132, 32, 44, 11, 1, true⟩, ⟨132, 133, 32, 44, 11, 1, true⟩,
   ⟨133, 134, 32, 44, 11, 1, true⟩, ⟨134, 135, 32, 44, 12, 1, true⟩,
   ⟨135, 136, 32, 44, 12, 1, true⟩, ⟨136, 137, 32, 44, 12, 1, true⟩,
   ⟨137, 138, 32, 44, 12, 1, true⟩, ⟨138, 139, 32, 44, 12, 1, true⟩,
   ⟨139, 140, 32, 44, 12, 1, true⟩, ⟨140, 141, 32, 44, 12, 1, true⟩,
   ⟨141, 142, 32, 44, 12, 1, true⟩, ⟨142, 143, 32, 44, 12, 1, true⟩,
   ⟨143, 144, 32, 44, 12, 1, true⟩, ⟨144, 145, 32, 44, 14, 1, false⟩,
   ⟨145, 146, 32, 44, 13, 1, false⟩, ⟨146, 147, 32, 44, 13, 1, false⟩,
   ⟨147, 148, 32, 44, 13, 1, false⟩, ⟨148, 149, 32, 44, 12, 1, false⟩,
   ⟨149, 150, 32, 44, 12, 1, false⟩, ⟨150, 151, 32, 44, 12, 1, false⟩,
   ⟨151, 152, 32, 44, 12, 1, false⟩, ⟨152, 153, 32, 44, 12, 1, false⟩,
   ⟨153, 154, 32, 44, 12, 1, false⟩, ⟨154, 155, 32, 44, 12, 1, false⟩,
   ⟨155, 156, 32, 44, 12, 1, false⟩, ⟨156, 157, 32, 44, 12, 1, false⟩,
   ⟨157, 158, 32, 44, 11, 1, false⟩, ⟨158, 159, 32, 44, 11, 1, false⟩,
   ⟨159, 160, 32, 44, 11, 1, false⟩, ⟨160, 161, 32, 43, 11, 1, false⟩,
   ⟨161, 162, 32, 43, 11, 1, false⟩, ⟨162, 163, 32, 43, 11, 1, false⟩,
   ⟨163, 164, 32, 43, 10, 1, false⟩, ⟨164, 165, 32, 43, 10, 1, false⟩,
   ⟨165, 166, 32, 43, 10, 1, false⟩, ⟨166, 167, 32, 43, 10, 1, false⟩,
   ⟨167, 169, 32, 43, 12, 1, false⟩, ⟨338, 339, 64, 43, 9, 1, false⟩]
private theorem m7ba_04a_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7ba_04a_pPos m7ba_04a_pNeg m7ba_04a_pPosCol m7ba_04a_pNegCol
      1024 1027 2620 2625 2000 3 48 1 339 64 64 16 m7ba_04a_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od3_g0_39 <|
  checkOddSegFast_nil (by decide)

private theorem m7ba_04a_od3_g0 :
    OnRect 1024 1027 2620 2625 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7ba_04a_alpha 48 1 3
        64 16 339 64) :=
  m7ba_04a_gOddSeg 3 64 16 (by decide) 339 64 (by decide)
    m7ba_04a_od3_g0_boxes rfl m7ba_04a_od3_g0_ok

private theorem m7ba_04a_od4_g0_0 :
    m7ba_04a_odBoxOk 4
      ⟨3029, 3049, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od4_g0_1 :
    m7ba_04a_odBoxOk 4
      ⟨3049, 3059, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od4_g0_2 :
    m7ba_04a_odBoxOk 4
      ⟨3059, 3069, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od4_g0_3 :
    m7ba_04a_odBoxOk 4
      ⟨3069, 3079, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od4_g0_4 :
    m7ba_04a_odBoxOk 4
      ⟨3079, 3089, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od4_g0_5 :
    m7ba_04a_odBoxOk 4
      ⟨3089, 3099, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od4_g0_6 :
    m7ba_04a_odBoxOk 4
      ⟨3099, 3109, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od4_g0_7 :
    m7ba_04a_odBoxOk 4
      ⟨3109, 3119, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od4_g0_8 :
    m7ba_04a_odBoxOk 4
      ⟨3119, 3129, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od4_g0_9 :
    m7ba_04a_odBoxOk 4
      ⟨3129, 3139, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od4_g0_10 :
    m7ba_04a_odBoxOk 4
      ⟨3139, 3149, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od4_g0_11 :
    m7ba_04a_odBoxOk 4
      ⟨3149, 3159, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od4_g0_12 :
    m7ba_04a_odBoxOk 4
      ⟨3159, 3179, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od4_g0_13 :
    m7ba_04a_odBoxOk 4
      ⟨3179, 3189, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
private def m7ba_04a_od4_g0_boxes : List OddFastBox :=
  [⟨3029, 3049, 512, 43, 11, 1, false⟩, ⟨3049, 3059, 512, 43, 10, 1, false⟩,
   ⟨3059, 3069, 512, 43, 11, 1, false⟩, ⟨3069, 3079, 512, 43, 11, 1, false⟩,
   ⟨3079, 3089, 512, 42, 11, 1, false⟩, ⟨3089, 3099, 512, 42, 11, 1, false⟩,
   ⟨3099, 3109, 512, 42, 12, 1, false⟩, ⟨3109, 3119, 512, 42, 12, 1, false⟩,
   ⟨3119, 3129, 512, 42, 11, 1, false⟩, ⟨3129, 3139, 512, 42, 11, 1, false⟩,
   ⟨3139, 3149, 512, 42, 11, 1, false⟩, ⟨3149, 3159, 512, 42, 10, 1, false⟩,
   ⟨3159, 3179, 512, 42, 12, 1, false⟩, ⟨3179, 3189, 512, 42, 9, 1, false⟩]
private theorem m7ba_04a_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7ba_04a_pPos m7ba_04a_pNeg m7ba_04a_pPosCol m7ba_04a_pNegCol
      1024 1027 2620 2625 2000 4 48 1 3189 512 3029 512 m7ba_04a_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od4_g0_13 <|
  checkOddSegFast_nil (by decide)

private theorem m7ba_04a_od4_g0 :
    OnRect 1024 1027 2620 2625 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7ba_04a_alpha 48 1 4
        3029 512 3189 512) :=
  m7ba_04a_gOddSeg 4 3029 512 (by decide) 3189 512 (by decide)
    m7ba_04a_od4_g0_boxes rfl m7ba_04a_od4_g0_ok

private theorem m7ba_04a_od5_g0_0 :
    m7ba_04a_odBoxOk 5
      ⟨1639, 1647, 256, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od5_g0_1 :
    m7ba_04a_odBoxOk 5
      ⟨1647, 1655, 256, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od5_g0_2 :
    m7ba_04a_odBoxOk 5
      ⟨1655, 1663, 256, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od5_g0_3 :
    m7ba_04a_odBoxOk 5
      ⟨1663, 1671, 256, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od5_g0_4 :
    m7ba_04a_odBoxOk 5
      ⟨1671, 1679, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od5_g0_5 :
    m7ba_04a_odBoxOk 5
      ⟨1679, 1687, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od5_g0_6 :
    m7ba_04a_odBoxOk 5
      ⟨1687, 1695, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od5_g0_7 :
    m7ba_04a_odBoxOk 5
      ⟨1695, 1703, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od5_g0_8 :
    m7ba_04a_odBoxOk 5
      ⟨1703, 1711, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od5_g0_9 :
    m7ba_04a_odBoxOk 5
      ⟨1711, 1719, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od5_g0_10 :
    m7ba_04a_odBoxOk 5
      ⟨1719, 1727, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od5_g0_11 :
    m7ba_04a_odBoxOk 5
      ⟨1727, 1735, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od5_g0_12 :
    m7ba_04a_odBoxOk 5
      ⟨1735, 1743, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od5_g0_13 :
    m7ba_04a_odBoxOk 5
      ⟨1743, 1751, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od5_g0_14 :
    m7ba_04a_odBoxOk 5
      ⟨1751, 1759, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od5_g0_15 :
    m7ba_04a_odBoxOk 5
      ⟨1759, 1767, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od5_g0_16 :
    m7ba_04a_odBoxOk 5
      ⟨1767, 1775, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od5_g0_17 :
    m7ba_04a_odBoxOk 5
      ⟨1775, 1783, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od5_g0_18 :
    m7ba_04a_odBoxOk 5
      ⟨1783, 1791, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od5_g0_19 :
    m7ba_04a_odBoxOk 5
      ⟨1791, 1799, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od5_g0_20 :
    m7ba_04a_odBoxOk 5
      ⟨1799, 1807, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od5_g0_21 :
    m7ba_04a_odBoxOk 5
      ⟨1807, 1815, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od5_g0_22 :
    m7ba_04a_odBoxOk 5
      ⟨1815, 1823, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od5_g0_23 :
    m7ba_04a_odBoxOk 5
      ⟨1823, 1831, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od5_g0_24 :
    m7ba_04a_odBoxOk 5
      ⟨1831, 1839, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od5_g0_25 :
    m7ba_04a_odBoxOk 5
      ⟨1839, 1847, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od5_g0_26 :
    m7ba_04a_odBoxOk 5
      ⟨1847, 1855, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_04a_od5_g0_27 :
    m7ba_04a_odBoxOk 5
      ⟨1855, 1863, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private def m7ba_04a_od5_g0_boxes : List OddFastBox :=
  [⟨1639, 1647, 256, 42, 10, 1, true⟩, ⟨1647, 1655, 256, 42, 10, 1, true⟩,
   ⟨1655, 1663, 256, 42, 10, 1, true⟩, ⟨1663, 1671, 256, 42, 10, 1, true⟩,
   ⟨1671, 1679, 256, 42, 11, 1, false⟩, ⟨1679, 1687, 256, 42, 11, 1, false⟩,
   ⟨1687, 1695, 256, 42, 11, 1, false⟩, ⟨1695, 1703, 256, 42, 11, 1, false⟩,
   ⟨1703, 1711, 256, 42, 11, 1, false⟩, ⟨1711, 1719, 256, 42, 10, 1, false⟩,
   ⟨1719, 1727, 256, 42, 10, 1, false⟩, ⟨1727, 1735, 256, 42, 10, 1, false⟩,
   ⟨1735, 1743, 256, 42, 10, 1, false⟩, ⟨1743, 1751, 256, 42, 11, 1, false⟩,
   ⟨1751, 1759, 256, 42, 11, 1, false⟩, ⟨1759, 1767, 256, 42, 11, 1, false⟩,
   ⟨1767, 1775, 256, 42, 11, 1, false⟩, ⟨1775, 1783, 256, 42, 11, 1, false⟩,
   ⟨1783, 1791, 256, 42, 11, 1, false⟩, ⟨1791, 1799, 256, 42, 11, 1, false⟩,
   ⟨1799, 1807, 256, 41, 11, 1, false⟩, ⟨1807, 1815, 256, 41, 11, 1, false⟩,
   ⟨1815, 1823, 256, 41, 11, 1, false⟩, ⟨1823, 1831, 256, 41, 11, 1, false⟩,
   ⟨1831, 1839, 256, 41, 11, 1, false⟩, ⟨1839, 1847, 256, 41, 10, 1, false⟩,
   ⟨1847, 1855, 256, 41, 10, 1, false⟩, ⟨1855, 1863, 256, 41, 10, 1, false⟩]
private theorem m7ba_04a_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7ba_04a_pPos m7ba_04a_pNeg m7ba_04a_pPosCol m7ba_04a_pNegCol
      1024 1027 2620 2625 2000 5 48 1 1863 256 1639 256 m7ba_04a_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od5_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od5_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od5_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od5_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od5_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od5_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od5_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od5_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od5_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_04a_od5_g0_27 <|
  checkOddSegFast_nil (by decide)

private theorem m7ba_04a_od5_g0 :
    OnRect 1024 1027 2620 2625 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7ba_04a_alpha 48 1 5
        1639 256 1863 256) :=
  m7ba_04a_gOddSeg 5 1639 256 (by decide) 1863 256 (by decide)
    m7ba_04a_od5_g0_boxes rfl m7ba_04a_od5_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
