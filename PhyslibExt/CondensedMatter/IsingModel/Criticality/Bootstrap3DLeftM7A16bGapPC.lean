/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A16bCore

/-!
# Tile-level gap boxes for `m7a_16b` (windows the parent `pcp099` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7a_16b_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7a_16b_m11 m7a_16b_m12 m7a_16b_m22
      m7a_16b_m11Col m7a_16b_m12Col m7a_16b_m22Col
      m7a_16b_hsI m7a_16b_hσI m7a_16b_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1024 1027 2565 2570 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7a_16b_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_16b_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7a_16b_m11 m7a_16b_m12 m7a_16b_m22
    m7a_16b_m11Col m7a_16b_m12Col m7a_16b_m22Col
    (by decide) (by decide) (by decide) m7a_16b_mat_ok
    m7a_16b_m11Col_ok m7a_16b_m12Col_ok m7a_16b_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7a_16b_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7a_16b_pPos m7a_16b_pNeg
      m7a_16b_pPosCol m7a_16b_pNegCol
      1024 1027 2565 2570 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1024 1027 2565 2570 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_16b_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7a_16b_δ0I.Mem s35_scale
      (((2565 + 2570 - (1024 + 1027) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7a_16b_hδI.Mem s35_scale
      (((2570 - 2565 + (1027 - 1024) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_16b_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_16b_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7a_16b_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7a_16b_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_16b_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7a_16b_psi_ok
    m7a_16b_pPosCol_ok m7a_16b_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7a_16b_od0_g0_0 :
    m7a_16b_odBoxOk 0
      ⟨384, 387, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od0_g0_1 :
    m7a_16b_odBoxOk 0
      ⟨387, 390, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
private def m7a_16b_od0_g0_boxes : List OddFastBox :=
  [⟨384, 387, 128, 45, 14, 1, false⟩, ⟨387, 390, 128, 45, 10, 1, false⟩]
private theorem m7a_16b_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_16b_pPos m7a_16b_pNeg m7a_16b_pPosCol m7a_16b_pNegCol
      1024 1027 2565 2570 2000 0 48 1 390 128 384 128 m7a_16b_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od0_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_16b_od0_g0 :
    OnRect 1024 1027 2565 2570 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_16b_alpha 48 1 0
        384 128 390 128) :=
  m7a_16b_gOddSeg 0 384 128 (by decide) 390 128 (by decide)
    m7a_16b_od0_g0_boxes rfl m7a_16b_od0_g0_ok

private theorem m7a_16b_od1_g0_0 :
    m7a_16b_odBoxOk 1
      ⟨512, 517, 256, 46, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_16b_od1_g0_1 :
    m7a_16b_odBoxOk 1
      ⟨517, 527, 256, 46, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_16b_od1_g0_2 :
    m7a_16b_odBoxOk 1
      ⟨527, 532, 256, 46, 12, 1, true⟩ = true := by
  decide +kernel
private def m7a_16b_od1_g0_boxes : List OddFastBox :=
  [⟨512, 517, 256, 46, 16, 4, true⟩, ⟨517, 527, 256, 46, 15, 4, true⟩,
   ⟨527, 532, 256, 46, 12, 1, true⟩]
private theorem m7a_16b_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_16b_pPos m7a_16b_pNeg m7a_16b_pPosCol m7a_16b_pNegCol
      1024 1027 2565 2570 2000 1 48 1 532 256 512 256 m7a_16b_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od1_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od1_g0_2 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_16b_od1_g0 :
    OnRect 1024 1027 2565 2570 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_16b_alpha 48 1 1
        512 256 532 256) :=
  m7a_16b_gOddSeg 1 512 256 (by decide) 532 256 (by decide)
    m7a_16b_od1_g0_boxes rfl m7a_16b_od1_g0_ok

private theorem m7a_16b_od2_g0_0 :
    m7a_16b_odBoxOk 2
      ⟨417, 421, 128, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_1 :
    m7a_16b_odBoxOk 2
      ⟨421, 425, 128, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_2 :
    m7a_16b_odBoxOk 2
      ⟨425, 429, 128, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_3 :
    m7a_16b_odBoxOk 2
      ⟨429, 433, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_4 :
    m7a_16b_odBoxOk 2
      ⟨433, 435, 128, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_5 :
    m7a_16b_odBoxOk 2
      ⟨435, 437, 128, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_6 :
    m7a_16b_odBoxOk 2
      ⟨437, 439, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_7 :
    m7a_16b_odBoxOk 2
      ⟨439, 441, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_8 :
    m7a_16b_odBoxOk 2
      ⟨441, 443, 128, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_9 :
    m7a_16b_odBoxOk 2
      ⟨443, 445, 128, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_10 :
    m7a_16b_odBoxOk 2
      ⟨445, 447, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_11 :
    m7a_16b_odBoxOk 2
      ⟨447, 449, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_12 :
    m7a_16b_odBoxOk 2
      ⟨449, 450, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_13 :
    m7a_16b_odBoxOk 2
      ⟨450, 451, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_14 :
    m7a_16b_odBoxOk 2
      ⟨451, 453, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_15 :
    m7a_16b_odBoxOk 2
      ⟨453, 455, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_16 :
    m7a_16b_odBoxOk 2
      ⟨455, 457, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_17 :
    m7a_16b_odBoxOk 2
      ⟨457, 459, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_18 :
    m7a_16b_odBoxOk 2
      ⟨459, 461, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_19 :
    m7a_16b_odBoxOk 2
      ⟨461, 463, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_20 :
    m7a_16b_odBoxOk 2
      ⟨463, 465, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_21 :
    m7a_16b_odBoxOk 2
      ⟨465, 467, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_22 :
    m7a_16b_odBoxOk 2
      ⟨467, 469, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_23 :
    m7a_16b_odBoxOk 2
      ⟨469, 473, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_24 :
    m7a_16b_odBoxOk 2
      ⟨473, 477, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_25 :
    m7a_16b_odBoxOk 2
      ⟨477, 481, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_26 :
    m7a_16b_odBoxOk 2
      ⟨481, 485, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_27 :
    m7a_16b_odBoxOk 2
      ⟨485, 489, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_28 :
    m7a_16b_odBoxOk 2
      ⟨489, 493, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_29 :
    m7a_16b_odBoxOk 2
      ⟨493, 497, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_30 :
    m7a_16b_odBoxOk 2
      ⟨497, 501, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_31 :
    m7a_16b_odBoxOk 2
      ⟨501, 505, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_32 :
    m7a_16b_odBoxOk 2
      ⟨505, 509, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_33 :
    m7a_16b_odBoxOk 2
      ⟨509, 513, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_34 :
    m7a_16b_odBoxOk 2
      ⟨513, 517, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_35 :
    m7a_16b_odBoxOk 2
      ⟨517, 521, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_36 :
    m7a_16b_odBoxOk 2
      ⟨521, 525, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_37 :
    m7a_16b_odBoxOk 2
      ⟨525, 529, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_38 :
    m7a_16b_odBoxOk 2
      ⟨529, 533, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_39 :
    m7a_16b_odBoxOk 2
      ⟨533, 537, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_40 :
    m7a_16b_odBoxOk 2
      ⟨537, 541, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_41 :
    m7a_16b_odBoxOk 2
      ⟨541, 545, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_42 :
    m7a_16b_odBoxOk 2
      ⟨545, 549, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_43 :
    m7a_16b_odBoxOk 2
      ⟨549, 553, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_44 :
    m7a_16b_odBoxOk 2
      ⟨553, 557, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_45 :
    m7a_16b_odBoxOk 2
      ⟨557, 561, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_46 :
    m7a_16b_odBoxOk 2
      ⟨561, 565, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_47 :
    m7a_16b_odBoxOk 2
      ⟨565, 569, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_48 :
    m7a_16b_odBoxOk 2
      ⟨569, 573, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_49 :
    m7a_16b_odBoxOk 2
      ⟨573, 575, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_50 :
    m7a_16b_odBoxOk 2
      ⟨575, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_51 :
    m7a_16b_odBoxOk 2
      ⟨577, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_52 :
    m7a_16b_odBoxOk 2
      ⟨579, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_53 :
    m7a_16b_odBoxOk 2
      ⟨581, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_54 :
    m7a_16b_odBoxOk 2
      ⟨583, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_55 :
    m7a_16b_odBoxOk 2
      ⟨585, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_56 :
    m7a_16b_odBoxOk 2
      ⟨587, 589, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_57 :
    m7a_16b_odBoxOk 2
      ⟨589, 591, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_58 :
    m7a_16b_odBoxOk 2
      ⟨591, 593, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_59 :
    m7a_16b_odBoxOk 2
      ⟨593, 595, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_60 :
    m7a_16b_odBoxOk 2
      ⟨595, 597, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_61 :
    m7a_16b_odBoxOk 2
      ⟨597, 601, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_62 :
    m7a_16b_odBoxOk 2
      ⟨601, 605, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_63 :
    m7a_16b_odBoxOk 2
      ⟨605, 609, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_64 :
    m7a_16b_odBoxOk 2
      ⟨609, 613, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_65 :
    m7a_16b_odBoxOk 2
      ⟨613, 617, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_66 :
    m7a_16b_odBoxOk 2
      ⟨617, 621, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od2_g0_67 :
    m7a_16b_odBoxOk 2
      ⟨621, 627, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def m7a_16b_od2_g0_boxes : List OddFastBox :=
  [⟨417, 421, 128, 45, 12, 1, true⟩, ⟨421, 425, 128, 45, 13, 1, true⟩,
   ⟨425, 429, 128, 45, 13, 1, true⟩, ⟨429, 433, 128, 45, 15, 1, true⟩,
   ⟨433, 435, 128, 45, 13, 1, true⟩, ⟨435, 437, 128, 45, 14, 1, true⟩,
   ⟨437, 439, 128, 45, 15, 1, true⟩, ⟨439, 441, 128, 45, 15, 1, true⟩,
   ⟨441, 443, 128, 45, 16, 1, true⟩, ⟨443, 445, 128, 45, 16, 1, true⟩,
   ⟨445, 447, 128, 45, 15, 1, true⟩, ⟨447, 449, 128, 45, 15, 1, true⟩,
   ⟨449, 450, 128, 45, 14, 1, false⟩, ⟨450, 451, 128, 45, 13, 1, false⟩,
   ⟨451, 453, 128, 45, 16, 1, false⟩, ⟨453, 455, 128, 45, 14, 1, false⟩,
   ⟨455, 457, 128, 45, 13, 1, false⟩, ⟨457, 459, 128, 45, 13, 1, false⟩,
   ⟨459, 461, 128, 45, 13, 1, false⟩, ⟨461, 463, 128, 45, 13, 1, false⟩,
   ⟨463, 465, 128, 45, 12, 1, false⟩, ⟨465, 467, 128, 45, 12, 1, false⟩,
   ⟨467, 469, 128, 45, 12, 1, false⟩, ⟨469, 473, 128, 45, 14, 1, false⟩,
   ⟨473, 477, 128, 45, 13, 1, false⟩, ⟨477, 481, 128, 45, 12, 1, false⟩,
   ⟨481, 485, 128, 45, 12, 1, false⟩, ⟨485, 489, 128, 45, 12, 1, false⟩,
   ⟨489, 493, 128, 45, 12, 1, false⟩, ⟨493, 497, 128, 45, 11, 1, false⟩,
   ⟨497, 501, 128, 45, 11, 1, false⟩, ⟨501, 505, 128, 45, 11, 1, false⟩,
   ⟨505, 509, 128, 45, 11, 1, false⟩, ⟨509, 513, 128, 45, 11, 1, false⟩,
   ⟨513, 517, 128, 44, 11, 1, false⟩, ⟨517, 521, 128, 44, 11, 1, false⟩,
   ⟨521, 525, 128, 44, 11, 1, false⟩, ⟨525, 529, 128, 44, 11, 1, false⟩,
   ⟨529, 533, 128, 44, 11, 1, false⟩, ⟨533, 537, 128, 44, 11, 1, false⟩,
   ⟨537, 541, 128, 44, 11, 1, false⟩, ⟨541, 545, 128, 44, 11, 1, false⟩,
   ⟨545, 549, 128, 44, 12, 1, false⟩, ⟨549, 553, 128, 44, 12, 1, false⟩,
   ⟨553, 557, 128, 44, 12, 1, false⟩, ⟨557, 561, 128, 44, 12, 1, false⟩,
   ⟨561, 565, 128, 44, 13, 1, false⟩, ⟨565, 569, 128, 44, 13, 1, false⟩,
   ⟨569, 573, 128, 44, 13, 1, false⟩, ⟨573, 575, 128, 44, 12, 1, false⟩,
   ⟨575, 577, 128, 44, 13, 1, false⟩, ⟨577, 579, 128, 44, 13, 1, false⟩,
   ⟨579, 581, 128, 44, 13, 1, false⟩, ⟨581, 583, 128, 44, 13, 1, false⟩,
   ⟨583, 585, 128, 44, 13, 1, false⟩, ⟨585, 587, 128, 44, 13, 1, false⟩,
   ⟨587, 589, 128, 44, 13, 1, false⟩, ⟨589, 591, 128, 44, 13, 1, false⟩,
   ⟨591, 593, 128, 44, 13, 1, false⟩, ⟨593, 595, 128, 44, 13, 1, false⟩,
   ⟨595, 597, 128, 44, 12, 1, false⟩, ⟨597, 601, 128, 44, 14, 1, false⟩,
   ⟨601, 605, 128, 44, 13, 1, false⟩, ⟨605, 609, 128, 44, 12, 1, false⟩,
   ⟨609, 613, 128, 44, 12, 1, false⟩, ⟨613, 617, 128, 44, 11, 1, false⟩,
   ⟨617, 621, 128, 44, 11, 1, false⟩, ⟨621, 627, 128, 44, 11, 1, false⟩]
private theorem m7a_16b_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_16b_pPos m7a_16b_pNeg m7a_16b_pPosCol m7a_16b_pNegCol
      1024 1027 2565 2570 2000 2 48 1 627 128 417 128 m7a_16b_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od2_g0_67 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_16b_od2_g0 :
    OnRect 1024 1027 2565 2570 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_16b_alpha 48 1 2
        417 128 627 128) :=
  m7a_16b_gOddSeg 2 417 128 (by decide) 627 128 (by decide)
    m7a_16b_od2_g0_boxes rfl m7a_16b_od2_g0_ok

private theorem m7a_16b_od3_g0_0 :
    m7a_16b_odBoxOk 3
      ⟨4237, 4269, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_16b_od3_g0_1 :
    m7a_16b_odBoxOk 3
      ⟨4269, 4301, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_16b_od3_g0_2 :
    m7a_16b_odBoxOk 3
      ⟨4301, 4333, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_16b_od3_g0_3 :
    m7a_16b_odBoxOk 3
      ⟨4333, 4365, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_16b_od3_g0_4 :
    m7a_16b_odBoxOk 3
      ⟨4365, 4397, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_16b_od3_g0_5 :
    m7a_16b_odBoxOk 3
      ⟨4397, 4429, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_16b_od3_g0_6 :
    m7a_16b_odBoxOk 3
      ⟨4429, 4461, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_16b_od3_g0_7 :
    m7a_16b_odBoxOk 3
      ⟨4461, 4493, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_16b_od3_g0_8 :
    m7a_16b_odBoxOk 3
      ⟨4493, 4525, 1024, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_16b_od3_g0_9 :
    m7a_16b_odBoxOk 3
      ⟨4525, 4541, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_16b_od3_g0_10 :
    m7a_16b_odBoxOk 3
      ⟨4541, 4557, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_16b_od3_g0_11 :
    m7a_16b_odBoxOk 3
      ⟨4557, 4573, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_16b_od3_g0_12 :
    m7a_16b_odBoxOk 3
      ⟨4573, 4589, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_16b_od3_g0_13 :
    m7a_16b_odBoxOk 3
      ⟨4589, 4605, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_16b_od3_g0_14 :
    m7a_16b_odBoxOk 3
      ⟨4605, 4621, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_16b_od3_g0_15 :
    m7a_16b_odBoxOk 3
      ⟨4621, 4637, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od3_g0_16 :
    m7a_16b_odBoxOk 3
      ⟨4637, 4653, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od3_g0_17 :
    m7a_16b_odBoxOk 3
      ⟨4653, 4669, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od3_g0_18 :
    m7a_16b_odBoxOk 3
      ⟨4669, 4685, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od3_g0_19 :
    m7a_16b_odBoxOk 3
      ⟨4685, 4701, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od3_g0_20 :
    m7a_16b_odBoxOk 3
      ⟨4701, 4717, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od3_g0_21 :
    m7a_16b_odBoxOk 3
      ⟨4717, 4733, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od3_g0_22 :
    m7a_16b_odBoxOk 3
      ⟨4733, 4749, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od3_g0_23 :
    m7a_16b_odBoxOk 3
      ⟨4749, 4765, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od3_g0_24 :
    m7a_16b_odBoxOk 3
      ⟨4765, 4781, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od3_g0_25 :
    m7a_16b_odBoxOk 3
      ⟨4781, 4797, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od3_g0_26 :
    m7a_16b_odBoxOk 3
      ⟨4797, 4813, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od3_g0_27 :
    m7a_16b_odBoxOk 3
      ⟨4813, 4845, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od3_g0_28 :
    m7a_16b_odBoxOk 3
      ⟨4845, 4877, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od3_g0_29 :
    m7a_16b_odBoxOk 3
      ⟨4877, 4909, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od3_g0_30 :
    m7a_16b_odBoxOk 3
      ⟨4909, 4941, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od3_g0_31 :
    m7a_16b_odBoxOk 3
      ⟨4941, 4973, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od3_g0_32 :
    m7a_16b_odBoxOk 3
      ⟨4973, 5005, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od3_g0_33 :
    m7a_16b_odBoxOk 3
      ⟨5005, 5053, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m7a_16b_od3_g0_boxes : List OddFastBox :=
  [⟨4237, 4269, 1024, 44, 12, 1, true⟩, ⟨4269, 4301, 1024, 44, 12, 1, true⟩,
   ⟨4301, 4333, 1024, 44, 12, 1, true⟩, ⟨4333, 4365, 1024, 44, 12, 1, true⟩,
   ⟨4365, 4397, 1024, 44, 13, 1, true⟩, ⟨4397, 4429, 1024, 44, 13, 1, true⟩,
   ⟨4429, 4461, 1024, 44, 14, 1, true⟩, ⟨4461, 4493, 1024, 44, 14, 1, true⟩,
   ⟨4493, 4525, 1024, 44, 14, 4, true⟩, ⟨4525, 4541, 1024, 44, 13, 1, true⟩,
   ⟨4541, 4557, 1024, 44, 13, 1, true⟩, ⟨4557, 4573, 1024, 44, 14, 1, true⟩,
   ⟨4573, 4589, 1024, 44, 14, 1, true⟩, ⟨4589, 4605, 1024, 44, 14, 1, true⟩,
   ⟨4605, 4621, 1024, 44, 14, 1, true⟩, ⟨4621, 4637, 1024, 44, 15, 1, false⟩,
   ⟨4637, 4653, 1024, 44, 14, 1, false⟩, ⟨4653, 4669, 1024, 44, 14, 1, false⟩,
   ⟨4669, 4685, 1024, 44, 14, 1, false⟩, ⟨4685, 4701, 1024, 44, 14, 1, false⟩,
   ⟨4701, 4717, 1024, 44, 13, 1, false⟩, ⟨4717, 4733, 1024, 44, 13, 1, false⟩,
   ⟨4733, 4749, 1024, 44, 12, 1, false⟩, ⟨4749, 4765, 1024, 44, 12, 1, false⟩,
   ⟨4765, 4781, 1024, 44, 12, 1, false⟩, ⟨4781, 4797, 1024, 44, 12, 1, false⟩,
   ⟨4797, 4813, 1024, 44, 12, 1, false⟩, ⟨4813, 4845, 1024, 44, 14, 1, false⟩,
   ⟨4845, 4877, 1024, 44, 13, 1, false⟩, ⟨4877, 4909, 1024, 44, 12, 1, false⟩,
   ⟨4909, 4941, 1024, 44, 12, 1, false⟩, ⟨4941, 4973, 1024, 44, 12, 1, false⟩,
   ⟨4973, 5005, 1024, 44, 11, 1, false⟩, ⟨5005, 5053, 1024, 44, 12, 1, false⟩]
private theorem m7a_16b_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_16b_pPos m7a_16b_pNeg m7a_16b_pPosCol m7a_16b_pNegCol
      1024 1027 2565 2570 2000 3 48 1 5053 1024 4237 1024 m7a_16b_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od3_g0_33 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_16b_od3_g0 :
    OnRect 1024 1027 2565 2570 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_16b_alpha 48 1 3
        4237 1024 5053 1024) :=
  m7a_16b_gOddSeg 3 4237 1024 (by decide) 5053 1024 (by decide)
    m7a_16b_od3_g0_boxes rfl m7a_16b_od3_g0_ok

private theorem m7a_16b_od4_g0_0 :
    m7a_16b_odBoxOk 4
      ⟨1502, 1509, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od4_g0_1 :
    m7a_16b_odBoxOk 4
      ⟨1509, 1516, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od4_g0_2 :
    m7a_16b_odBoxOk 4
      ⟨1516, 1523, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od4_g0_3 :
    m7a_16b_odBoxOk 4
      ⟨1523, 1530, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od4_g0_4 :
    m7a_16b_odBoxOk 4
      ⟨1530, 1537, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od4_g0_5 :
    m7a_16b_odBoxOk 4
      ⟨1537, 1544, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od4_g0_6 :
    m7a_16b_odBoxOk 4
      ⟨1544, 1551, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_16b_od4_g0_7 :
    m7a_16b_odBoxOk 4
      ⟨1551, 1558, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private def m7a_16b_od4_g0_boxes : List OddFastBox :=
  [⟨1502, 1509, 256, 43, 11, 1, false⟩, ⟨1509, 1516, 256, 43, 11, 1, false⟩,
   ⟨1516, 1523, 256, 43, 11, 1, false⟩, ⟨1523, 1530, 256, 43, 12, 1, false⟩,
   ⟨1530, 1537, 256, 43, 11, 1, false⟩, ⟨1537, 1544, 256, 42, 11, 1, false⟩,
   ⟨1544, 1551, 256, 42, 11, 1, false⟩, ⟨1551, 1558, 256, 42, 11, 1, false⟩]
private theorem m7a_16b_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_16b_pPos m7a_16b_pNeg m7a_16b_pPosCol m7a_16b_pNegCol
      1024 1027 2565 2570 2000 4 48 1 1558 256 1502 256 m7a_16b_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od4_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_16b_od4_g0 :
    OnRect 1024 1027 2565 2570 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_16b_alpha 48 1 4
        1502 256 1558 256) :=
  m7a_16b_gOddSeg 4 1502 256 (by decide) 1558 256 (by decide)
    m7a_16b_od4_g0_boxes rfl m7a_16b_od4_g0_ok

private theorem m7a_16b_od6_g0_0 :
    m7a_16b_odBoxOk 6
      ⟨7595, 7623, 1024, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_16b_od6_g0_1 :
    m7a_16b_odBoxOk 6
      ⟨7623, 7651, 1024, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_16b_od6_g0_2 :
    m7a_16b_odBoxOk 6
      ⟨7651, 7679, 1024, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_16b_od6_g0_3 :
    m7a_16b_odBoxOk 6
      ⟨7679, 7707, 1024, 41, 11, 1, true⟩ = true := by
  decide +kernel
private def m7a_16b_od6_g0_boxes : List OddFastBox :=
  [⟨7595, 7623, 1024, 41, 12, 1, true⟩, ⟨7623, 7651, 1024, 41, 12, 1, true⟩,
   ⟨7651, 7679, 1024, 41, 12, 1, true⟩, ⟨7679, 7707, 1024, 41, 11, 1, true⟩]
private theorem m7a_16b_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_16b_pPos m7a_16b_pNeg m7a_16b_pPosCol m7a_16b_pNegCol
      1024 1027 2565 2570 2000 6 48 1 7707 1024 7595 1024 m7a_16b_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_16b_od6_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_16b_od6_g0 :
    OnRect 1024 1027 2565 2570 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_16b_alpha 48 1 6
        7595 1024 7707 1024) :=
  m7a_16b_gOddSeg 6 7595 1024 (by decide) 7707 1024 (by decide)
    m7a_16b_od6_g0_boxes rfl m7a_16b_od6_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
