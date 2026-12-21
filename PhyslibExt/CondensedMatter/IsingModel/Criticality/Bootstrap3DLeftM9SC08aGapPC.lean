/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC08aCore

/-!
# Tile-level gap boxes for `m9sc_08a` (windows the parent `pcp021` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m9sc_08a_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m9sc_08a_m11 m9sc_08a_m12 m9sc_08a_m22
      m9sc_08a_m11Col m9sc_08a_m12Col m9sc_08a_m22Col
      m9sc_08a_hsI m9sc_08a_hσI m9sc_08a_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1032 1033 2756 2757 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9sc_08a_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9sc_08a_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m9sc_08a_m11 m9sc_08a_m12 m9sc_08a_m22
    m9sc_08a_m11Col m9sc_08a_m12Col m9sc_08a_m22Col
    (by decide) (by decide) (by decide) m9sc_08a_mat_ok
    m9sc_08a_m11Col_ok m9sc_08a_m12Col_ok m9sc_08a_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m9sc_08a_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m9sc_08a_pPos m9sc_08a_pNeg
      m9sc_08a_pPosCol m9sc_08a_pNegCol
      1032 1033 2756 2757 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1032 1033 2756 2757 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9sc_08a_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m9sc_08a_δ0I.Mem s35_scale
      (((2756 + 2757 - (1032 + 1033) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m9sc_08a_hδI.Mem s35_scale
      (((2757 - 2756 + (1033 - 1032) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9sc_08a_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9sc_08a_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m9sc_08a_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m9sc_08a_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9sc_08a_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m9sc_08a_psi_ok
    m9sc_08a_pPosCol_ok m9sc_08a_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m9sc_08a_od0_g0_0 :
    m9sc_08a_odBoxOk 0
      ⟨1808, 1811, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od0_g0_1 :
    m9sc_08a_odBoxOk 0
      ⟨1811, 1814, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od0_g0_2 :
    m9sc_08a_odBoxOk 0
      ⟨1814, 1817, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od0_g0_3 :
    m9sc_08a_odBoxOk 0
      ⟨1817, 1820, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private def m9sc_08a_od0_g0_boxes : List OddFastBox :=
  [⟨1808, 1811, 256, 41, 11, 1, false⟩, ⟨1811, 1814, 256, 41, 11, 1, false⟩,
   ⟨1814, 1817, 256, 41, 11, 1, false⟩, ⟨1817, 1820, 256, 41, 11, 1, false⟩]
private theorem m9sc_08a_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_08a_pPos m9sc_08a_pNeg m9sc_08a_pPosCol m9sc_08a_pNegCol
      1032 1033 2756 2757 2000 0 48 1 1820 256 1808 256 m9sc_08a_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od0_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od0_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od0_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m9sc_08a_od0_g0 :
    OnRect 1032 1033 2756 2757 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9sc_08a_alpha 48 1 0
        1808 256 1820 256) :=
  m9sc_08a_gOddSeg 0 1808 256 (by decide) 1820 256 (by decide)
    m9sc_08a_od0_g0_boxes rfl m9sc_08a_od0_g0_ok

private theorem m9sc_08a_od2_g0_0 :
    m9sc_08a_odBoxOk 2
      ⟨477, 479, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_1 :
    m9sc_08a_odBoxOk 2
      ⟨479, 481, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_2 :
    m9sc_08a_odBoxOk 2
      ⟨481, 483, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_3 :
    m9sc_08a_odBoxOk 2
      ⟨483, 485, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_4 :
    m9sc_08a_odBoxOk 2
      ⟨485, 487, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_5 :
    m9sc_08a_odBoxOk 2
      ⟨487, 489, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_6 :
    m9sc_08a_odBoxOk 2
      ⟨489, 491, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_7 :
    m9sc_08a_odBoxOk 2
      ⟨491, 493, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_8 :
    m9sc_08a_odBoxOk 2
      ⟨493, 494, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_9 :
    m9sc_08a_odBoxOk 2
      ⟨494, 495, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_10 :
    m9sc_08a_odBoxOk 2
      ⟨495, 496, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_11 :
    m9sc_08a_odBoxOk 2
      ⟨496, 497, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_12 :
    m9sc_08a_odBoxOk 2
      ⟨497, 498, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_13 :
    m9sc_08a_odBoxOk 2
      ⟨498, 499, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_14 :
    m9sc_08a_odBoxOk 2
      ⟨499, 500, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_15 :
    m9sc_08a_odBoxOk 2
      ⟨500, 501, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_16 :
    m9sc_08a_odBoxOk 2
      ⟨501, 502, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_17 :
    m9sc_08a_odBoxOk 2
      ⟨502, 503, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_18 :
    m9sc_08a_odBoxOk 2
      ⟨503, 504, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_19 :
    m9sc_08a_odBoxOk 2
      ⟨504, 505, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_20 :
    m9sc_08a_odBoxOk 2
      ⟨505, 506, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_21 :
    m9sc_08a_odBoxOk 2
      ⟨506, 507, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_22 :
    m9sc_08a_odBoxOk 2
      ⟨507, 508, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_23 :
    m9sc_08a_odBoxOk 2
      ⟨508, 509, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_24 :
    m9sc_08a_odBoxOk 2
      ⟨509, 510, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_25 :
    m9sc_08a_odBoxOk 2
      ⟨510, 511, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_26 :
    m9sc_08a_odBoxOk 2
      ⟨511, 512, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_27 :
    m9sc_08a_odBoxOk 2
      ⟨512, 513, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_28 :
    m9sc_08a_odBoxOk 2
      ⟨513, 514, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_29 :
    m9sc_08a_odBoxOk 2
      ⟨514, 515, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_30 :
    m9sc_08a_odBoxOk 2
      ⟨515, 516, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_31 :
    m9sc_08a_odBoxOk 2
      ⟨516, 517, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_32 :
    m9sc_08a_odBoxOk 2
      ⟨517, 518, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_33 :
    m9sc_08a_odBoxOk 2
      ⟨518, 519, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_34 :
    m9sc_08a_odBoxOk 2
      ⟨519, 520, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_35 :
    m9sc_08a_odBoxOk 2
      ⟨520, 521, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_36 :
    m9sc_08a_odBoxOk 2
      ⟨521, 522, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_37 :
    m9sc_08a_odBoxOk 2
      ⟨522, 523, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_38 :
    m9sc_08a_odBoxOk 2
      ⟨523, 524, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_39 :
    m9sc_08a_odBoxOk 2
      ⟨524, 525, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_40 :
    m9sc_08a_odBoxOk 2
      ⟨525, 527, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_41 :
    m9sc_08a_odBoxOk 2
      ⟨527, 529, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_42 :
    m9sc_08a_odBoxOk 2
      ⟨529, 531, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_43 :
    m9sc_08a_odBoxOk 2
      ⟨531, 533, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_44 :
    m9sc_08a_odBoxOk 2
      ⟨533, 535, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_45 :
    m9sc_08a_odBoxOk 2
      ⟨535, 537, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_46 :
    m9sc_08a_odBoxOk 2
      ⟨537, 539, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_47 :
    m9sc_08a_odBoxOk 2
      ⟨539, 541, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_48 :
    m9sc_08a_odBoxOk 2
      ⟨541, 543, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_49 :
    m9sc_08a_odBoxOk 2
      ⟨543, 545, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_50 :
    m9sc_08a_odBoxOk 2
      ⟨545, 547, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_51 :
    m9sc_08a_odBoxOk 2
      ⟨547, 549, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_52 :
    m9sc_08a_odBoxOk 2
      ⟨549, 551, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_53 :
    m9sc_08a_odBoxOk 2
      ⟨551, 553, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_54 :
    m9sc_08a_odBoxOk 2
      ⟨553, 555, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_55 :
    m9sc_08a_odBoxOk 2
      ⟨555, 557, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_56 :
    m9sc_08a_odBoxOk 2
      ⟨557, 559, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_57 :
    m9sc_08a_odBoxOk 2
      ⟨559, 561, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_58 :
    m9sc_08a_odBoxOk 2
      ⟨561, 563, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_59 :
    m9sc_08a_odBoxOk 2
      ⟨563, 565, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_60 :
    m9sc_08a_odBoxOk 2
      ⟨565, 567, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_61 :
    m9sc_08a_odBoxOk 2
      ⟨567, 569, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_62 :
    m9sc_08a_odBoxOk 2
      ⟨569, 571, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_63 :
    m9sc_08a_odBoxOk 2
      ⟨571, 573, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_64 :
    m9sc_08a_odBoxOk 2
      ⟨573, 575, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_65 :
    m9sc_08a_odBoxOk 2
      ⟨575, 577, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_66 :
    m9sc_08a_odBoxOk 2
      ⟨577, 579, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_67 :
    m9sc_08a_odBoxOk 2
      ⟨579, 581, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_68 :
    m9sc_08a_odBoxOk 2
      ⟨581, 583, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_69 :
    m9sc_08a_odBoxOk 2
      ⟨583, 585, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_70 :
    m9sc_08a_odBoxOk 2
      ⟨585, 587, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_71 :
    m9sc_08a_odBoxOk 2
      ⟨587, 589, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_72 :
    m9sc_08a_odBoxOk 2
      ⟨589, 591, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_73 :
    m9sc_08a_odBoxOk 2
      ⟨591, 593, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_74 :
    m9sc_08a_odBoxOk 2
      ⟨593, 595, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_75 :
    m9sc_08a_odBoxOk 2
      ⟨595, 597, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_76 :
    m9sc_08a_odBoxOk 2
      ⟨597, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_77 :
    m9sc_08a_odBoxOk 2
      ⟨599, 601, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_78 :
    m9sc_08a_odBoxOk 2
      ⟨601, 603, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_79 :
    m9sc_08a_odBoxOk 2
      ⟨603, 605, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_80 :
    m9sc_08a_odBoxOk 2
      ⟨605, 607, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_81 :
    m9sc_08a_odBoxOk 2
      ⟨607, 609, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_82 :
    m9sc_08a_odBoxOk 2
      ⟨609, 611, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_83 :
    m9sc_08a_odBoxOk 2
      ⟨611, 613, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_84 :
    m9sc_08a_odBoxOk 2
      ⟨613, 615, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_85 :
    m9sc_08a_odBoxOk 2
      ⟨615, 617, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_86 :
    m9sc_08a_odBoxOk 2
      ⟨617, 619, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_87 :
    m9sc_08a_odBoxOk 2
      ⟨619, 621, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_88 :
    m9sc_08a_odBoxOk 2
      ⟨621, 623, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_89 :
    m9sc_08a_odBoxOk 2
      ⟨623, 625, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_90 :
    m9sc_08a_odBoxOk 2
      ⟨625, 627, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_91 :
    m9sc_08a_odBoxOk 2
      ⟨627, 629, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_92 :
    m9sc_08a_odBoxOk 2
      ⟨629, 631, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_93 :
    m9sc_08a_odBoxOk 2
      ⟨631, 633, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_94 :
    m9sc_08a_odBoxOk 2
      ⟨633, 635, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_95 :
    m9sc_08a_odBoxOk 2
      ⟨635, 637, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_96 :
    m9sc_08a_odBoxOk 2
      ⟨637, 639, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_97 :
    m9sc_08a_odBoxOk 2
      ⟨639, 641, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_98 :
    m9sc_08a_odBoxOk 2
      ⟨641, 643, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_99 :
    m9sc_08a_odBoxOk 2
      ⟨643, 645, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_100 :
    m9sc_08a_odBoxOk 2
      ⟨645, 647, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_101 :
    m9sc_08a_odBoxOk 2
      ⟨647, 649, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od2_g0_102 :
    m9sc_08a_odBoxOk 2
      ⟨649, 651, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private def m9sc_08a_od2_g0_boxes_c0 : List OddFastBox :=
  [⟨477, 479, 128, 45, 13, 1, false⟩, ⟨479, 481, 128, 45, 13, 1, false⟩,
   ⟨481, 483, 128, 45, 13, 1, false⟩, ⟨483, 485, 128, 45, 14, 1, false⟩,
   ⟨485, 487, 128, 45, 14, 1, false⟩, ⟨487, 489, 128, 45, 14, 1, false⟩,
   ⟨489, 491, 128, 45, 15, 1, false⟩, ⟨491, 493, 128, 45, 15, 1, false⟩,
   ⟨493, 494, 128, 45, 13, 1, false⟩, ⟨494, 495, 128, 45, 13, 1, false⟩,
   ⟨495, 496, 128, 45, 13, 1, false⟩, ⟨496, 497, 128, 45, 13, 1, false⟩,
   ⟨497, 498, 128, 45, 14, 1, false⟩, ⟨498, 499, 128, 45, 14, 1, false⟩,
   ⟨499, 500, 128, 45, 14, 1, false⟩, ⟨500, 501, 128, 45, 14, 1, false⟩,
   ⟨501, 502, 128, 45, 14, 1, false⟩, ⟨502, 503, 128, 45, 14, 1, false⟩,
   ⟨503, 504, 128, 45, 14, 1, false⟩, ⟨504, 505, 128, 45, 14, 1, false⟩,
   ⟨505, 506, 128, 45, 14, 1, false⟩, ⟨506, 507, 128, 45, 14, 1, false⟩,
   ⟨507, 508, 128, 45, 14, 1, false⟩, ⟨508, 509, 128, 45, 14, 1, false⟩,
   ⟨509, 510, 128, 45, 14, 1, false⟩, ⟨510, 511, 128, 45, 14, 1, false⟩,
   ⟨511, 512, 128, 45, 14, 1, false⟩, ⟨512, 513, 128, 44, 14, 1, false⟩,
   ⟨513, 514, 128, 44, 14, 1, false⟩, ⟨514, 515, 128, 44, 14, 1, false⟩,
   ⟨515, 516, 128, 44, 14, 1, false⟩, ⟨516, 517, 128, 44, 14, 1, false⟩,
   ⟨517, 518, 128, 44, 14, 1, false⟩, ⟨518, 519, 128, 44, 13, 1, false⟩,
   ⟨519, 520, 128, 44, 13, 1, false⟩, ⟨520, 521, 128, 44, 13, 1, false⟩,
   ⟨521, 522, 128, 44, 13, 1, false⟩, ⟨522, 523, 128, 44, 13, 1, false⟩,
   ⟨523, 524, 128, 44, 13, 1, false⟩, ⟨524, 525, 128, 44, 13, 1, false⟩,
   ⟨525, 527, 128, 44, 16, 1, false⟩, ⟨527, 529, 128, 44, 15, 1, false⟩,
   ⟨529, 531, 128, 44, 15, 1, false⟩, ⟨531, 533, 128, 44, 15, 1, false⟩,
   ⟨533, 535, 128, 44, 15, 1, false⟩, ⟨535, 537, 128, 44, 15, 1, false⟩,
   ⟨537, 539, 128, 44, 15, 1, false⟩, ⟨539, 541, 128, 44, 15, 1, false⟩,
   ⟨541, 543, 128, 44, 14, 1, false⟩, ⟨543, 545, 128, 44, 14, 1, false⟩,
   ⟨545, 547, 128, 44, 14, 1, false⟩, ⟨547, 549, 128, 44, 14, 1, false⟩,
   ⟨549, 551, 128, 44, 14, 1, false⟩, ⟨551, 553, 128, 44, 14, 1, false⟩,
   ⟨553, 555, 128, 44, 14, 1, false⟩, ⟨555, 557, 128, 44, 14, 1, false⟩,
   ⟨557, 559, 128, 44, 14, 1, false⟩, ⟨559, 561, 128, 44, 14, 1, false⟩,
   ⟨561, 563, 128, 44, 14, 1, false⟩, ⟨563, 565, 128, 44, 14, 1, false⟩]
private def m9sc_08a_od2_g0_boxes_c1 : List OddFastBox :=
  [⟨565, 567, 128, 44, 15, 1, false⟩, ⟨567, 569, 128, 44, 15, 1, false⟩,
   ⟨569, 571, 128, 44, 15, 1, false⟩, ⟨571, 573, 128, 44, 15, 1, false⟩,
   ⟨573, 575, 128, 44, 15, 1, false⟩, ⟨575, 577, 128, 44, 15, 1, false⟩,
   ⟨577, 579, 128, 44, 15, 1, false⟩, ⟨579, 581, 128, 44, 15, 1, false⟩,
   ⟨581, 583, 128, 44, 15, 1, false⟩, ⟨583, 585, 128, 44, 15, 1, false⟩,
   ⟨585, 587, 128, 44, 15, 1, false⟩, ⟨587, 589, 128, 44, 15, 1, false⟩,
   ⟨589, 591, 128, 44, 15, 1, false⟩, ⟨591, 593, 128, 44, 15, 1, false⟩,
   ⟨593, 595, 128, 44, 15, 1, false⟩, ⟨595, 597, 128, 44, 14, 1, false⟩,
   ⟨597, 599, 128, 44, 14, 1, false⟩, ⟨599, 601, 128, 44, 14, 1, false⟩,
   ⟨601, 603, 128, 44, 14, 1, false⟩, ⟨603, 605, 128, 44, 14, 1, false⟩,
   ⟨605, 607, 128, 44, 14, 1, false⟩, ⟨607, 609, 128, 44, 14, 1, false⟩,
   ⟨609, 611, 128, 44, 14, 1, false⟩, ⟨611, 613, 128, 44, 13, 1, false⟩,
   ⟨613, 615, 128, 44, 13, 1, false⟩, ⟨615, 617, 128, 44, 13, 1, false⟩,
   ⟨617, 619, 128, 44, 13, 1, false⟩, ⟨619, 621, 128, 44, 13, 1, false⟩,
   ⟨621, 623, 128, 44, 13, 1, false⟩, ⟨623, 625, 128, 44, 13, 1, false⟩,
   ⟨625, 627, 128, 44, 13, 1, false⟩, ⟨627, 629, 128, 44, 13, 1, false⟩,
   ⟨629, 631, 128, 44, 13, 1, false⟩, ⟨631, 633, 128, 44, 13, 1, false⟩,
   ⟨633, 635, 128, 44, 13, 1, false⟩, ⟨635, 637, 128, 44, 12, 1, false⟩,
   ⟨637, 639, 128, 44, 12, 1, false⟩, ⟨639, 641, 128, 44, 12, 1, false⟩,
   ⟨641, 643, 128, 43, 12, 1, false⟩, ⟨643, 645, 128, 43, 12, 1, false⟩,
   ⟨645, 647, 128, 43, 12, 1, false⟩, ⟨647, 649, 128, 43, 12, 1, false⟩,
   ⟨649, 651, 128, 43, 12, 1, false⟩]
private def m9sc_08a_od2_g0_boxes : List OddFastBox :=
  m9sc_08a_od2_g0_boxes_c0 ++ m9sc_08a_od2_g0_boxes_c1
private theorem m9sc_08a_od2_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_08a_pPos m9sc_08a_pNeg m9sc_08a_pPosCol m9sc_08a_pNegCol
      1032 1033 2756 2757 2000 2 48 1 651 128
      565 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_08a_pPos m9sc_08a_pNeg m9sc_08a_pPosCol m9sc_08a_pNegCol
      1032 1033 2756 2757 2000 2 48 1 651 128
      477 128 (m9sc_08a_od2_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_59 <|
  hr
private theorem m9sc_08a_od2_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_08a_pPos m9sc_08a_pNeg m9sc_08a_pPosCol m9sc_08a_pNegCol
      1032 1033 2756 2757 2000 2 48 1 651 128
      565 128 m9sc_08a_od2_g0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_83 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_84 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_85 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_86 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_87 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_88 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_89 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_90 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_91 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_92 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_93 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_94 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_95 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_96 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_97 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_98 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_99 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_100 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_101 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od2_g0_102 <|
  checkOddSegFast_nil (by decide)
private theorem m9sc_08a_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_08a_pPos m9sc_08a_pNeg m9sc_08a_pPosCol m9sc_08a_pNegCol
      1032 1033 2756 2757 2000 2 48 1 651 128
      477 128 m9sc_08a_od2_g0_boxes = true :=
  m9sc_08a_od2_g0_ok_s0 <|
  m9sc_08a_od2_g0_ok_last

private theorem m9sc_08a_od2_g0 :
    OnRect 1032 1033 2756 2757 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9sc_08a_alpha 48 1 2
        477 128 651 128) :=
  m9sc_08a_gOddSeg 2 477 128 (by decide) 651 128 (by decide)
    m9sc_08a_od2_g0_boxes rfl m9sc_08a_od2_g0_ok

private theorem m9sc_08a_od3_g0_0 :
    m9sc_08a_odBoxOk 3
      ⟨256, 257, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private def m9sc_08a_od3_g0_boxes : List OddFastBox :=
  [⟨256, 257, 64, 44, 14, 1, true⟩]
private theorem m9sc_08a_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_08a_pPos m9sc_08a_pNeg m9sc_08a_pPosCol m9sc_08a_pNegCol
      1032 1033 2756 2757 2000 3 48 1 257 64 256 64 m9sc_08a_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m9sc_08a_od3_g0 :
    OnRect 1032 1033 2756 2757 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9sc_08a_alpha 48 1 3
        256 64 257 64) :=
  m9sc_08a_gOddSeg 3 256 64 (by decide) 257 64 (by decide)
    m9sc_08a_od3_g0_boxes rfl m9sc_08a_od3_g0_ok

private theorem m9sc_08a_od3_g1_0 :
    m9sc_08a_odBoxOk 3
      ⟨4505, 4521, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_1 :
    m9sc_08a_odBoxOk 3
      ⟨4521, 4537, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_2 :
    m9sc_08a_odBoxOk 3
      ⟨4537, 4553, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_3 :
    m9sc_08a_odBoxOk 3
      ⟨4553, 4569, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_4 :
    m9sc_08a_odBoxOk 3
      ⟨4569, 4585, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_5 :
    m9sc_08a_odBoxOk 3
      ⟨4585, 4601, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_6 :
    m9sc_08a_odBoxOk 3
      ⟨4601, 4617, 1024, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_7 :
    m9sc_08a_odBoxOk 3
      ⟨4617, 4625, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_8 :
    m9sc_08a_odBoxOk 3
      ⟨4625, 4633, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_9 :
    m9sc_08a_odBoxOk 3
      ⟨4633, 4641, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_10 :
    m9sc_08a_odBoxOk 3
      ⟨4641, 4649, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_11 :
    m9sc_08a_odBoxOk 3
      ⟨4649, 4657, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_12 :
    m9sc_08a_odBoxOk 3
      ⟨4657, 4665, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_13 :
    m9sc_08a_odBoxOk 3
      ⟨4665, 4673, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_14 :
    m9sc_08a_odBoxOk 3
      ⟨4673, 4681, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_15 :
    m9sc_08a_odBoxOk 3
      ⟨4681, 4689, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_16 :
    m9sc_08a_odBoxOk 3
      ⟨4689, 4697, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_17 :
    m9sc_08a_odBoxOk 3
      ⟨4697, 4705, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_18 :
    m9sc_08a_odBoxOk 3
      ⟨4705, 4713, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_19 :
    m9sc_08a_odBoxOk 3
      ⟨4713, 4721, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_20 :
    m9sc_08a_odBoxOk 3
      ⟨4721, 4729, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_21 :
    m9sc_08a_odBoxOk 3
      ⟨4729, 4737, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_22 :
    m9sc_08a_odBoxOk 3
      ⟨4737, 4745, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_23 :
    m9sc_08a_odBoxOk 3
      ⟨4745, 4753, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_24 :
    m9sc_08a_odBoxOk 3
      ⟨4753, 4761, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_25 :
    m9sc_08a_odBoxOk 3
      ⟨4761, 4769, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_26 :
    m9sc_08a_odBoxOk 3
      ⟨4769, 4777, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_27 :
    m9sc_08a_odBoxOk 3
      ⟨4777, 4785, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_28 :
    m9sc_08a_odBoxOk 3
      ⟨4785, 4793, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_29 :
    m9sc_08a_odBoxOk 3
      ⟨4793, 4801, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_30 :
    m9sc_08a_odBoxOk 3
      ⟨4801, 4809, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_31 :
    m9sc_08a_odBoxOk 3
      ⟨4809, 4817, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_32 :
    m9sc_08a_odBoxOk 3
      ⟨4817, 4825, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_33 :
    m9sc_08a_odBoxOk 3
      ⟨4825, 4833, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_34 :
    m9sc_08a_odBoxOk 3
      ⟨4833, 4841, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_35 :
    m9sc_08a_odBoxOk 3
      ⟨4841, 4849, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_36 :
    m9sc_08a_odBoxOk 3
      ⟨4849, 4857, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_37 :
    m9sc_08a_odBoxOk 3
      ⟨4857, 4865, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_38 :
    m9sc_08a_odBoxOk 3
      ⟨4865, 4873, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_39 :
    m9sc_08a_odBoxOk 3
      ⟨4873, 4881, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_40 :
    m9sc_08a_odBoxOk 3
      ⟨4881, 4897, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_41 :
    m9sc_08a_odBoxOk 3
      ⟨4897, 4913, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_42 :
    m9sc_08a_odBoxOk 3
      ⟨4913, 4929, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_43 :
    m9sc_08a_odBoxOk 3
      ⟨4929, 4945, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_44 :
    m9sc_08a_odBoxOk 3
      ⟨4945, 4961, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_45 :
    m9sc_08a_odBoxOk 3
      ⟨4961, 4977, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_46 :
    m9sc_08a_odBoxOk 3
      ⟨4977, 4993, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_47 :
    m9sc_08a_odBoxOk 3
      ⟨4993, 5009, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_48 :
    m9sc_08a_odBoxOk 3
      ⟨5009, 5025, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_49 :
    m9sc_08a_odBoxOk 3
      ⟨5025, 5041, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_50 :
    m9sc_08a_odBoxOk 3
      ⟨5041, 5057, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_51 :
    m9sc_08a_odBoxOk 3
      ⟨5057, 5073, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_52 :
    m9sc_08a_odBoxOk 3
      ⟨5073, 5089, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_53 :
    m9sc_08a_odBoxOk 3
      ⟨5089, 5105, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_54 :
    m9sc_08a_odBoxOk 3
      ⟨5105, 5121, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_55 :
    m9sc_08a_odBoxOk 3
      ⟨5121, 5137, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_56 :
    m9sc_08a_odBoxOk 3
      ⟨5137, 5153, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_57 :
    m9sc_08a_odBoxOk 3
      ⟨5153, 5169, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_58 :
    m9sc_08a_odBoxOk 3
      ⟨5169, 5185, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_59 :
    m9sc_08a_odBoxOk 3
      ⟨5185, 5201, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_60 :
    m9sc_08a_odBoxOk 3
      ⟨5201, 5217, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_61 :
    m9sc_08a_odBoxOk 3
      ⟨5217, 5233, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_62 :
    m9sc_08a_odBoxOk 3
      ⟨5233, 5249, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od3_g1_63 :
    m9sc_08a_odBoxOk 3
      ⟨5249, 5273, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private def m9sc_08a_od3_g1_boxes : List OddFastBox :=
  [⟨4505, 4521, 1024, 44, 13, 1, true⟩, ⟨4521, 4537, 1024, 44, 13, 1, true⟩,
   ⟨4537, 4553, 1024, 44, 14, 1, true⟩, ⟨4553, 4569, 1024, 44, 14, 1, true⟩,
   ⟨4569, 4585, 1024, 44, 14, 1, true⟩, ⟨4585, 4601, 1024, 44, 14, 1, true⟩,
   ⟨4601, 4617, 1024, 44, 15, 1, true⟩, ⟨4617, 4625, 1024, 44, 14, 1, false⟩,
   ⟨4625, 4633, 1024, 44, 14, 1, false⟩, ⟨4633, 4641, 1024, 44, 14, 1, false⟩,
   ⟨4641, 4649, 1024, 44, 14, 1, false⟩, ⟨4649, 4657, 1024, 44, 14, 1, false⟩,
   ⟨4657, 4665, 1024, 44, 15, 1, false⟩, ⟨4665, 4673, 1024, 44, 15, 1, false⟩,
   ⟨4673, 4681, 1024, 44, 15, 1, false⟩, ⟨4681, 4689, 1024, 44, 15, 1, false⟩,
   ⟨4689, 4697, 1024, 44, 15, 1, false⟩, ⟨4697, 4705, 1024, 44, 15, 1, false⟩,
   ⟨4705, 4713, 1024, 44, 15, 1, false⟩, ⟨4713, 4721, 1024, 44, 15, 1, false⟩,
   ⟨4721, 4729, 1024, 44, 15, 1, false⟩, ⟨4729, 4737, 1024, 44, 14, 1, false⟩,
   ⟨4737, 4745, 1024, 44, 14, 1, false⟩, ⟨4745, 4753, 1024, 44, 14, 1, false⟩,
   ⟨4753, 4761, 1024, 44, 14, 1, false⟩, ⟨4761, 4769, 1024, 44, 14, 1, false⟩,
   ⟨4769, 4777, 1024, 44, 14, 1, false⟩, ⟨4777, 4785, 1024, 44, 14, 1, false⟩,
   ⟨4785, 4793, 1024, 44, 14, 1, false⟩, ⟨4793, 4801, 1024, 44, 14, 1, false⟩,
   ⟨4801, 4809, 1024, 44, 14, 1, false⟩, ⟨4809, 4817, 1024, 44, 14, 1, false⟩,
   ⟨4817, 4825, 1024, 44, 14, 1, false⟩, ⟨4825, 4833, 1024, 44, 13, 1, false⟩,
   ⟨4833, 4841, 1024, 44, 13, 1, false⟩, ⟨4841, 4849, 1024, 44, 13, 1, false⟩,
   ⟨4849, 4857, 1024, 44, 13, 1, false⟩, ⟨4857, 4865, 1024, 44, 13, 1, false⟩,
   ⟨4865, 4873, 1024, 44, 13, 1, false⟩, ⟨4873, 4881, 1024, 44, 13, 1, false⟩,
   ⟨4881, 4897, 1024, 44, 16, 1, false⟩, ⟨4897, 4913, 1024, 44, 15, 1, false⟩,
   ⟨4913, 4929, 1024, 44, 14, 1, false⟩, ⟨4929, 4945, 1024, 44, 14, 1, false⟩,
   ⟨4945, 4961, 1024, 44, 14, 1, false⟩, ⟨4961, 4977, 1024, 44, 14, 1, false⟩,
   ⟨4977, 4993, 1024, 44, 14, 1, false⟩, ⟨4993, 5009, 1024, 44, 14, 1, false⟩,
   ⟨5009, 5025, 1024, 44, 13, 1, false⟩, ⟨5025, 5041, 1024, 44, 13, 1, false⟩,
   ⟨5041, 5057, 1024, 44, 13, 1, false⟩, ⟨5057, 5073, 1024, 44, 13, 1, false⟩,
   ⟨5073, 5089, 1024, 44, 13, 1, false⟩, ⟨5089, 5105, 1024, 44, 13, 1, false⟩,
   ⟨5105, 5121, 1024, 44, 13, 1, false⟩, ⟨5121, 5137, 1024, 43, 13, 1, false⟩,
   ⟨5137, 5153, 1024, 43, 13, 1, false⟩, ⟨5153, 5169, 1024, 43, 13, 1, false⟩,
   ⟨5169, 5185, 1024, 43, 13, 1, false⟩, ⟨5185, 5201, 1024, 43, 13, 1, false⟩,
   ⟨5201, 5217, 1024, 43, 13, 1, false⟩, ⟨5217, 5233, 1024, 43, 12, 1, false⟩,
   ⟨5233, 5249, 1024, 43, 12, 1, false⟩, ⟨5249, 5273, 1024, 43, 14, 1, false⟩]
private theorem m9sc_08a_od3_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_08a_pPos m9sc_08a_pNeg m9sc_08a_pPosCol m9sc_08a_pNegCol
      1032 1033 2756 2757 2000 3 48 1 5273 1024 4505 1024 m9sc_08a_od3_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_55 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_56 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_57 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_58 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_59 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_60 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_61 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_62 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od3_g1_63 <|
  checkOddSegFast_nil (by decide)

private theorem m9sc_08a_od3_g1 :
    OnRect 1032 1033 2756 2757 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9sc_08a_alpha 48 1 3
        4505 1024 5273 1024) :=
  m9sc_08a_gOddSeg 3 4505 1024 (by decide) 5273 1024 (by decide)
    m9sc_08a_od3_g1_boxes rfl m9sc_08a_od3_g1_ok

private theorem m9sc_08a_od4_g0_0 :
    m9sc_08a_odBoxOk 4
      ⟨6211, 6223, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od4_g0_1 :
    m9sc_08a_odBoxOk 4
      ⟨6223, 6235, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od4_g0_2 :
    m9sc_08a_odBoxOk 4
      ⟨6235, 6247, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od4_g0_3 :
    m9sc_08a_odBoxOk 4
      ⟨6247, 6259, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od4_g0_4 :
    m9sc_08a_odBoxOk 4
      ⟨6259, 6271, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od4_g0_5 :
    m9sc_08a_odBoxOk 4
      ⟨6271, 6283, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od4_g0_6 :
    m9sc_08a_odBoxOk 4
      ⟨6283, 6295, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od4_g0_7 :
    m9sc_08a_odBoxOk 4
      ⟨6295, 6307, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m9sc_08a_od4_g0_boxes : List OddFastBox :=
  [⟨6211, 6223, 1024, 42, 12, 1, false⟩, ⟨6223, 6235, 1024, 42, 13, 1, false⟩,
   ⟨6235, 6247, 1024, 42, 13, 1, false⟩, ⟨6247, 6259, 1024, 42, 14, 1, false⟩,
   ⟨6259, 6271, 1024, 42, 14, 1, false⟩, ⟨6271, 6283, 1024, 42, 13, 1, false⟩,
   ⟨6283, 6295, 1024, 42, 13, 1, false⟩, ⟨6295, 6307, 1024, 42, 12, 1, false⟩]
private theorem m9sc_08a_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_08a_pPos m9sc_08a_pNeg m9sc_08a_pPosCol m9sc_08a_pNegCol
      1032 1033 2756 2757 2000 4 48 1 6307 1024 6211 1024 m9sc_08a_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od4_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9sc_08a_od4_g0 :
    OnRect 1032 1033 2756 2757 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9sc_08a_alpha 48 1 4
        6211 1024 6307 1024) :=
  m9sc_08a_gOddSeg 4 6211 1024 (by decide) 6307 1024 (by decide)
    m9sc_08a_od4_g0_boxes rfl m9sc_08a_od4_g0_ok

private theorem m9sc_08a_od5_g0_0 :
    m9sc_08a_odBoxOk 5
      ⟨6481, 6497, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od5_g0_1 :
    m9sc_08a_odBoxOk 5
      ⟨6497, 6513, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od5_g0_2 :
    m9sc_08a_odBoxOk 5
      ⟨6513, 6529, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od5_g0_3 :
    m9sc_08a_odBoxOk 5
      ⟨6529, 6545, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od5_g0_4 :
    m9sc_08a_odBoxOk 5
      ⟨6545, 6561, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od5_g0_5 :
    m9sc_08a_odBoxOk 5
      ⟨6561, 6577, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od5_g0_6 :
    m9sc_08a_odBoxOk 5
      ⟨6577, 6593, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od5_g0_7 :
    m9sc_08a_odBoxOk 5
      ⟨6593, 6609, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private def m9sc_08a_od5_g0_boxes : List OddFastBox :=
  [⟨6481, 6497, 1024, 42, 13, 1, true⟩, ⟨6497, 6513, 1024, 42, 13, 1, true⟩,
   ⟨6513, 6529, 1024, 42, 14, 1, true⟩, ⟨6529, 6545, 1024, 42, 14, 1, true⟩,
   ⟨6545, 6561, 1024, 42, 13, 1, true⟩, ⟨6561, 6577, 1024, 42, 13, 1, true⟩,
   ⟨6577, 6593, 1024, 42, 13, 1, true⟩, ⟨6593, 6609, 1024, 42, 12, 1, true⟩]
private theorem m9sc_08a_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_08a_pPos m9sc_08a_pNeg m9sc_08a_pPosCol m9sc_08a_pNegCol
      1032 1033 2756 2757 2000 5 48 1 6609 1024 6481 1024 m9sc_08a_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od5_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9sc_08a_od5_g0 :
    OnRect 1032 1033 2756 2757 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9sc_08a_alpha 48 1 5
        6481 1024 6609 1024) :=
  m9sc_08a_gOddSeg 5 6481 1024 (by decide) 6609 1024 (by decide)
    m9sc_08a_od5_g0_boxes rfl m9sc_08a_od5_g0_ok

private theorem m9sc_08a_od5_g1_0 :
    m9sc_08a_odBoxOk 5
      ⟨7073, 7083, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od5_g1_1 :
    m9sc_08a_odBoxOk 5
      ⟨7083, 7093, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od5_g1_2 :
    m9sc_08a_odBoxOk 5
      ⟨7093, 7103, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od5_g1_3 :
    m9sc_08a_odBoxOk 5
      ⟨7103, 7113, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od5_g1_4 :
    m9sc_08a_odBoxOk 5
      ⟨7113, 7123, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od5_g1_5 :
    m9sc_08a_odBoxOk 5
      ⟨7123, 7133, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od5_g1_6 :
    m9sc_08a_odBoxOk 5
      ⟨7133, 7143, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od5_g1_7 :
    m9sc_08a_odBoxOk 5
      ⟨7143, 7153, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od5_g1_8 :
    m9sc_08a_odBoxOk 5
      ⟨7153, 7163, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od5_g1_9 :
    m9sc_08a_odBoxOk 5
      ⟨7163, 7173, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od5_g1_10 :
    m9sc_08a_odBoxOk 5
      ⟨7173, 7183, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od5_g1_11 :
    m9sc_08a_odBoxOk 5
      ⟨7183, 7193, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od5_g1_12 :
    m9sc_08a_odBoxOk 5
      ⟨7193, 7203, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od5_g1_13 :
    m9sc_08a_odBoxOk 5
      ⟨7203, 7213, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od5_g1_14 :
    m9sc_08a_odBoxOk 5
      ⟨7213, 7233, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private def m9sc_08a_od5_g1_boxes : List OddFastBox :=
  [⟨7073, 7083, 1024, 42, 12, 1, false⟩, ⟨7083, 7093, 1024, 42, 12, 1, false⟩,
   ⟨7093, 7103, 1024, 42, 12, 1, false⟩, ⟨7103, 7113, 1024, 42, 12, 1, false⟩,
   ⟨7113, 7123, 1024, 42, 12, 1, false⟩, ⟨7123, 7133, 1024, 42, 12, 1, false⟩,
   ⟨7133, 7143, 1024, 42, 12, 1, false⟩, ⟨7143, 7153, 1024, 42, 12, 1, false⟩,
   ⟨7153, 7163, 1024, 42, 12, 1, false⟩, ⟨7163, 7173, 1024, 42, 12, 1, false⟩,
   ⟨7173, 7183, 1024, 41, 12, 1, false⟩, ⟨7183, 7193, 1024, 41, 12, 1, false⟩,
   ⟨7193, 7203, 1024, 41, 12, 1, false⟩, ⟨7203, 7213, 1024, 41, 12, 1, false⟩,
   ⟨7213, 7233, 1024, 41, 14, 1, false⟩]
private theorem m9sc_08a_od5_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_08a_pPos m9sc_08a_pNeg m9sc_08a_pPosCol m9sc_08a_pNegCol
      1032 1033 2756 2757 2000 5 48 1 7233 1024 7073 1024 m9sc_08a_od5_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od5_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od5_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od5_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od5_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od5_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od5_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od5_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od5_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od5_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od5_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od5_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od5_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od5_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od5_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od5_g1_14 <|
  checkOddSegFast_nil (by decide)

private theorem m9sc_08a_od5_g1 :
    OnRect 1032 1033 2756 2757 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9sc_08a_alpha 48 1 5
        7073 1024 7233 1024) :=
  m9sc_08a_gOddSeg 5 7073 1024 (by decide) 7233 1024 (by decide)
    m9sc_08a_od5_g1_boxes rfl m9sc_08a_od5_g1_ok

private theorem m9sc_08a_od6_g0_0 :
    m9sc_08a_odBoxOk 6
      ⟨7923, 7939, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od6_g0_1 :
    m9sc_08a_odBoxOk 6
      ⟨7939, 7955, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od6_g0_2 :
    m9sc_08a_odBoxOk 6
      ⟨7955, 7971, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od6_g0_3 :
    m9sc_08a_odBoxOk 6
      ⟨7971, 7987, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private def m9sc_08a_od6_g0_boxes : List OddFastBox :=
  [⟨7923, 7939, 1024, 41, 12, 1, false⟩, ⟨7939, 7955, 1024, 41, 13, 1, false⟩,
   ⟨7955, 7971, 1024, 41, 13, 1, false⟩, ⟨7971, 7987, 1024, 41, 12, 1, false⟩]
private theorem m9sc_08a_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_08a_pPos m9sc_08a_pNeg m9sc_08a_pPosCol m9sc_08a_pNegCol
      1032 1033 2756 2757 2000 6 48 1 7987 1024 7923 1024 m9sc_08a_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od6_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m9sc_08a_od6_g0 :
    OnRect 1032 1033 2756 2757 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9sc_08a_alpha 48 1 6
        7923 1024 7987 1024) :=
  m9sc_08a_gOddSeg 6 7923 1024 (by decide) 7987 1024 (by decide)
    m9sc_08a_od6_g0_boxes rfl m9sc_08a_od6_g0_ok

private theorem m9sc_08a_od7_g0_0 :
    m9sc_08a_odBoxOk 7
      ⟨9045, 9061, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private def m9sc_08a_od7_g0_boxes : List OddFastBox :=
  [⟨9045, 9061, 1024, 40, 11, 1, false⟩]
private theorem m9sc_08a_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_08a_pPos m9sc_08a_pNeg m9sc_08a_pPosCol m9sc_08a_pNegCol
      1032 1033 2756 2757 2000 7 48 1 9061 1024 9045 1024 m9sc_08a_od7_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od7_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m9sc_08a_od7_g0 :
    OnRect 1032 1033 2756 2757 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9sc_08a_alpha 48 1 7
        9045 1024 9061 1024) :=
  m9sc_08a_gOddSeg 7 9045 1024 (by decide) 9061 1024 (by decide)
    m9sc_08a_od7_g0_boxes rfl m9sc_08a_od7_g0_ok

private theorem m9sc_08a_od8_g0_0 :
    m9sc_08a_odBoxOk 8
      ⟨10409, 10425, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08a_od8_g0_1 :
    m9sc_08a_odBoxOk 8
      ⟨10425, 10441, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
private def m9sc_08a_od8_g0_boxes : List OddFastBox :=
  [⟨10409, 10425, 1024, 38, 10, 1, false⟩, ⟨10425, 10441, 1024, 38, 10, 1, false⟩]
private theorem m9sc_08a_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_08a_pPos m9sc_08a_pNeg m9sc_08a_pPosCol m9sc_08a_pNegCol
      1032 1033 2756 2757 2000 8 48 1 10441 1024 10409 1024 m9sc_08a_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_08a_od8_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m9sc_08a_od8_g0 :
    OnRect 1032 1033 2756 2757 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9sc_08a_alpha 48 1 8
        10409 1024 10441 1024) :=
  m9sc_08a_gOddSeg 8 10409 1024 (by decide) 10441 1024 (by decide)
    m9sc_08a_od8_g0_boxes rfl m9sc_08a_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
