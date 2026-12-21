/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC06bbabCore

/-!
# Tile-level gap boxes for `m9sc_06bbab` (windows the parent `pcp021` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m9sc_06bbab_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m9sc_06bbab_m11 m9sc_06bbab_m12 m9sc_06bbab_m22
      m9sc_06bbab_m11Col m9sc_06bbab_m12Col m9sc_06bbab_m22Col
      m9sc_06bbab_hsI m9sc_06bbab_hσI m9sc_06bbab_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4135 4136 11016 11018 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9sc_06bbab_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9sc_06bbab_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m9sc_06bbab_m11 m9sc_06bbab_m12 m9sc_06bbab_m22
    m9sc_06bbab_m11Col m9sc_06bbab_m12Col m9sc_06bbab_m22Col
    (by decide) (by decide) (by decide) m9sc_06bbab_mat_ok
    m9sc_06bbab_m11Col_ok m9sc_06bbab_m12Col_ok m9sc_06bbab_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m9sc_06bbab_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m9sc_06bbab_pPos m9sc_06bbab_pNeg
      m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4135 4136 11016 11018 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9sc_06bbab_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m9sc_06bbab_δ0I.Mem s35_scale
      (((11016 + 11018 - (4135 + 4136) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m9sc_06bbab_hδI.Mem s35_scale
      (((11018 - 11016 + (4136 - 4135) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9sc_06bbab_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9sc_06bbab_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m9sc_06bbab_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m9sc_06bbab_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9sc_06bbab_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m9sc_06bbab_psi_ok
    m9sc_06bbab_pPosCol_ok m9sc_06bbab_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m9sc_06bbab_od0_g0_0 :
    m9sc_06bbab_odBoxOk 0
      ⟨1808, 1811, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od0_g0_1 :
    m9sc_06bbab_odBoxOk 0
      ⟨1811, 1814, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od0_g0_2 :
    m9sc_06bbab_odBoxOk 0
      ⟨1814, 1817, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od0_g0_3 :
    m9sc_06bbab_odBoxOk 0
      ⟨1817, 1820, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private def m9sc_06bbab_od0_g0_boxes : List OddFastBox :=
  [⟨1808, 1811, 256, 41, 12, 1, false⟩, ⟨1811, 1814, 256, 41, 12, 1, false⟩,
   ⟨1814, 1817, 256, 41, 12, 1, false⟩, ⟨1817, 1820, 256, 41, 12, 1, false⟩]
private theorem m9sc_06bbab_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 0 48 1 1820 256 1808 256 m9sc_06bbab_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od0_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od0_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od0_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m9sc_06bbab_od0_g0 :
    OnRect 4135 4136 11016 11018 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9sc_06bbab_alpha 48 1 0
        1808 256 1820 256) :=
  m9sc_06bbab_gOddSeg 0 1808 256 (by decide) 1820 256 (by decide)
    m9sc_06bbab_od0_g0_boxes rfl m9sc_06bbab_od0_g0_ok

private theorem m9sc_06bbab_od2_g0_0 :
    m9sc_06bbab_odBoxOk 2
      ⟨477, 479, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_1 :
    m9sc_06bbab_odBoxOk 2
      ⟨479, 481, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_2 :
    m9sc_06bbab_odBoxOk 2
      ⟨481, 483, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_3 :
    m9sc_06bbab_odBoxOk 2
      ⟨483, 485, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_4 :
    m9sc_06bbab_odBoxOk 2
      ⟨485, 487, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_5 :
    m9sc_06bbab_odBoxOk 2
      ⟨487, 488, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_6 :
    m9sc_06bbab_odBoxOk 2
      ⟨488, 489, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_7 :
    m9sc_06bbab_odBoxOk 2
      ⟨489, 490, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_8 :
    m9sc_06bbab_odBoxOk 2
      ⟨490, 491, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_9 :
    m9sc_06bbab_odBoxOk 2
      ⟨491, 492, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_10 :
    m9sc_06bbab_odBoxOk 2
      ⟨492, 493, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_11 :
    m9sc_06bbab_odBoxOk 2
      ⟨493, 494, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_12 :
    m9sc_06bbab_odBoxOk 2
      ⟨494, 495, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_13 :
    m9sc_06bbab_odBoxOk 2
      ⟨495, 496, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_14 :
    m9sc_06bbab_odBoxOk 2
      ⟨496, 497, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_15 :
    m9sc_06bbab_odBoxOk 2
      ⟨497, 498, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_16 :
    m9sc_06bbab_odBoxOk 2
      ⟨498, 499, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_17 :
    m9sc_06bbab_odBoxOk 2
      ⟨499, 500, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_18 :
    m9sc_06bbab_odBoxOk 2
      ⟨500, 501, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_19 :
    m9sc_06bbab_odBoxOk 2
      ⟨501, 502, 128, 45, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_20 :
    m9sc_06bbab_odBoxOk 2
      ⟨1004, 1005, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_21 :
    m9sc_06bbab_odBoxOk 2
      ⟨1005, 1006, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_22 :
    m9sc_06bbab_odBoxOk 2
      ⟨1006, 1007, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_23 :
    m9sc_06bbab_odBoxOk 2
      ⟨1007, 1008, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_24 :
    m9sc_06bbab_odBoxOk 2
      ⟨1008, 1009, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_25 :
    m9sc_06bbab_odBoxOk 2
      ⟨1009, 1010, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_26 :
    m9sc_06bbab_odBoxOk 2
      ⟨1010, 1011, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_27 :
    m9sc_06bbab_odBoxOk 2
      ⟨1011, 1012, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_28 :
    m9sc_06bbab_odBoxOk 2
      ⟨1012, 1013, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_29 :
    m9sc_06bbab_odBoxOk 2
      ⟨1013, 1014, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_30 :
    m9sc_06bbab_odBoxOk 2
      ⟨1014, 1015, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_31 :
    m9sc_06bbab_odBoxOk 2
      ⟨1015, 1016, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_32 :
    m9sc_06bbab_odBoxOk 2
      ⟨1016, 1017, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_33 :
    m9sc_06bbab_odBoxOk 2
      ⟨1017, 1018, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_34 :
    m9sc_06bbab_odBoxOk 2
      ⟨1018, 1019, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_35 :
    m9sc_06bbab_odBoxOk 2
      ⟨1019, 1020, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_36 :
    m9sc_06bbab_odBoxOk 2
      ⟨1020, 1021, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_37 :
    m9sc_06bbab_odBoxOk 2
      ⟨1021, 1022, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_38 :
    m9sc_06bbab_odBoxOk 2
      ⟨1022, 1023, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_39 :
    m9sc_06bbab_odBoxOk 2
      ⟨1023, 1024, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_40 :
    m9sc_06bbab_odBoxOk 2
      ⟨1024, 1025, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_41 :
    m9sc_06bbab_odBoxOk 2
      ⟨1025, 1026, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_42 :
    m9sc_06bbab_odBoxOk 2
      ⟨1026, 1027, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_43 :
    m9sc_06bbab_odBoxOk 2
      ⟨1027, 1028, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_44 :
    m9sc_06bbab_odBoxOk 2
      ⟨1028, 1029, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_45 :
    m9sc_06bbab_odBoxOk 2
      ⟨1029, 1030, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_46 :
    m9sc_06bbab_odBoxOk 2
      ⟨515, 516, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_47 :
    m9sc_06bbab_odBoxOk 2
      ⟨516, 517, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_48 :
    m9sc_06bbab_odBoxOk 2
      ⟨517, 518, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_49 :
    m9sc_06bbab_odBoxOk 2
      ⟨518, 519, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_50 :
    m9sc_06bbab_odBoxOk 2
      ⟨519, 520, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_51 :
    m9sc_06bbab_odBoxOk 2
      ⟨520, 521, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_52 :
    m9sc_06bbab_odBoxOk 2
      ⟨521, 522, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_53 :
    m9sc_06bbab_odBoxOk 2
      ⟨522, 523, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_54 :
    m9sc_06bbab_odBoxOk 2
      ⟨523, 524, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_55 :
    m9sc_06bbab_odBoxOk 2
      ⟨524, 525, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_56 :
    m9sc_06bbab_odBoxOk 2
      ⟨525, 526, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_57 :
    m9sc_06bbab_odBoxOk 2
      ⟨526, 527, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_58 :
    m9sc_06bbab_odBoxOk 2
      ⟨527, 528, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_59 :
    m9sc_06bbab_odBoxOk 2
      ⟨528, 529, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_60 :
    m9sc_06bbab_odBoxOk 2
      ⟨529, 530, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_61 :
    m9sc_06bbab_odBoxOk 2
      ⟨530, 531, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_62 :
    m9sc_06bbab_odBoxOk 2
      ⟨531, 532, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_63 :
    m9sc_06bbab_odBoxOk 2
      ⟨532, 533, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_64 :
    m9sc_06bbab_odBoxOk 2
      ⟨533, 534, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_65 :
    m9sc_06bbab_odBoxOk 2
      ⟨534, 535, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_66 :
    m9sc_06bbab_odBoxOk 2
      ⟨535, 536, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_67 :
    m9sc_06bbab_odBoxOk 2
      ⟨536, 537, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_68 :
    m9sc_06bbab_odBoxOk 2
      ⟨537, 538, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_69 :
    m9sc_06bbab_odBoxOk 2
      ⟨538, 539, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_70 :
    m9sc_06bbab_odBoxOk 2
      ⟨539, 540, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_71 :
    m9sc_06bbab_odBoxOk 2
      ⟨540, 541, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_72 :
    m9sc_06bbab_odBoxOk 2
      ⟨541, 542, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_73 :
    m9sc_06bbab_odBoxOk 2
      ⟨542, 543, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_74 :
    m9sc_06bbab_odBoxOk 2
      ⟨543, 544, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_75 :
    m9sc_06bbab_odBoxOk 2
      ⟨544, 545, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_76 :
    m9sc_06bbab_odBoxOk 2
      ⟨545, 546, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_77 :
    m9sc_06bbab_odBoxOk 2
      ⟨546, 547, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_78 :
    m9sc_06bbab_odBoxOk 2
      ⟨547, 548, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_79 :
    m9sc_06bbab_odBoxOk 2
      ⟨548, 549, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_80 :
    m9sc_06bbab_odBoxOk 2
      ⟨549, 550, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_81 :
    m9sc_06bbab_odBoxOk 2
      ⟨550, 551, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_82 :
    m9sc_06bbab_odBoxOk 2
      ⟨551, 552, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_83 :
    m9sc_06bbab_odBoxOk 2
      ⟨552, 553, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_84 :
    m9sc_06bbab_odBoxOk 2
      ⟨553, 554, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_85 :
    m9sc_06bbab_odBoxOk 2
      ⟨554, 555, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_86 :
    m9sc_06bbab_odBoxOk 2
      ⟨555, 556, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_87 :
    m9sc_06bbab_odBoxOk 2
      ⟨556, 557, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_88 :
    m9sc_06bbab_odBoxOk 2
      ⟨557, 558, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_89 :
    m9sc_06bbab_odBoxOk 2
      ⟨558, 559, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_90 :
    m9sc_06bbab_odBoxOk 2
      ⟨559, 560, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_91 :
    m9sc_06bbab_odBoxOk 2
      ⟨560, 561, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_92 :
    m9sc_06bbab_odBoxOk 2
      ⟨561, 562, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_93 :
    m9sc_06bbab_odBoxOk 2
      ⟨562, 563, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_94 :
    m9sc_06bbab_odBoxOk 2
      ⟨563, 564, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_95 :
    m9sc_06bbab_odBoxOk 2
      ⟨564, 565, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_96 :
    m9sc_06bbab_odBoxOk 2
      ⟨565, 566, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_97 :
    m9sc_06bbab_odBoxOk 2
      ⟨566, 567, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_98 :
    m9sc_06bbab_odBoxOk 2
      ⟨567, 568, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_99 :
    m9sc_06bbab_odBoxOk 2
      ⟨568, 569, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_100 :
    m9sc_06bbab_odBoxOk 2
      ⟨569, 570, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_101 :
    m9sc_06bbab_odBoxOk 2
      ⟨570, 571, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_102 :
    m9sc_06bbab_odBoxOk 2
      ⟨571, 572, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_103 :
    m9sc_06bbab_odBoxOk 2
      ⟨572, 573, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_104 :
    m9sc_06bbab_odBoxOk 2
      ⟨573, 574, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_105 :
    m9sc_06bbab_odBoxOk 2
      ⟨574, 575, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_106 :
    m9sc_06bbab_odBoxOk 2
      ⟨575, 576, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_107 :
    m9sc_06bbab_odBoxOk 2
      ⟨576, 577, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_108 :
    m9sc_06bbab_odBoxOk 2
      ⟨577, 578, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_109 :
    m9sc_06bbab_odBoxOk 2
      ⟨578, 579, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_110 :
    m9sc_06bbab_odBoxOk 2
      ⟨579, 580, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_111 :
    m9sc_06bbab_odBoxOk 2
      ⟨580, 581, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_112 :
    m9sc_06bbab_odBoxOk 2
      ⟨581, 582, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_113 :
    m9sc_06bbab_odBoxOk 2
      ⟨582, 583, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_114 :
    m9sc_06bbab_odBoxOk 2
      ⟨583, 584, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_115 :
    m9sc_06bbab_odBoxOk 2
      ⟨584, 585, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_116 :
    m9sc_06bbab_odBoxOk 2
      ⟨585, 586, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_117 :
    m9sc_06bbab_odBoxOk 2
      ⟨586, 587, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_118 :
    m9sc_06bbab_odBoxOk 2
      ⟨587, 588, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_119 :
    m9sc_06bbab_odBoxOk 2
      ⟨588, 589, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_120 :
    m9sc_06bbab_odBoxOk 2
      ⟨589, 590, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_121 :
    m9sc_06bbab_odBoxOk 2
      ⟨590, 591, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_122 :
    m9sc_06bbab_odBoxOk 2
      ⟨591, 592, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_123 :
    m9sc_06bbab_odBoxOk 2
      ⟨592, 593, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_124 :
    m9sc_06bbab_odBoxOk 2
      ⟨593, 594, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_125 :
    m9sc_06bbab_odBoxOk 2
      ⟨594, 595, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_126 :
    m9sc_06bbab_odBoxOk 2
      ⟨595, 596, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_127 :
    m9sc_06bbab_odBoxOk 2
      ⟨596, 597, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_128 :
    m9sc_06bbab_odBoxOk 2
      ⟨597, 598, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_129 :
    m9sc_06bbab_odBoxOk 2
      ⟨598, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_130 :
    m9sc_06bbab_odBoxOk 2
      ⟨599, 600, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_131 :
    m9sc_06bbab_odBoxOk 2
      ⟨600, 601, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_132 :
    m9sc_06bbab_odBoxOk 2
      ⟨601, 602, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_133 :
    m9sc_06bbab_odBoxOk 2
      ⟨602, 603, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_134 :
    m9sc_06bbab_odBoxOk 2
      ⟨603, 604, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_135 :
    m9sc_06bbab_odBoxOk 2
      ⟨604, 605, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_136 :
    m9sc_06bbab_odBoxOk 2
      ⟨605, 606, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_137 :
    m9sc_06bbab_odBoxOk 2
      ⟨606, 607, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_138 :
    m9sc_06bbab_odBoxOk 2
      ⟨607, 608, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_139 :
    m9sc_06bbab_odBoxOk 2
      ⟨608, 609, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_140 :
    m9sc_06bbab_odBoxOk 2
      ⟨609, 610, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_141 :
    m9sc_06bbab_odBoxOk 2
      ⟨610, 611, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_142 :
    m9sc_06bbab_odBoxOk 2
      ⟨611, 612, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_143 :
    m9sc_06bbab_odBoxOk 2
      ⟨612, 613, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_144 :
    m9sc_06bbab_odBoxOk 2
      ⟨613, 614, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_145 :
    m9sc_06bbab_odBoxOk 2
      ⟨614, 615, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_146 :
    m9sc_06bbab_odBoxOk 2
      ⟨615, 616, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_147 :
    m9sc_06bbab_odBoxOk 2
      ⟨616, 617, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_148 :
    m9sc_06bbab_odBoxOk 2
      ⟨617, 619, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_149 :
    m9sc_06bbab_odBoxOk 2
      ⟨619, 621, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_150 :
    m9sc_06bbab_odBoxOk 2
      ⟨621, 623, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_151 :
    m9sc_06bbab_odBoxOk 2
      ⟨623, 625, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_152 :
    m9sc_06bbab_odBoxOk 2
      ⟨625, 627, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_153 :
    m9sc_06bbab_odBoxOk 2
      ⟨627, 629, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_154 :
    m9sc_06bbab_odBoxOk 2
      ⟨629, 631, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_155 :
    m9sc_06bbab_odBoxOk 2
      ⟨631, 633, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_156 :
    m9sc_06bbab_odBoxOk 2
      ⟨633, 635, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_157 :
    m9sc_06bbab_odBoxOk 2
      ⟨635, 637, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_158 :
    m9sc_06bbab_odBoxOk 2
      ⟨637, 639, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_159 :
    m9sc_06bbab_odBoxOk 2
      ⟨639, 641, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_160 :
    m9sc_06bbab_odBoxOk 2
      ⟨641, 643, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_161 :
    m9sc_06bbab_odBoxOk 2
      ⟨643, 645, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_162 :
    m9sc_06bbab_odBoxOk 2
      ⟨645, 647, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_163 :
    m9sc_06bbab_odBoxOk 2
      ⟨647, 649, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od2_g0_164 :
    m9sc_06bbab_odBoxOk 2
      ⟨649, 651, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private def m9sc_06bbab_od2_g0_boxes_c0 : List OddFastBox :=
  [⟨477, 479, 128, 45, 13, 1, false⟩, ⟨479, 481, 128, 45, 13, 1, false⟩,
   ⟨481, 483, 128, 45, 14, 1, false⟩, ⟨483, 485, 128, 45, 14, 1, false⟩,
   ⟨485, 487, 128, 45, 15, 1, false⟩, ⟨487, 488, 128, 45, 13, 1, false⟩,
   ⟨488, 489, 128, 45, 13, 1, false⟩, ⟨489, 490, 128, 45, 13, 1, false⟩,
   ⟨490, 491, 128, 45, 13, 1, false⟩, ⟨491, 492, 128, 45, 14, 1, false⟩,
   ⟨492, 493, 128, 45, 14, 1, false⟩, ⟨493, 494, 128, 45, 14, 1, false⟩,
   ⟨494, 495, 128, 45, 14, 1, false⟩, ⟨495, 496, 128, 45, 14, 1, false⟩,
   ⟨496, 497, 128, 45, 15, 1, false⟩, ⟨497, 498, 128, 45, 15, 1, false⟩,
   ⟨498, 499, 128, 45, 15, 1, false⟩, ⟨499, 500, 128, 45, 15, 1, false⟩,
   ⟨500, 501, 128, 45, 16, 1, false⟩, ⟨501, 502, 128, 45, 17, 1, false⟩,
   ⟨1004, 1005, 256, 51, 15, 1, false⟩, ⟨1005, 1006, 256, 51, 15, 1, false⟩,
   ⟨1006, 1007, 256, 51, 15, 1, false⟩, ⟨1007, 1008, 256, 51, 15, 1, false⟩,
   ⟨1008, 1009, 256, 51, 15, 1, false⟩, ⟨1009, 1010, 256, 51, 15, 1, false⟩,
   ⟨1010, 1011, 256, 51, 15, 1, false⟩, ⟨1011, 1012, 256, 51, 15, 1, false⟩,
   ⟨1012, 1013, 256, 51, 15, 1, false⟩, ⟨1013, 1014, 256, 51, 15, 1, false⟩,
   ⟨1014, 1015, 256, 51, 15, 1, false⟩, ⟨1015, 1016, 256, 51, 15, 1, false⟩,
   ⟨1016, 1017, 256, 51, 15, 1, false⟩, ⟨1017, 1018, 256, 51, 15, 1, false⟩,
   ⟨1018, 1019, 256, 51, 15, 1, false⟩, ⟨1019, 1020, 256, 51, 15, 1, false⟩,
   ⟨1020, 1021, 256, 51, 15, 1, false⟩, ⟨1021, 1022, 256, 51, 15, 1, false⟩,
   ⟨1022, 1023, 256, 51, 15, 1, false⟩, ⟨1023, 1024, 256, 51, 15, 1, false⟩,
   ⟨1024, 1025, 256, 50, 15, 1, false⟩, ⟨1025, 1026, 256, 50, 15, 1, false⟩,
   ⟨1026, 1027, 256, 50, 15, 1, false⟩, ⟨1027, 1028, 256, 50, 15, 1, false⟩,
   ⟨1028, 1029, 256, 50, 15, 1, false⟩, ⟨1029, 1030, 256, 50, 15, 1, false⟩,
   ⟨515, 516, 128, 44, 17, 1, false⟩, ⟨516, 517, 128, 44, 16, 1, false⟩,
   ⟨517, 518, 128, 44, 16, 1, false⟩, ⟨518, 519, 128, 44, 15, 1, false⟩,
   ⟨519, 520, 128, 44, 15, 1, false⟩, ⟨520, 521, 128, 44, 15, 1, false⟩,
   ⟨521, 522, 128, 44, 15, 1, false⟩, ⟨522, 523, 128, 44, 15, 1, false⟩,
   ⟨523, 524, 128, 44, 15, 1, false⟩, ⟨524, 525, 128, 44, 15, 1, false⟩,
   ⟨525, 526, 128, 44, 14, 1, false⟩, ⟨526, 527, 128, 44, 14, 1, false⟩,
   ⟨527, 528, 128, 44, 14, 1, false⟩, ⟨528, 529, 128, 44, 14, 1, false⟩]
private def m9sc_06bbab_od2_g0_boxes_c1 : List OddFastBox :=
  [⟨529, 530, 128, 44, 14, 1, false⟩, ⟨530, 531, 128, 44, 14, 1, false⟩,
   ⟨531, 532, 128, 44, 14, 1, false⟩, ⟨532, 533, 128, 44, 14, 1, false⟩,
   ⟨533, 534, 128, 44, 14, 1, false⟩, ⟨534, 535, 128, 44, 14, 1, false⟩,
   ⟨535, 536, 128, 44, 14, 1, false⟩, ⟨536, 537, 128, 44, 14, 1, false⟩,
   ⟨537, 538, 128, 44, 14, 1, false⟩, ⟨538, 539, 128, 44, 14, 1, false⟩,
   ⟨539, 540, 128, 44, 14, 1, false⟩, ⟨540, 541, 128, 44, 14, 1, false⟩,
   ⟨541, 542, 128, 44, 14, 1, false⟩, ⟨542, 543, 128, 44, 14, 1, false⟩,
   ⟨543, 544, 128, 44, 14, 1, false⟩, ⟨544, 545, 128, 44, 14, 1, false⟩,
   ⟨545, 546, 128, 44, 14, 1, false⟩, ⟨546, 547, 128, 44, 14, 1, false⟩,
   ⟨547, 548, 128, 44, 14, 1, false⟩, ⟨548, 549, 128, 44, 14, 1, false⟩,
   ⟨549, 550, 128, 44, 14, 1, false⟩, ⟨550, 551, 128, 44, 14, 1, false⟩,
   ⟨551, 552, 128, 44, 14, 1, false⟩, ⟨552, 553, 128, 44, 14, 1, false⟩,
   ⟨553, 554, 128, 44, 14, 1, false⟩, ⟨554, 555, 128, 44, 14, 1, false⟩,
   ⟨555, 556, 128, 44, 14, 1, false⟩, ⟨556, 557, 128, 44, 14, 1, false⟩,
   ⟨557, 558, 128, 44, 14, 1, false⟩, ⟨558, 559, 128, 44, 14, 1, false⟩,
   ⟨559, 560, 128, 44, 14, 1, false⟩, ⟨560, 561, 128, 44, 14, 1, false⟩,
   ⟨561, 562, 128, 44, 14, 1, false⟩, ⟨562, 563, 128, 44, 14, 1, false⟩,
   ⟨563, 564, 128, 44, 14, 1, false⟩, ⟨564, 565, 128, 44, 14, 1, false⟩,
   ⟨565, 566, 128, 44, 14, 1, false⟩, ⟨566, 567, 128, 44, 14, 1, false⟩,
   ⟨567, 568, 128, 44, 14, 1, false⟩, ⟨568, 569, 128, 44, 14, 1, false⟩,
   ⟨569, 570, 128, 44, 14, 1, false⟩, ⟨570, 571, 128, 44, 14, 1, false⟩,
   ⟨571, 572, 128, 44, 14, 1, false⟩, ⟨572, 573, 128, 44, 14, 1, false⟩,
   ⟨573, 574, 128, 44, 14, 1, false⟩, ⟨574, 575, 128, 44, 14, 1, false⟩,
   ⟨575, 576, 128, 44, 14, 1, false⟩, ⟨576, 577, 128, 44, 15, 1, false⟩,
   ⟨577, 578, 128, 44, 15, 1, false⟩, ⟨578, 579, 128, 44, 15, 1, false⟩,
   ⟨579, 580, 128, 44, 15, 1, false⟩, ⟨580, 581, 128, 44, 15, 1, false⟩,
   ⟨581, 582, 128, 44, 15, 1, false⟩, ⟨582, 583, 128, 44, 15, 1, false⟩,
   ⟨583, 584, 128, 44, 15, 1, false⟩, ⟨584, 585, 128, 44, 15, 1, false⟩,
   ⟨585, 586, 128, 44, 15, 1, false⟩, ⟨586, 587, 128, 44, 15, 1, false⟩,
   ⟨587, 588, 128, 44, 15, 1, false⟩, ⟨588, 589, 128, 44, 15, 1, false⟩]
private def m9sc_06bbab_od2_g0_boxes_c2 : List OddFastBox :=
  [⟨589, 590, 128, 44, 15, 1, false⟩, ⟨590, 591, 128, 44, 15, 1, false⟩,
   ⟨591, 592, 128, 44, 15, 1, false⟩, ⟨592, 593, 128, 44, 15, 1, false⟩,
   ⟨593, 594, 128, 44, 15, 1, false⟩, ⟨594, 595, 128, 44, 15, 1, false⟩,
   ⟨595, 596, 128, 44, 14, 1, false⟩, ⟨596, 597, 128, 44, 14, 1, false⟩,
   ⟨597, 598, 128, 44, 14, 1, false⟩, ⟨598, 599, 128, 44, 14, 1, false⟩,
   ⟨599, 600, 128, 44, 14, 1, false⟩, ⟨600, 601, 128, 44, 14, 1, false⟩,
   ⟨601, 602, 128, 44, 14, 1, false⟩, ⟨602, 603, 128, 44, 14, 1, false⟩,
   ⟨603, 604, 128, 44, 14, 1, false⟩, ⟨604, 605, 128, 44, 14, 1, false⟩,
   ⟨605, 606, 128, 44, 14, 1, false⟩, ⟨606, 607, 128, 44, 13, 1, false⟩,
   ⟨607, 608, 128, 44, 13, 1, false⟩, ⟨608, 609, 128, 44, 13, 1, false⟩,
   ⟨609, 610, 128, 44, 13, 1, false⟩, ⟨610, 611, 128, 44, 13, 1, false⟩,
   ⟨611, 612, 128, 44, 13, 1, false⟩, ⟨612, 613, 128, 44, 13, 1, false⟩,
   ⟨613, 614, 128, 44, 13, 1, false⟩, ⟨614, 615, 128, 44, 13, 1, false⟩,
   ⟨615, 616, 128, 44, 13, 1, false⟩, ⟨616, 617, 128, 44, 13, 1, false⟩,
   ⟨617, 619, 128, 44, 15, 1, false⟩, ⟨619, 621, 128, 44, 15, 1, false⟩,
   ⟨621, 623, 128, 44, 14, 1, false⟩, ⟨623, 625, 128, 44, 14, 1, false⟩,
   ⟨625, 627, 128, 44, 14, 1, false⟩, ⟨627, 629, 128, 44, 13, 1, false⟩,
   ⟨629, 631, 128, 44, 13, 1, false⟩, ⟨631, 633, 128, 44, 13, 1, false⟩,
   ⟨633, 635, 128, 44, 13, 1, false⟩, ⟨635, 637, 128, 44, 13, 1, false⟩,
   ⟨637, 639, 128, 44, 13, 1, false⟩, ⟨639, 641, 128, 44, 13, 1, false⟩,
   ⟨641, 643, 128, 43, 13, 1, false⟩, ⟨643, 645, 128, 43, 12, 1, false⟩,
   ⟨645, 647, 128, 43, 12, 1, false⟩, ⟨647, 649, 128, 43, 12, 1, false⟩,
   ⟨649, 651, 128, 43, 12, 1, false⟩]
private def m9sc_06bbab_od2_g0_boxes : List OddFastBox :=
  m9sc_06bbab_od2_g0_boxes_c0 ++ m9sc_06bbab_od2_g0_boxes_c1 ++ m9sc_06bbab_od2_g0_boxes_c2
private theorem m9sc_06bbab_od2_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 2 48 1 651 128
      529 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 2 48 1 651 128
      477 128 (m9sc_06bbab_od2_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_59 <|
  hr
private theorem m9sc_06bbab_od2_g0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 2 48 1 651 128
      589 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 2 48 1 651 128
      529 128 (m9sc_06bbab_od2_g0_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_83 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_84 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_85 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_86 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_87 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_88 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_89 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_90 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_91 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_92 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_93 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_94 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_95 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_96 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_97 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_98 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_99 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_100 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_101 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_102 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_103 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_104 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_105 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_106 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_107 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_108 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_109 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_110 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_111 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_112 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_113 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_114 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_115 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_116 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_117 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_118 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_119 <|
  hr
private theorem m9sc_06bbab_od2_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 2 48 1 651 128
      589 128 m9sc_06bbab_od2_g0_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_120 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_121 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_122 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_123 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_124 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_125 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_126 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_127 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_128 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_129 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_130 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_131 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_132 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_133 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_134 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_135 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_136 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_137 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_138 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_139 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_140 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_141 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_142 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_143 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_144 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_145 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_146 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_147 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_148 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_149 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_150 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_151 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_152 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_153 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_154 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_155 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_156 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_157 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_158 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_159 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_160 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_161 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_162 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_163 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od2_g0_164 <|
  checkOddSegFast_nil (by decide)
private theorem m9sc_06bbab_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 2 48 1 651 128
      477 128 m9sc_06bbab_od2_g0_boxes = true :=
  m9sc_06bbab_od2_g0_ok_s0 <|
  m9sc_06bbab_od2_g0_ok_s1 <|
  m9sc_06bbab_od2_g0_ok_last

private theorem m9sc_06bbab_od2_g0 :
    OnRect 4135 4136 11016 11018 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9sc_06bbab_alpha 48 1 2
        477 128 651 128) :=
  m9sc_06bbab_gOddSeg 2 477 128 (by decide) 651 128 (by decide)
    m9sc_06bbab_od2_g0_boxes rfl m9sc_06bbab_od2_g0_ok

private theorem m9sc_06bbab_od3_g0_0 :
    m9sc_06bbab_odBoxOk 3
      ⟨256, 257, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private def m9sc_06bbab_od3_g0_boxes : List OddFastBox :=
  [⟨256, 257, 64, 44, 15, 1, true⟩]
private theorem m9sc_06bbab_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 3 48 1 257 64 256 64 m9sc_06bbab_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m9sc_06bbab_od3_g0 :
    OnRect 4135 4136 11016 11018 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9sc_06bbab_alpha 48 1 3
        256 64 257 64) :=
  m9sc_06bbab_gOddSeg 3 256 64 (by decide) 257 64 (by decide)
    m9sc_06bbab_od3_g0_boxes rfl m9sc_06bbab_od3_g0_ok

private theorem m9sc_06bbab_od3_g1_0 :
    m9sc_06bbab_odBoxOk 3
      ⟨4505, 4521, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_1 :
    m9sc_06bbab_odBoxOk 3
      ⟨4521, 4537, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_2 :
    m9sc_06bbab_odBoxOk 3
      ⟨4537, 4553, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_3 :
    m9sc_06bbab_odBoxOk 3
      ⟨4553, 4569, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_4 :
    m9sc_06bbab_odBoxOk 3
      ⟨4569, 4585, 1024, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_5 :
    m9sc_06bbab_odBoxOk 3
      ⟨4585, 4601, 1024, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_6 :
    m9sc_06bbab_odBoxOk 3
      ⟨4601, 4609, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_7 :
    m9sc_06bbab_odBoxOk 3
      ⟨4609, 4617, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_8 :
    m9sc_06bbab_odBoxOk 3
      ⟨4617, 4625, 1024, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_9 :
    m9sc_06bbab_odBoxOk 3
      ⟨4625, 4629, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_10 :
    m9sc_06bbab_odBoxOk 3
      ⟨4629, 4633, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_11 :
    m9sc_06bbab_odBoxOk 3
      ⟨4633, 4637, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_12 :
    m9sc_06bbab_odBoxOk 3
      ⟨4637, 4641, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_13 :
    m9sc_06bbab_odBoxOk 3
      ⟨4641, 4645, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_14 :
    m9sc_06bbab_odBoxOk 3
      ⟨4645, 4649, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_15 :
    m9sc_06bbab_odBoxOk 3
      ⟨4649, 4653, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_16 :
    m9sc_06bbab_odBoxOk 3
      ⟨4653, 4657, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_17 :
    m9sc_06bbab_odBoxOk 3
      ⟨4657, 4661, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_18 :
    m9sc_06bbab_odBoxOk 3
      ⟨4661, 4665, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_19 :
    m9sc_06bbab_odBoxOk 3
      ⟨4665, 4669, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_20 :
    m9sc_06bbab_odBoxOk 3
      ⟨4669, 4673, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_21 :
    m9sc_06bbab_odBoxOk 3
      ⟨4673, 4677, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_22 :
    m9sc_06bbab_odBoxOk 3
      ⟨4677, 4679, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_23 :
    m9sc_06bbab_odBoxOk 3
      ⟨4679, 4681, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_24 :
    m9sc_06bbab_odBoxOk 3
      ⟨4681, 4683, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_25 :
    m9sc_06bbab_odBoxOk 3
      ⟨4683, 4685, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_26 :
    m9sc_06bbab_odBoxOk 3
      ⟨4685, 4687, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_27 :
    m9sc_06bbab_odBoxOk 3
      ⟨4687, 4689, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_28 :
    m9sc_06bbab_odBoxOk 3
      ⟨4689, 4691, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_29 :
    m9sc_06bbab_odBoxOk 3
      ⟨4691, 4693, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_30 :
    m9sc_06bbab_odBoxOk 3
      ⟨4693, 4695, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_31 :
    m9sc_06bbab_odBoxOk 3
      ⟨4695, 4697, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_32 :
    m9sc_06bbab_odBoxOk 3
      ⟨4697, 4699, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_33 :
    m9sc_06bbab_odBoxOk 3
      ⟨4699, 4701, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_34 :
    m9sc_06bbab_odBoxOk 3
      ⟨4701, 4703, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_35 :
    m9sc_06bbab_odBoxOk 3
      ⟨4703, 4705, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_36 :
    m9sc_06bbab_odBoxOk 3
      ⟨4705, 4707, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_37 :
    m9sc_06bbab_odBoxOk 3
      ⟨4707, 4709, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_38 :
    m9sc_06bbab_odBoxOk 3
      ⟨4709, 4711, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_39 :
    m9sc_06bbab_odBoxOk 3
      ⟨4711, 4713, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_40 :
    m9sc_06bbab_odBoxOk 3
      ⟨4713, 4715, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_41 :
    m9sc_06bbab_odBoxOk 3
      ⟨4715, 4717, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_42 :
    m9sc_06bbab_odBoxOk 3
      ⟨4717, 4719, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_43 :
    m9sc_06bbab_odBoxOk 3
      ⟨4719, 4721, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_44 :
    m9sc_06bbab_odBoxOk 3
      ⟨4721, 4723, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_45 :
    m9sc_06bbab_odBoxOk 3
      ⟨4723, 4725, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_46 :
    m9sc_06bbab_odBoxOk 3
      ⟨4725, 4729, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_47 :
    m9sc_06bbab_odBoxOk 3
      ⟨4729, 4733, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_48 :
    m9sc_06bbab_odBoxOk 3
      ⟨4733, 4737, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_49 :
    m9sc_06bbab_odBoxOk 3
      ⟨4737, 4741, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_50 :
    m9sc_06bbab_odBoxOk 3
      ⟨4741, 4745, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_51 :
    m9sc_06bbab_odBoxOk 3
      ⟨4745, 4749, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_52 :
    m9sc_06bbab_odBoxOk 3
      ⟨4749, 4753, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_53 :
    m9sc_06bbab_odBoxOk 3
      ⟨4753, 4757, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_54 :
    m9sc_06bbab_odBoxOk 3
      ⟨4757, 4761, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_55 :
    m9sc_06bbab_odBoxOk 3
      ⟨4761, 4765, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_56 :
    m9sc_06bbab_odBoxOk 3
      ⟨4765, 4769, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_57 :
    m9sc_06bbab_odBoxOk 3
      ⟨4769, 4773, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_58 :
    m9sc_06bbab_odBoxOk 3
      ⟨4773, 4781, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_59 :
    m9sc_06bbab_odBoxOk 3
      ⟨4781, 4789, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_60 :
    m9sc_06bbab_odBoxOk 3
      ⟨4789, 4797, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_61 :
    m9sc_06bbab_odBoxOk 3
      ⟨4797, 4805, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_62 :
    m9sc_06bbab_odBoxOk 3
      ⟨4805, 4813, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_63 :
    m9sc_06bbab_odBoxOk 3
      ⟨4813, 4821, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_64 :
    m9sc_06bbab_odBoxOk 3
      ⟨4821, 4829, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_65 :
    m9sc_06bbab_odBoxOk 3
      ⟨4829, 4837, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_66 :
    m9sc_06bbab_odBoxOk 3
      ⟨4837, 4845, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_67 :
    m9sc_06bbab_odBoxOk 3
      ⟨4845, 4853, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_68 :
    m9sc_06bbab_odBoxOk 3
      ⟨4853, 4861, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_69 :
    m9sc_06bbab_odBoxOk 3
      ⟨4861, 4869, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_70 :
    m9sc_06bbab_odBoxOk 3
      ⟨4869, 4877, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_71 :
    m9sc_06bbab_odBoxOk 3
      ⟨4877, 4885, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_72 :
    m9sc_06bbab_odBoxOk 3
      ⟨4885, 4893, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_73 :
    m9sc_06bbab_odBoxOk 3
      ⟨4893, 4901, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_74 :
    m9sc_06bbab_odBoxOk 3
      ⟨4901, 4909, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_75 :
    m9sc_06bbab_odBoxOk 3
      ⟨4909, 4917, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_76 :
    m9sc_06bbab_odBoxOk 3
      ⟨4917, 4933, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_77 :
    m9sc_06bbab_odBoxOk 3
      ⟨4933, 4949, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_78 :
    m9sc_06bbab_odBoxOk 3
      ⟨4949, 4965, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_79 :
    m9sc_06bbab_odBoxOk 3
      ⟨4965, 4981, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_80 :
    m9sc_06bbab_odBoxOk 3
      ⟨4981, 4997, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_81 :
    m9sc_06bbab_odBoxOk 3
      ⟨4997, 5013, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_82 :
    m9sc_06bbab_odBoxOk 3
      ⟨5013, 5029, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_83 :
    m9sc_06bbab_odBoxOk 3
      ⟨5029, 5045, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_84 :
    m9sc_06bbab_odBoxOk 3
      ⟨5045, 5061, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_85 :
    m9sc_06bbab_odBoxOk 3
      ⟨5061, 5077, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_86 :
    m9sc_06bbab_odBoxOk 3
      ⟨5077, 5093, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_87 :
    m9sc_06bbab_odBoxOk 3
      ⟨5093, 5109, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_88 :
    m9sc_06bbab_odBoxOk 3
      ⟨5109, 5125, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_89 :
    m9sc_06bbab_odBoxOk 3
      ⟨5125, 5141, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_90 :
    m9sc_06bbab_odBoxOk 3
      ⟨5141, 5157, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_91 :
    m9sc_06bbab_odBoxOk 3
      ⟨5157, 5173, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_92 :
    m9sc_06bbab_odBoxOk 3
      ⟨5173, 5189, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_93 :
    m9sc_06bbab_odBoxOk 3
      ⟨5189, 5205, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_94 :
    m9sc_06bbab_odBoxOk 3
      ⟨5205, 5221, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_95 :
    m9sc_06bbab_odBoxOk 3
      ⟨5221, 5237, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_96 :
    m9sc_06bbab_odBoxOk 3
      ⟨5237, 5253, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od3_g1_97 :
    m9sc_06bbab_odBoxOk 3
      ⟨5253, 5273, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private def m9sc_06bbab_od3_g1_boxes_c0 : List OddFastBox :=
  [⟨4505, 4521, 1024, 44, 13, 1, true⟩, ⟨4521, 4537, 1024, 44, 14, 1, true⟩,
   ⟨4537, 4553, 1024, 44, 14, 1, true⟩, ⟨4553, 4569, 1024, 44, 14, 1, true⟩,
   ⟨4569, 4585, 1024, 44, 15, 1, true⟩, ⟨4585, 4601, 1024, 44, 16, 4, true⟩,
   ⟨4601, 4609, 1024, 44, 14, 1, true⟩, ⟨4609, 4617, 1024, 44, 16, 1, false⟩,
   ⟨4617, 4625, 1024, 44, 17, 1, false⟩, ⟨4625, 4629, 1024, 50, 14, 1, false⟩,
   ⟨4629, 4633, 1024, 50, 14, 1, false⟩, ⟨4633, 4637, 1024, 50, 14, 1, false⟩,
   ⟨4637, 4641, 1024, 50, 14, 1, false⟩, ⟨4641, 4645, 1024, 50, 14, 1, false⟩,
   ⟨4645, 4649, 1024, 50, 15, 1, false⟩, ⟨4649, 4653, 1024, 50, 15, 1, false⟩,
   ⟨4653, 4657, 1024, 50, 15, 1, false⟩, ⟨4657, 4661, 1024, 50, 15, 1, false⟩,
   ⟨4661, 4665, 1024, 50, 16, 1, false⟩, ⟨4665, 4669, 1024, 50, 16, 1, false⟩,
   ⟨4669, 4673, 1024, 50, 16, 1, false⟩, ⟨4673, 4677, 1024, 50, 18, 1, false⟩,
   ⟨4677, 4679, 1024, 50, 16, 1, false⟩, ⟨4679, 4681, 1024, 50, 16, 1, false⟩,
   ⟨4681, 4683, 1024, 50, 16, 1, false⟩, ⟨4683, 4685, 1024, 50, 16, 1, false⟩,
   ⟨4685, 4687, 1024, 50, 16, 1, false⟩, ⟨4687, 4689, 1024, 50, 16, 1, false⟩,
   ⟨4689, 4691, 1024, 50, 17, 1, false⟩, ⟨4691, 4693, 1024, 50, 17, 1, false⟩,
   ⟨4693, 4695, 1024, 50, 17, 1, false⟩, ⟨4695, 4697, 1024, 50, 18, 1, false⟩,
   ⟨4697, 4699, 1024, 50, 18, 1, false⟩, ⟨4699, 4701, 1024, 50, 18, 1, false⟩,
   ⟨4701, 4703, 1024, 50, 18, 1, false⟩, ⟨4703, 4705, 1024, 50, 18, 1, false⟩,
   ⟨4705, 4707, 1024, 50, 18, 1, false⟩, ⟨4707, 4709, 1024, 50, 17, 1, false⟩,
   ⟨4709, 4711, 1024, 50, 17, 1, false⟩, ⟨4711, 4713, 1024, 50, 17, 1, false⟩,
   ⟨4713, 4715, 1024, 50, 16, 1, false⟩, ⟨4715, 4717, 1024, 50, 16, 1, false⟩,
   ⟨4717, 4719, 1024, 50, 16, 1, false⟩, ⟨4719, 4721, 1024, 50, 16, 1, false⟩,
   ⟨4721, 4723, 1024, 50, 16, 1, false⟩, ⟨4723, 4725, 1024, 50, 16, 1, false⟩,
   ⟨4725, 4729, 1024, 50, 18, 1, false⟩, ⟨4729, 4733, 1024, 50, 16, 1, false⟩,
   ⟨4733, 4737, 1024, 50, 16, 1, false⟩, ⟨4737, 4741, 1024, 50, 16, 1, false⟩,
   ⟨4741, 4745, 1024, 50, 15, 1, false⟩, ⟨4745, 4749, 1024, 50, 15, 1, false⟩,
   ⟨4749, 4753, 1024, 50, 15, 1, false⟩, ⟨4753, 4757, 1024, 50, 15, 1, false⟩,
   ⟨4757, 4761, 1024, 50, 15, 1, false⟩, ⟨4761, 4765, 1024, 50, 14, 1, false⟩,
   ⟨4765, 4769, 1024, 50, 14, 1, false⟩, ⟨4769, 4773, 1024, 50, 14, 1, false⟩,
   ⟨4773, 4781, 1024, 44, 16, 1, false⟩, ⟨4781, 4789, 1024, 44, 16, 1, false⟩]
private def m9sc_06bbab_od3_g1_boxes_c1 : List OddFastBox :=
  [⟨4789, 4797, 1024, 44, 15, 1, false⟩, ⟨4797, 4805, 1024, 44, 15, 1, false⟩,
   ⟨4805, 4813, 1024, 44, 14, 1, false⟩, ⟨4813, 4821, 1024, 44, 14, 1, false⟩,
   ⟨4821, 4829, 1024, 44, 14, 1, false⟩, ⟨4829, 4837, 1024, 44, 14, 1, false⟩,
   ⟨4837, 4845, 1024, 44, 14, 1, false⟩, ⟨4845, 4853, 1024, 44, 14, 1, false⟩,
   ⟨4853, 4861, 1024, 44, 14, 1, false⟩, ⟨4861, 4869, 1024, 44, 13, 1, false⟩,
   ⟨4869, 4877, 1024, 44, 13, 1, false⟩, ⟨4877, 4885, 1024, 44, 13, 1, false⟩,
   ⟨4885, 4893, 1024, 44, 13, 1, false⟩, ⟨4893, 4901, 1024, 44, 13, 1, false⟩,
   ⟨4901, 4909, 1024, 44, 13, 1, false⟩, ⟨4909, 4917, 1024, 44, 13, 1, false⟩,
   ⟨4917, 4933, 1024, 44, 16, 1, false⟩, ⟨4933, 4949, 1024, 44, 15, 1, false⟩,
   ⟨4949, 4965, 1024, 44, 14, 1, false⟩, ⟨4965, 4981, 1024, 44, 14, 1, false⟩,
   ⟨4981, 4997, 1024, 44, 14, 1, false⟩, ⟨4997, 5013, 1024, 44, 14, 1, false⟩,
   ⟨5013, 5029, 1024, 44, 14, 1, false⟩, ⟨5029, 5045, 1024, 44, 13, 1, false⟩,
   ⟨5045, 5061, 1024, 44, 13, 1, false⟩, ⟨5061, 5077, 1024, 44, 13, 1, false⟩,
   ⟨5077, 5093, 1024, 44, 13, 1, false⟩, ⟨5093, 5109, 1024, 44, 13, 1, false⟩,
   ⟨5109, 5125, 1024, 44, 13, 1, false⟩, ⟨5125, 5141, 1024, 43, 13, 1, false⟩,
   ⟨5141, 5157, 1024, 43, 13, 1, false⟩, ⟨5157, 5173, 1024, 43, 13, 1, false⟩,
   ⟨5173, 5189, 1024, 43, 13, 1, false⟩, ⟨5189, 5205, 1024, 43, 13, 1, false⟩,
   ⟨5205, 5221, 1024, 43, 12, 1, false⟩, ⟨5221, 5237, 1024, 43, 12, 1, false⟩,
   ⟨5237, 5253, 1024, 43, 12, 1, false⟩, ⟨5253, 5273, 1024, 43, 13, 1, false⟩]
private def m9sc_06bbab_od3_g1_boxes : List OddFastBox :=
  m9sc_06bbab_od3_g1_boxes_c0 ++ m9sc_06bbab_od3_g1_boxes_c1
private theorem m9sc_06bbab_od3_g1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 3 48 1 5273 1024
      4789 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 3 48 1 5273 1024
      4505 1024 (m9sc_06bbab_od3_g1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_55 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_56 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_57 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_58 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_59 <|
  hr
private theorem m9sc_06bbab_od3_g1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 3 48 1 5273 1024
      4789 1024 m9sc_06bbab_od3_g1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_60 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_61 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_62 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_63 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_64 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_65 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_66 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_67 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_68 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_69 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_70 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_71 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_72 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_73 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_74 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_75 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_76 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_77 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_78 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_79 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_80 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_81 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_82 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_83 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_84 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_85 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_86 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_87 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_88 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_89 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_90 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_91 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_92 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_93 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_94 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_95 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_96 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od3_g1_97 <|
  checkOddSegFast_nil (by decide)
private theorem m9sc_06bbab_od3_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 3 48 1 5273 1024
      4505 1024 m9sc_06bbab_od3_g1_boxes = true :=
  m9sc_06bbab_od3_g1_ok_s0 <|
  m9sc_06bbab_od3_g1_ok_last

private theorem m9sc_06bbab_od3_g1 :
    OnRect 4135 4136 11016 11018 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9sc_06bbab_alpha 48 1 3
        4505 1024 5273 1024) :=
  m9sc_06bbab_gOddSeg 3 4505 1024 (by decide) 5273 1024 (by decide)
    m9sc_06bbab_od3_g1_boxes rfl m9sc_06bbab_od3_g1_ok

private theorem m9sc_06bbab_od4_g0_0 :
    m9sc_06bbab_odBoxOk 4
      ⟨6211, 6223, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_g0_1 :
    m9sc_06bbab_odBoxOk 4
      ⟨6223, 6235, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_g0_2 :
    m9sc_06bbab_odBoxOk 4
      ⟨6235, 6241, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_g0_3 :
    m9sc_06bbab_odBoxOk 4
      ⟨6241, 6247, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_g0_4 :
    m9sc_06bbab_odBoxOk 4
      ⟨6247, 6253, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_g0_5 :
    m9sc_06bbab_odBoxOk 4
      ⟨6253, 6259, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_g0_6 :
    m9sc_06bbab_odBoxOk 4
      ⟨6259, 6265, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_g0_7 :
    m9sc_06bbab_odBoxOk 4
      ⟨6265, 6271, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_g0_8 :
    m9sc_06bbab_odBoxOk 4
      ⟨6271, 6277, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_g0_9 :
    m9sc_06bbab_odBoxOk 4
      ⟨6277, 6283, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_g0_10 :
    m9sc_06bbab_odBoxOk 4
      ⟨6283, 6295, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od4_g0_11 :
    m9sc_06bbab_odBoxOk 4
      ⟨6295, 6307, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private def m9sc_06bbab_od4_g0_boxes : List OddFastBox :=
  [⟨6211, 6223, 1024, 42, 13, 1, false⟩, ⟨6223, 6235, 1024, 42, 14, 1, false⟩,
   ⟨6235, 6241, 1024, 48, 13, 1, false⟩, ⟨6241, 6247, 1024, 48, 14, 1, false⟩,
   ⟨6247, 6253, 1024, 48, 15, 1, false⟩, ⟨6253, 6259, 1024, 48, 15, 1, false⟩,
   ⟨6259, 6265, 1024, 48, 15, 1, false⟩, ⟨6265, 6271, 1024, 48, 15, 1, false⟩,
   ⟨6271, 6277, 1024, 48, 14, 1, false⟩, ⟨6277, 6283, 1024, 48, 13, 1, false⟩,
   ⟨6283, 6295, 1024, 42, 14, 1, false⟩, ⟨6295, 6307, 1024, 42, 13, 1, false⟩]
private theorem m9sc_06bbab_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 4 48 1 6307 1024 6211 1024 m9sc_06bbab_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od4_g0_11 <|
  checkOddSegFast_nil (by decide)

private theorem m9sc_06bbab_od4_g0 :
    OnRect 4135 4136 11016 11018 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9sc_06bbab_alpha 48 1 4
        6211 1024 6307 1024) :=
  m9sc_06bbab_gOddSeg 4 6211 1024 (by decide) 6307 1024 (by decide)
    m9sc_06bbab_od4_g0_boxes rfl m9sc_06bbab_od4_g0_ok

private theorem m9sc_06bbab_od5_g0_0 :
    m9sc_06bbab_odBoxOk 5
      ⟨6481, 6489, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_g0_1 :
    m9sc_06bbab_odBoxOk 5
      ⟨6489, 6497, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_g0_2 :
    m9sc_06bbab_odBoxOk 5
      ⟨6497, 6505, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_g0_3 :
    m9sc_06bbab_odBoxOk 5
      ⟨6505, 6513, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_g0_4 :
    m9sc_06bbab_odBoxOk 5
      ⟨6513, 6517, 1024, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_g0_5 :
    m9sc_06bbab_odBoxOk 5
      ⟨6517, 6521, 1024, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_g0_6 :
    m9sc_06bbab_odBoxOk 5
      ⟨6521, 6525, 1024, 48, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_g0_7 :
    m9sc_06bbab_odBoxOk 5
      ⟨6525, 6529, 1024, 48, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_g0_8 :
    m9sc_06bbab_odBoxOk 5
      ⟨6529, 6533, 1024, 48, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_g0_9 :
    m9sc_06bbab_odBoxOk 5
      ⟨6533, 6537, 1024, 48, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_g0_10 :
    m9sc_06bbab_odBoxOk 5
      ⟨6537, 6541, 1024, 48, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_g0_11 :
    m9sc_06bbab_odBoxOk 5
      ⟨6541, 6545, 1024, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_g0_12 :
    m9sc_06bbab_odBoxOk 5
      ⟨6545, 6553, 1024, 42, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_g0_13 :
    m9sc_06bbab_odBoxOk 5
      ⟨6553, 6561, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_g0_14 :
    m9sc_06bbab_odBoxOk 5
      ⟨6561, 6569, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_g0_15 :
    m9sc_06bbab_odBoxOk 5
      ⟨6569, 6577, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_g0_16 :
    m9sc_06bbab_odBoxOk 5
      ⟨6577, 6585, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_g0_17 :
    m9sc_06bbab_odBoxOk 5
      ⟨6585, 6601, 1024, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_g0_18 :
    m9sc_06bbab_odBoxOk 5
      ⟨6601, 6609, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private def m9sc_06bbab_od5_g0_boxes : List OddFastBox :=
  [⟨6481, 6489, 1024, 42, 13, 1, true⟩, ⟨6489, 6497, 1024, 42, 13, 1, true⟩,
   ⟨6497, 6505, 1024, 42, 14, 1, true⟩, ⟨6505, 6513, 1024, 42, 14, 1, true⟩,
   ⟨6513, 6517, 1024, 48, 14, 1, true⟩, ⟨6517, 6521, 1024, 48, 14, 1, true⟩,
   ⟨6521, 6525, 1024, 48, 15, 1, true⟩, ⟨6525, 6529, 1024, 48, 15, 1, true⟩,
   ⟨6529, 6533, 1024, 48, 15, 1, true⟩, ⟨6533, 6537, 1024, 48, 15, 1, true⟩,
   ⟨6537, 6541, 1024, 48, 15, 1, true⟩, ⟨6541, 6545, 1024, 48, 14, 1, true⟩,
   ⟨6545, 6553, 1024, 42, 16, 1, true⟩, ⟨6553, 6561, 1024, 42, 14, 1, true⟩,
   ⟨6561, 6569, 1024, 42, 14, 1, true⟩, ⟨6569, 6577, 1024, 42, 13, 1, true⟩,
   ⟨6577, 6585, 1024, 42, 13, 1, true⟩, ⟨6585, 6601, 1024, 42, 15, 1, true⟩,
   ⟨6601, 6609, 1024, 42, 12, 1, true⟩]
private theorem m9sc_06bbab_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 5 48 1 6609 1024 6481 1024 m9sc_06bbab_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od5_g0_18 <|
  checkOddSegFast_nil (by decide)

private theorem m9sc_06bbab_od5_g0 :
    OnRect 4135 4136 11016 11018 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9sc_06bbab_alpha 48 1 5
        6481 1024 6609 1024) :=
  m9sc_06bbab_gOddSeg 5 6481 1024 (by decide) 6609 1024 (by decide)
    m9sc_06bbab_od5_g0_boxes rfl m9sc_06bbab_od5_g0_ok

private theorem m9sc_06bbab_od5_g1_0 :
    m9sc_06bbab_odBoxOk 5
      ⟨7073, 7083, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_g1_1 :
    m9sc_06bbab_odBoxOk 5
      ⟨7083, 7093, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_g1_2 :
    m9sc_06bbab_odBoxOk 5
      ⟨7093, 7103, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_g1_3 :
    m9sc_06bbab_odBoxOk 5
      ⟨7103, 7113, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_g1_4 :
    m9sc_06bbab_odBoxOk 5
      ⟨7113, 7123, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_g1_5 :
    m9sc_06bbab_odBoxOk 5
      ⟨7123, 7133, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_g1_6 :
    m9sc_06bbab_odBoxOk 5
      ⟨7133, 7143, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_g1_7 :
    m9sc_06bbab_odBoxOk 5
      ⟨7143, 7153, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_g1_8 :
    m9sc_06bbab_odBoxOk 5
      ⟨7153, 7163, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_g1_9 :
    m9sc_06bbab_odBoxOk 5
      ⟨7163, 7173, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_g1_10 :
    m9sc_06bbab_odBoxOk 5
      ⟨7173, 7183, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_g1_11 :
    m9sc_06bbab_odBoxOk 5
      ⟨7183, 7193, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_g1_12 :
    m9sc_06bbab_odBoxOk 5
      ⟨7193, 7203, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_g1_13 :
    m9sc_06bbab_odBoxOk 5
      ⟨7203, 7213, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_g1_14 :
    m9sc_06bbab_odBoxOk 5
      ⟨7213, 7223, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od5_g1_15 :
    m9sc_06bbab_odBoxOk 5
      ⟨7223, 7233, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private def m9sc_06bbab_od5_g1_boxes : List OddFastBox :=
  [⟨7073, 7083, 1024, 42, 12, 1, false⟩, ⟨7083, 7093, 1024, 42, 12, 1, false⟩,
   ⟨7093, 7103, 1024, 42, 12, 1, false⟩, ⟨7103, 7113, 1024, 42, 12, 1, false⟩,
   ⟨7113, 7123, 1024, 42, 13, 1, false⟩, ⟨7123, 7133, 1024, 42, 13, 1, false⟩,
   ⟨7133, 7143, 1024, 42, 13, 1, false⟩, ⟨7143, 7153, 1024, 42, 13, 1, false⟩,
   ⟨7153, 7163, 1024, 42, 13, 1, false⟩, ⟨7163, 7173, 1024, 42, 13, 1, false⟩,
   ⟨7173, 7183, 1024, 41, 13, 1, false⟩, ⟨7183, 7193, 1024, 41, 12, 1, false⟩,
   ⟨7193, 7203, 1024, 41, 12, 1, false⟩, ⟨7203, 7213, 1024, 41, 12, 1, false⟩,
   ⟨7213, 7223, 1024, 41, 12, 1, false⟩, ⟨7223, 7233, 1024, 41, 12, 1, false⟩]
private theorem m9sc_06bbab_od5_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 5 48 1 7233 1024 7073 1024 m9sc_06bbab_od5_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od5_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od5_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od5_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od5_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od5_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od5_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od5_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od5_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od5_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od5_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od5_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od5_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od5_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od5_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od5_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od5_g1_15 <|
  checkOddSegFast_nil (by decide)

private theorem m9sc_06bbab_od5_g1 :
    OnRect 4135 4136 11016 11018 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9sc_06bbab_alpha 48 1 5
        7073 1024 7233 1024) :=
  m9sc_06bbab_gOddSeg 5 7073 1024 (by decide) 7233 1024 (by decide)
    m9sc_06bbab_od5_g1_boxes rfl m9sc_06bbab_od5_g1_ok

private theorem m9sc_06bbab_od6_g0_0 :
    m9sc_06bbab_odBoxOk 6
      ⟨7923, 7931, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od6_g0_1 :
    m9sc_06bbab_odBoxOk 6
      ⟨7931, 7939, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od6_g0_2 :
    m9sc_06bbab_odBoxOk 6
      ⟨7939, 7947, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od6_g0_3 :
    m9sc_06bbab_odBoxOk 6
      ⟨7947, 7955, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od6_g0_4 :
    m9sc_06bbab_odBoxOk 6
      ⟨7955, 7963, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od6_g0_5 :
    m9sc_06bbab_odBoxOk 6
      ⟨7963, 7971, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od6_g0_6 :
    m9sc_06bbab_odBoxOk 6
      ⟨7971, 7979, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od6_g0_7 :
    m9sc_06bbab_odBoxOk 6
      ⟨7979, 7987, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private def m9sc_06bbab_od6_g0_boxes : List OddFastBox :=
  [⟨7923, 7931, 1024, 41, 12, 1, false⟩, ⟨7931, 7939, 1024, 41, 13, 1, false⟩,
   ⟨7939, 7947, 1024, 41, 13, 1, false⟩, ⟨7947, 7955, 1024, 41, 14, 1, false⟩,
   ⟨7955, 7963, 1024, 41, 13, 1, false⟩, ⟨7963, 7971, 1024, 41, 13, 1, false⟩,
   ⟨7971, 7979, 1024, 41, 12, 1, false⟩, ⟨7979, 7987, 1024, 41, 12, 1, false⟩]
private theorem m9sc_06bbab_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 6 48 1 7987 1024 7923 1024 m9sc_06bbab_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od6_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od6_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9sc_06bbab_od6_g0 :
    OnRect 4135 4136 11016 11018 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9sc_06bbab_alpha 48 1 6
        7923 1024 7987 1024) :=
  m9sc_06bbab_gOddSeg 6 7923 1024 (by decide) 7987 1024 (by decide)
    m9sc_06bbab_od6_g0_boxes rfl m9sc_06bbab_od6_g0_ok

private theorem m9sc_06bbab_od7_g0_0 :
    m9sc_06bbab_odBoxOk 7
      ⟨9045, 9061, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private def m9sc_06bbab_od7_g0_boxes : List OddFastBox :=
  [⟨9045, 9061, 1024, 40, 11, 1, false⟩]
private theorem m9sc_06bbab_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 7 48 1 9061 1024 9045 1024 m9sc_06bbab_od7_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od7_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m9sc_06bbab_od7_g0 :
    OnRect 4135 4136 11016 11018 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9sc_06bbab_alpha 48 1 7
        9045 1024 9061 1024) :=
  m9sc_06bbab_gOddSeg 7 9045 1024 (by decide) 9061 1024 (by decide)
    m9sc_06bbab_od7_g0_boxes rfl m9sc_06bbab_od7_g0_ok

private theorem m9sc_06bbab_od8_g0_0 :
    m9sc_06bbab_odBoxOk 8
      ⟨10409, 10417, 1024, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od8_g0_1 :
    m9sc_06bbab_odBoxOk 8
      ⟨10417, 10425, 1024, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od8_g0_2 :
    m9sc_06bbab_odBoxOk 8
      ⟨10425, 10433, 1024, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbab_od8_g0_3 :
    m9sc_06bbab_odBoxOk 8
      ⟨10433, 10441, 1024, 38, 12, 1, false⟩ = true := by
  decide +kernel
private def m9sc_06bbab_od8_g0_boxes : List OddFastBox :=
  [⟨10409, 10417, 1024, 38, 12, 1, false⟩, ⟨10417, 10425, 1024, 38, 12, 1, false⟩,
   ⟨10425, 10433, 1024, 38, 12, 1, false⟩, ⟨10433, 10441, 1024, 38, 12, 1, false⟩]
private theorem m9sc_06bbab_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_06bbab_pPos m9sc_06bbab_pNeg m9sc_06bbab_pPosCol m9sc_06bbab_pNegCol
      4135 4136 11016 11018 8000 8 48 1 10441 1024 10409 1024 m9sc_06bbab_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od8_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od8_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_06bbab_od8_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m9sc_06bbab_od8_g0 :
    OnRect 4135 4136 11016 11018 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9sc_06bbab_alpha 48 1 8
        10409 1024 10441 1024) :=
  m9sc_06bbab_gOddSeg 8 10409 1024 (by decide) 10441 1024 (by decide)
    m9sc_06bbab_od8_g0_boxes rfl m9sc_06bbab_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
