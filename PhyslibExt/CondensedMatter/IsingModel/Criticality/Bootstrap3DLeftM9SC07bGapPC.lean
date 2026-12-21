/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC07bCore

/-!
# Tile-level gap boxes for `m9sc_07b` (windows the parent `pcp021` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m9sc_07b_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m9sc_07b_m11 m9sc_07b_m12 m9sc_07b_m22
      m9sc_07b_m11Col m9sc_07b_m12Col m9sc_07b_m22Col
      m9sc_07b_hsI m9sc_07b_hσI m9sc_07b_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1033 1034 2755 2756 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9sc_07b_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9sc_07b_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m9sc_07b_m11 m9sc_07b_m12 m9sc_07b_m22
    m9sc_07b_m11Col m9sc_07b_m12Col m9sc_07b_m22Col
    (by decide) (by decide) (by decide) m9sc_07b_mat_ok
    m9sc_07b_m11Col_ok m9sc_07b_m12Col_ok m9sc_07b_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m9sc_07b_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m9sc_07b_pPos m9sc_07b_pNeg
      m9sc_07b_pPosCol m9sc_07b_pNegCol
      1033 1034 2755 2756 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1033 1034 2755 2756 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9sc_07b_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m9sc_07b_δ0I.Mem s35_scale
      (((2755 + 2756 - (1033 + 1034) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m9sc_07b_hδI.Mem s35_scale
      (((2756 - 2755 + (1034 - 1033) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9sc_07b_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9sc_07b_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m9sc_07b_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m9sc_07b_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9sc_07b_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m9sc_07b_psi_ok
    m9sc_07b_pPosCol_ok m9sc_07b_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m9sc_07b_od0_g0_0 :
    m9sc_07b_odBoxOk 0
      ⟨1808, 1811, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od0_g0_1 :
    m9sc_07b_odBoxOk 0
      ⟨1811, 1814, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od0_g0_2 :
    m9sc_07b_odBoxOk 0
      ⟨1814, 1817, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od0_g0_3 :
    m9sc_07b_odBoxOk 0
      ⟨1817, 1820, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private def m9sc_07b_od0_g0_boxes : List OddFastBox :=
  [⟨1808, 1811, 256, 41, 12, 1, false⟩, ⟨1811, 1814, 256, 41, 12, 1, false⟩,
   ⟨1814, 1817, 256, 41, 12, 1, false⟩, ⟨1817, 1820, 256, 41, 12, 1, false⟩]
private theorem m9sc_07b_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_07b_pPos m9sc_07b_pNeg m9sc_07b_pPosCol m9sc_07b_pNegCol
      1033 1034 2755 2756 2000 0 48 1 1820 256 1808 256 m9sc_07b_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od0_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od0_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od0_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m9sc_07b_od0_g0 :
    OnRect 1033 1034 2755 2756 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9sc_07b_alpha 48 1 0
        1808 256 1820 256) :=
  m9sc_07b_gOddSeg 0 1808 256 (by decide) 1820 256 (by decide)
    m9sc_07b_od0_g0_boxes rfl m9sc_07b_od0_g0_ok

private theorem m9sc_07b_od2_g0_0 :
    m9sc_07b_odBoxOk 2
      ⟨477, 479, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_1 :
    m9sc_07b_odBoxOk 2
      ⟨479, 481, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_2 :
    m9sc_07b_odBoxOk 2
      ⟨481, 483, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_3 :
    m9sc_07b_odBoxOk 2
      ⟨483, 485, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_4 :
    m9sc_07b_odBoxOk 2
      ⟨485, 487, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_5 :
    m9sc_07b_odBoxOk 2
      ⟨487, 488, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_6 :
    m9sc_07b_odBoxOk 2
      ⟨488, 489, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_7 :
    m9sc_07b_odBoxOk 2
      ⟨489, 490, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_8 :
    m9sc_07b_odBoxOk 2
      ⟨490, 491, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_9 :
    m9sc_07b_odBoxOk 2
      ⟨491, 492, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_10 :
    m9sc_07b_odBoxOk 2
      ⟨492, 493, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_11 :
    m9sc_07b_odBoxOk 2
      ⟨493, 494, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_12 :
    m9sc_07b_odBoxOk 2
      ⟨494, 495, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_13 :
    m9sc_07b_odBoxOk 2
      ⟨495, 496, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_14 :
    m9sc_07b_odBoxOk 2
      ⟨496, 497, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_15 :
    m9sc_07b_odBoxOk 2
      ⟨497, 498, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_16 :
    m9sc_07b_odBoxOk 2
      ⟨498, 499, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_17 :
    m9sc_07b_odBoxOk 2
      ⟨998, 999, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_18 :
    m9sc_07b_odBoxOk 2
      ⟨999, 1000, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_19 :
    m9sc_07b_odBoxOk 2
      ⟨1000, 1001, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_20 :
    m9sc_07b_odBoxOk 2
      ⟨1001, 1002, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_21 :
    m9sc_07b_odBoxOk 2
      ⟨1002, 1003, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_22 :
    m9sc_07b_odBoxOk 2
      ⟨1003, 1004, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_23 :
    m9sc_07b_odBoxOk 2
      ⟨1004, 1005, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_24 :
    m9sc_07b_odBoxOk 2
      ⟨1005, 1006, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_25 :
    m9sc_07b_odBoxOk 2
      ⟨1006, 1007, 256, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_26 :
    m9sc_07b_odBoxOk 2
      ⟨1007, 1008, 256, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_27 :
    m9sc_07b_odBoxOk 2
      ⟨1008, 1009, 256, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_28 :
    m9sc_07b_odBoxOk 2
      ⟨1009, 1010, 256, 51, 19, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_29 :
    m9sc_07b_odBoxOk 2
      ⟨2020, 2021, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_30 :
    m9sc_07b_odBoxOk 2
      ⟨2021, 2022, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_31 :
    m9sc_07b_odBoxOk 2
      ⟨2022, 2023, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_32 :
    m9sc_07b_odBoxOk 2
      ⟨2023, 2024, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_33 :
    m9sc_07b_odBoxOk 2
      ⟨2024, 2025, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_34 :
    m9sc_07b_odBoxOk 2
      ⟨2025, 2026, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_35 :
    m9sc_07b_odBoxOk 2
      ⟨2026, 2027, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_36 :
    m9sc_07b_odBoxOk 2
      ⟨2027, 2028, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_37 :
    m9sc_07b_odBoxOk 2
      ⟨2028, 2029, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_38 :
    m9sc_07b_odBoxOk 2
      ⟨2029, 2030, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_39 :
    m9sc_07b_odBoxOk 2
      ⟨2030, 2031, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_40 :
    m9sc_07b_odBoxOk 2
      ⟨2031, 2032, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_41 :
    m9sc_07b_odBoxOk 2
      ⟨2032, 2033, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_42 :
    m9sc_07b_odBoxOk 2
      ⟨2033, 2034, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_43 :
    m9sc_07b_odBoxOk 2
      ⟨2034, 2035, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_44 :
    m9sc_07b_odBoxOk 2
      ⟨2035, 2036, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_45 :
    m9sc_07b_odBoxOk 2
      ⟨2036, 2037, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_46 :
    m9sc_07b_odBoxOk 2
      ⟨2037, 2038, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_47 :
    m9sc_07b_odBoxOk 2
      ⟨2038, 2039, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_48 :
    m9sc_07b_odBoxOk 2
      ⟨2039, 2040, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_49 :
    m9sc_07b_odBoxOk 2
      ⟨1020, 1021, 256, 51, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_50 :
    m9sc_07b_odBoxOk 2
      ⟨1021, 1022, 256, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_51 :
    m9sc_07b_odBoxOk 2
      ⟨1022, 1023, 256, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_52 :
    m9sc_07b_odBoxOk 2
      ⟨1023, 1024, 256, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_53 :
    m9sc_07b_odBoxOk 2
      ⟨1024, 1025, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_54 :
    m9sc_07b_odBoxOk 2
      ⟨1025, 1026, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_55 :
    m9sc_07b_odBoxOk 2
      ⟨1026, 1027, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_56 :
    m9sc_07b_odBoxOk 2
      ⟨1027, 1028, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_57 :
    m9sc_07b_odBoxOk 2
      ⟨1028, 1029, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_58 :
    m9sc_07b_odBoxOk 2
      ⟨1029, 1030, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_59 :
    m9sc_07b_odBoxOk 2
      ⟨1030, 1031, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_60 :
    m9sc_07b_odBoxOk 2
      ⟨1031, 1032, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_61 :
    m9sc_07b_odBoxOk 2
      ⟨1032, 1033, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_62 :
    m9sc_07b_odBoxOk 2
      ⟨1033, 1034, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_63 :
    m9sc_07b_odBoxOk 2
      ⟨1034, 1035, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_64 :
    m9sc_07b_odBoxOk 2
      ⟨1035, 1037, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_65 :
    m9sc_07b_odBoxOk 2
      ⟨1037, 1039, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_66 :
    m9sc_07b_odBoxOk 2
      ⟨1039, 1041, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_67 :
    m9sc_07b_odBoxOk 2
      ⟨1041, 1043, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_68 :
    m9sc_07b_odBoxOk 2
      ⟨1043, 1045, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_69 :
    m9sc_07b_odBoxOk 2
      ⟨1045, 1047, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_70 :
    m9sc_07b_odBoxOk 2
      ⟨1047, 1049, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_71 :
    m9sc_07b_odBoxOk 2
      ⟨1049, 1051, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_72 :
    m9sc_07b_odBoxOk 2
      ⟨1051, 1053, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_73 :
    m9sc_07b_odBoxOk 2
      ⟨1053, 1055, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_74 :
    m9sc_07b_odBoxOk 2
      ⟨1055, 1057, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_75 :
    m9sc_07b_odBoxOk 2
      ⟨1057, 1059, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_76 :
    m9sc_07b_odBoxOk 2
      ⟨1059, 1061, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_77 :
    m9sc_07b_odBoxOk 2
      ⟨1061, 1063, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_78 :
    m9sc_07b_odBoxOk 2
      ⟨1063, 1065, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_79 :
    m9sc_07b_odBoxOk 2
      ⟨1065, 1067, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_80 :
    m9sc_07b_odBoxOk 2
      ⟨1067, 1069, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_81 :
    m9sc_07b_odBoxOk 2
      ⟨1069, 1071, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_82 :
    m9sc_07b_odBoxOk 2
      ⟨1071, 1073, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_83 :
    m9sc_07b_odBoxOk 2
      ⟨1073, 1075, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_84 :
    m9sc_07b_odBoxOk 2
      ⟨1075, 1077, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_85 :
    m9sc_07b_odBoxOk 2
      ⟨1077, 1079, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_86 :
    m9sc_07b_odBoxOk 2
      ⟨1079, 1081, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_87 :
    m9sc_07b_odBoxOk 2
      ⟨1081, 1083, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_88 :
    m9sc_07b_odBoxOk 2
      ⟨1083, 1085, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_89 :
    m9sc_07b_odBoxOk 2
      ⟨1085, 1087, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_90 :
    m9sc_07b_odBoxOk 2
      ⟨1087, 1089, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_91 :
    m9sc_07b_odBoxOk 2
      ⟨1089, 1091, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_92 :
    m9sc_07b_odBoxOk 2
      ⟨1091, 1093, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_93 :
    m9sc_07b_odBoxOk 2
      ⟨1093, 1095, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_94 :
    m9sc_07b_odBoxOk 2
      ⟨1095, 1097, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_95 :
    m9sc_07b_odBoxOk 2
      ⟨1097, 1099, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_96 :
    m9sc_07b_odBoxOk 2
      ⟨1099, 1101, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_97 :
    m9sc_07b_odBoxOk 2
      ⟨1101, 1103, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_98 :
    m9sc_07b_odBoxOk 2
      ⟨1103, 1105, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_99 :
    m9sc_07b_odBoxOk 2
      ⟨1105, 1107, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_100 :
    m9sc_07b_odBoxOk 2
      ⟨1107, 1109, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_101 :
    m9sc_07b_odBoxOk 2
      ⟨1109, 1111, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_102 :
    m9sc_07b_odBoxOk 2
      ⟨1111, 1113, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_103 :
    m9sc_07b_odBoxOk 2
      ⟨1113, 1115, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_104 :
    m9sc_07b_odBoxOk 2
      ⟨1115, 1117, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_105 :
    m9sc_07b_odBoxOk 2
      ⟨1117, 1119, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_106 :
    m9sc_07b_odBoxOk 2
      ⟨1119, 1121, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_107 :
    m9sc_07b_odBoxOk 2
      ⟨1121, 1123, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_108 :
    m9sc_07b_odBoxOk 2
      ⟨1123, 1125, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_109 :
    m9sc_07b_odBoxOk 2
      ⟨1125, 1127, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_110 :
    m9sc_07b_odBoxOk 2
      ⟨1127, 1129, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_111 :
    m9sc_07b_odBoxOk 2
      ⟨1129, 1131, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_112 :
    m9sc_07b_odBoxOk 2
      ⟨1131, 1133, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_113 :
    m9sc_07b_odBoxOk 2
      ⟨1133, 1135, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_114 :
    m9sc_07b_odBoxOk 2
      ⟨1135, 1137, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_115 :
    m9sc_07b_odBoxOk 2
      ⟨1137, 1139, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_116 :
    m9sc_07b_odBoxOk 2
      ⟨1139, 1141, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_117 :
    m9sc_07b_odBoxOk 2
      ⟨1141, 1143, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_118 :
    m9sc_07b_odBoxOk 2
      ⟨1143, 1145, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_119 :
    m9sc_07b_odBoxOk 2
      ⟨1145, 1147, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_120 :
    m9sc_07b_odBoxOk 2
      ⟨1147, 1149, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_121 :
    m9sc_07b_odBoxOk 2
      ⟨1149, 1151, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_122 :
    m9sc_07b_odBoxOk 2
      ⟨1151, 1153, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_123 :
    m9sc_07b_odBoxOk 2
      ⟨1153, 1155, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_124 :
    m9sc_07b_odBoxOk 2
      ⟨1155, 1157, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_125 :
    m9sc_07b_odBoxOk 2
      ⟨1157, 1159, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_126 :
    m9sc_07b_odBoxOk 2
      ⟨1159, 1161, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_127 :
    m9sc_07b_odBoxOk 2
      ⟨1161, 1163, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_128 :
    m9sc_07b_odBoxOk 2
      ⟨1163, 1165, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_129 :
    m9sc_07b_odBoxOk 2
      ⟨1165, 1167, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_130 :
    m9sc_07b_odBoxOk 2
      ⟨1167, 1169, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_131 :
    m9sc_07b_odBoxOk 2
      ⟨1169, 1171, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_132 :
    m9sc_07b_odBoxOk 2
      ⟨1171, 1173, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_133 :
    m9sc_07b_odBoxOk 2
      ⟨1173, 1175, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_134 :
    m9sc_07b_odBoxOk 2
      ⟨1175, 1177, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_135 :
    m9sc_07b_odBoxOk 2
      ⟨1177, 1179, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_136 :
    m9sc_07b_odBoxOk 2
      ⟨1179, 1181, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_137 :
    m9sc_07b_odBoxOk 2
      ⟨1181, 1183, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_138 :
    m9sc_07b_odBoxOk 2
      ⟨1183, 1185, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_139 :
    m9sc_07b_odBoxOk 2
      ⟨1185, 1187, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_140 :
    m9sc_07b_odBoxOk 2
      ⟨1187, 1189, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_141 :
    m9sc_07b_odBoxOk 2
      ⟨1189, 1191, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_142 :
    m9sc_07b_odBoxOk 2
      ⟨1191, 1193, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_143 :
    m9sc_07b_odBoxOk 2
      ⟨1193, 1195, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_144 :
    m9sc_07b_odBoxOk 2
      ⟨1195, 1197, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_145 :
    m9sc_07b_odBoxOk 2
      ⟨1197, 1199, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_146 :
    m9sc_07b_odBoxOk 2
      ⟨1199, 1201, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_147 :
    m9sc_07b_odBoxOk 2
      ⟨1201, 1203, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_148 :
    m9sc_07b_odBoxOk 2
      ⟨1203, 1205, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_149 :
    m9sc_07b_odBoxOk 2
      ⟨1205, 1207, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_150 :
    m9sc_07b_odBoxOk 2
      ⟨1207, 1209, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_151 :
    m9sc_07b_odBoxOk 2
      ⟨1209, 1211, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_152 :
    m9sc_07b_odBoxOk 2
      ⟨1211, 1213, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_153 :
    m9sc_07b_odBoxOk 2
      ⟨1213, 1215, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_154 :
    m9sc_07b_odBoxOk 2
      ⟨1215, 1217, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_155 :
    m9sc_07b_odBoxOk 2
      ⟨1217, 1219, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_156 :
    m9sc_07b_odBoxOk 2
      ⟨1219, 1221, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_157 :
    m9sc_07b_odBoxOk 2
      ⟨1221, 1223, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_158 :
    m9sc_07b_odBoxOk 2
      ⟨1223, 1225, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_159 :
    m9sc_07b_odBoxOk 2
      ⟨1225, 1227, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_160 :
    m9sc_07b_odBoxOk 2
      ⟨1227, 1231, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_161 :
    m9sc_07b_odBoxOk 2
      ⟨1231, 1235, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_162 :
    m9sc_07b_odBoxOk 2
      ⟨1235, 1239, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_163 :
    m9sc_07b_odBoxOk 2
      ⟨1239, 1243, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_164 :
    m9sc_07b_odBoxOk 2
      ⟨1243, 1247, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_165 :
    m9sc_07b_odBoxOk 2
      ⟨1247, 1251, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_166 :
    m9sc_07b_odBoxOk 2
      ⟨1251, 1255, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_167 :
    m9sc_07b_odBoxOk 2
      ⟨1255, 1259, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_168 :
    m9sc_07b_odBoxOk 2
      ⟨1259, 1263, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_169 :
    m9sc_07b_odBoxOk 2
      ⟨1263, 1267, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_170 :
    m9sc_07b_odBoxOk 2
      ⟨1267, 1271, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_171 :
    m9sc_07b_odBoxOk 2
      ⟨1271, 1275, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_172 :
    m9sc_07b_odBoxOk 2
      ⟨1275, 1279, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_173 :
    m9sc_07b_odBoxOk 2
      ⟨1279, 1283, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_174 :
    m9sc_07b_odBoxOk 2
      ⟨1283, 1287, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_175 :
    m9sc_07b_odBoxOk 2
      ⟨1287, 1291, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_176 :
    m9sc_07b_odBoxOk 2
      ⟨1291, 1295, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_177 :
    m9sc_07b_odBoxOk 2
      ⟨2590, 2597, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_g0_178 :
    m9sc_07b_odBoxOk 2
      ⟨2597, 2604, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private def m9sc_07b_od2_g0_boxes_c0 : List OddFastBox :=
  [⟨477, 479, 128, 45, 13, 1, false⟩, ⟨479, 481, 128, 45, 14, 1, false⟩,
   ⟨481, 483, 128, 45, 14, 1, false⟩, ⟨483, 485, 128, 45, 15, 1, false⟩,
   ⟨485, 487, 128, 45, 15, 1, false⟩, ⟨487, 488, 128, 45, 13, 1, false⟩,
   ⟨488, 489, 128, 45, 13, 1, false⟩, ⟨489, 490, 128, 45, 14, 1, false⟩,
   ⟨490, 491, 128, 45, 14, 1, false⟩, ⟨491, 492, 128, 45, 14, 1, false⟩,
   ⟨492, 493, 128, 45, 14, 1, false⟩, ⟨493, 494, 128, 45, 14, 1, false⟩,
   ⟨494, 495, 128, 45, 15, 1, false⟩, ⟨495, 496, 128, 45, 15, 1, false⟩,
   ⟨496, 497, 128, 45, 15, 1, false⟩, ⟨497, 498, 128, 45, 16, 1, false⟩,
   ⟨498, 499, 128, 45, 16, 1, false⟩, ⟨998, 999, 256, 51, 15, 1, false⟩,
   ⟨999, 1000, 256, 51, 15, 1, false⟩, ⟨1000, 1001, 256, 51, 15, 1, false⟩,
   ⟨1001, 1002, 256, 51, 15, 1, false⟩, ⟨1002, 1003, 256, 51, 15, 1, false⟩,
   ⟨1003, 1004, 256, 51, 16, 1, false⟩, ⟨1004, 1005, 256, 51, 16, 1, false⟩,
   ⟨1005, 1006, 256, 51, 16, 1, false⟩, ⟨1006, 1007, 256, 51, 17, 1, false⟩,
   ⟨1007, 1008, 256, 51, 17, 1, false⟩, ⟨1008, 1009, 256, 51, 17, 1, false⟩,
   ⟨1009, 1010, 256, 51, 19, 1, false⟩, ⟨2020, 2021, 512, 51, 17, 1, false⟩,
   ⟨2021, 2022, 512, 51, 17, 1, false⟩, ⟨2022, 2023, 512, 51, 17, 1, false⟩,
   ⟨2023, 2024, 512, 51, 17, 1, false⟩, ⟨2024, 2025, 512, 51, 17, 1, false⟩,
   ⟨2025, 2026, 512, 51, 17, 1, false⟩, ⟨2026, 2027, 512, 51, 17, 1, false⟩,
   ⟨2027, 2028, 512, 51, 17, 1, false⟩, ⟨2028, 2029, 512, 51, 17, 1, false⟩,
   ⟨2029, 2030, 512, 51, 17, 1, false⟩, ⟨2030, 2031, 512, 51, 17, 1, false⟩,
   ⟨2031, 2032, 512, 51, 17, 1, false⟩, ⟨2032, 2033, 512, 51, 17, 1, false⟩,
   ⟨2033, 2034, 512, 51, 17, 1, false⟩, ⟨2034, 2035, 512, 51, 17, 1, false⟩,
   ⟨2035, 2036, 512, 51, 17, 1, false⟩, ⟨2036, 2037, 512, 51, 17, 1, false⟩,
   ⟨2037, 2038, 512, 51, 17, 1, false⟩, ⟨2038, 2039, 512, 51, 17, 1, false⟩,
   ⟨2039, 2040, 512, 51, 17, 1, false⟩, ⟨1020, 1021, 256, 51, 18, 1, false⟩,
   ⟨1021, 1022, 256, 51, 17, 1, false⟩, ⟨1022, 1023, 256, 51, 17, 1, false⟩,
   ⟨1023, 1024, 256, 51, 17, 1, false⟩, ⟨1024, 1025, 256, 50, 16, 1, false⟩,
   ⟨1025, 1026, 256, 50, 16, 1, false⟩, ⟨1026, 1027, 256, 50, 16, 1, false⟩,
   ⟨1027, 1028, 256, 50, 16, 1, false⟩, ⟨1028, 1029, 256, 50, 16, 1, false⟩,
   ⟨1029, 1030, 256, 50, 15, 1, false⟩, ⟨1030, 1031, 256, 50, 15, 1, false⟩]
private def m9sc_07b_od2_g0_boxes_c1 : List OddFastBox :=
  [⟨1031, 1032, 256, 50, 15, 1, false⟩, ⟨1032, 1033, 256, 50, 15, 1, false⟩,
   ⟨1033, 1034, 256, 50, 15, 1, false⟩, ⟨1034, 1035, 256, 50, 15, 1, false⟩,
   ⟨1035, 1037, 256, 44, 17, 1, false⟩, ⟨1037, 1039, 256, 44, 16, 1, false⟩,
   ⟨1039, 1041, 256, 44, 16, 1, false⟩, ⟨1041, 1043, 256, 44, 15, 1, false⟩,
   ⟨1043, 1045, 256, 44, 15, 1, false⟩, ⟨1045, 1047, 256, 44, 15, 1, false⟩,
   ⟨1047, 1049, 256, 44, 15, 1, false⟩, ⟨1049, 1051, 256, 44, 15, 1, false⟩,
   ⟨1051, 1053, 256, 44, 15, 1, false⟩, ⟨1053, 1055, 256, 44, 15, 1, false⟩,
   ⟨1055, 1057, 256, 44, 15, 1, false⟩, ⟨1057, 1059, 256, 44, 14, 1, false⟩,
   ⟨1059, 1061, 256, 44, 14, 1, false⟩, ⟨1061, 1063, 256, 44, 14, 1, false⟩,
   ⟨1063, 1065, 256, 44, 14, 1, false⟩, ⟨1065, 1067, 256, 44, 14, 1, false⟩,
   ⟨1067, 1069, 256, 44, 14, 1, false⟩, ⟨1069, 1071, 256, 44, 14, 1, false⟩,
   ⟨1071, 1073, 256, 44, 14, 1, false⟩, ⟨1073, 1075, 256, 44, 14, 1, false⟩,
   ⟨1075, 1077, 256, 44, 14, 1, false⟩, ⟨1077, 1079, 256, 44, 14, 1, false⟩,
   ⟨1079, 1081, 256, 44, 14, 1, false⟩, ⟨1081, 1083, 256, 44, 14, 1, false⟩,
   ⟨1083, 1085, 256, 44, 14, 1, false⟩, ⟨1085, 1087, 256, 44, 14, 1, false⟩,
   ⟨1087, 1089, 256, 44, 14, 1, false⟩, ⟨1089, 1091, 256, 44, 14, 1, false⟩,
   ⟨1091, 1093, 256, 44, 14, 1, false⟩, ⟨1093, 1095, 256, 44, 14, 1, false⟩,
   ⟨1095, 1097, 256, 44, 14, 1, false⟩, ⟨1097, 1099, 256, 44, 14, 1, false⟩,
   ⟨1099, 1101, 256, 44, 14, 1, false⟩, ⟨1101, 1103, 256, 44, 14, 1, false⟩,
   ⟨1103, 1105, 256, 44, 14, 1, false⟩, ⟨1105, 1107, 256, 44, 14, 1, false⟩,
   ⟨1107, 1109, 256, 44, 14, 1, false⟩, ⟨1109, 1111, 256, 44, 14, 1, false⟩,
   ⟨1111, 1113, 256, 44, 14, 1, false⟩, ⟨1113, 1115, 256, 44, 14, 1, false⟩,
   ⟨1115, 1117, 256, 44, 14, 1, false⟩, ⟨1117, 1119, 256, 44, 14, 1, false⟩,
   ⟨1119, 1121, 256, 44, 14, 1, false⟩, ⟨1121, 1123, 256, 44, 14, 1, false⟩,
   ⟨1123, 1125, 256, 44, 14, 1, false⟩, ⟨1125, 1127, 256, 44, 14, 1, false⟩,
   ⟨1127, 1129, 256, 44, 14, 1, false⟩, ⟨1129, 1131, 256, 44, 14, 1, false⟩,
   ⟨1131, 1133, 256, 44, 14, 1, false⟩, ⟨1133, 1135, 256, 44, 14, 1, false⟩,
   ⟨1135, 1137, 256, 44, 14, 1, false⟩, ⟨1137, 1139, 256, 44, 14, 1, false⟩,
   ⟨1139, 1141, 256, 44, 14, 1, false⟩, ⟨1141, 1143, 256, 44, 14, 1, false⟩,
   ⟨1143, 1145, 256, 44, 14, 1, false⟩, ⟨1145, 1147, 256, 44, 14, 1, false⟩]
private def m9sc_07b_od2_g0_boxes_c2 : List OddFastBox :=
  [⟨1147, 1149, 256, 44, 14, 1, false⟩, ⟨1149, 1151, 256, 44, 14, 1, false⟩,
   ⟨1151, 1153, 256, 44, 14, 1, false⟩, ⟨1153, 1155, 256, 44, 14, 1, false⟩,
   ⟨1155, 1157, 256, 44, 14, 1, false⟩, ⟨1157, 1159, 256, 44, 14, 1, false⟩,
   ⟨1159, 1161, 256, 44, 14, 1, false⟩, ⟨1161, 1163, 256, 44, 14, 1, false⟩,
   ⟨1163, 1165, 256, 44, 14, 1, false⟩, ⟨1165, 1167, 256, 44, 14, 1, false⟩,
   ⟨1167, 1169, 256, 44, 14, 1, false⟩, ⟨1169, 1171, 256, 44, 14, 1, false⟩,
   ⟨1171, 1173, 256, 44, 14, 1, false⟩, ⟨1173, 1175, 256, 44, 14, 1, false⟩,
   ⟨1175, 1177, 256, 44, 14, 1, false⟩, ⟨1177, 1179, 256, 44, 14, 1, false⟩,
   ⟨1179, 1181, 256, 44, 14, 1, false⟩, ⟨1181, 1183, 256, 44, 14, 1, false⟩,
   ⟨1183, 1185, 256, 44, 14, 1, false⟩, ⟨1185, 1187, 256, 44, 14, 1, false⟩,
   ⟨1187, 1189, 256, 44, 14, 1, false⟩, ⟨1189, 1191, 256, 44, 14, 1, false⟩,
   ⟨1191, 1193, 256, 44, 14, 1, false⟩, ⟨1193, 1195, 256, 44, 14, 1, false⟩,
   ⟨1195, 1197, 256, 44, 14, 1, false⟩, ⟨1197, 1199, 256, 44, 14, 1, false⟩,
   ⟨1199, 1201, 256, 44, 14, 1, false⟩, ⟨1201, 1203, 256, 44, 14, 1, false⟩,
   ⟨1203, 1205, 256, 44, 14, 1, false⟩, ⟨1205, 1207, 256, 44, 14, 1, false⟩,
   ⟨1207, 1209, 256, 44, 14, 1, false⟩, ⟨1209, 1211, 256, 44, 14, 1, false⟩,
   ⟨1211, 1213, 256, 44, 13, 1, false⟩, ⟨1213, 1215, 256, 44, 13, 1, false⟩,
   ⟨1215, 1217, 256, 44, 13, 1, false⟩, ⟨1217, 1219, 256, 44, 13, 1, false⟩,
   ⟨1219, 1221, 256, 44, 13, 1, false⟩, ⟨1221, 1223, 256, 44, 13, 1, false⟩,
   ⟨1223, 1225, 256, 44, 13, 1, false⟩, ⟨1225, 1227, 256, 44, 13, 1, false⟩,
   ⟨1227, 1231, 256, 44, 15, 1, false⟩, ⟨1231, 1235, 256, 44, 15, 1, false⟩,
   ⟨1235, 1239, 256, 44, 14, 1, false⟩, ⟨1239, 1243, 256, 44, 14, 1, false⟩,
   ⟨1243, 1247, 256, 44, 14, 1, false⟩, ⟨1247, 1251, 256, 44, 14, 1, false⟩,
   ⟨1251, 1255, 256, 44, 13, 1, false⟩, ⟨1255, 1259, 256, 44, 13, 1, false⟩,
   ⟨1259, 1263, 256, 44, 13, 1, false⟩, ⟨1263, 1267, 256, 44, 13, 1, false⟩,
   ⟨1267, 1271, 256, 44, 13, 1, false⟩, ⟨1271, 1275, 256, 44, 13, 1, false⟩,
   ⟨1275, 1279, 256, 44, 13, 1, false⟩, ⟨1279, 1283, 256, 44, 13, 1, false⟩,
   ⟨1283, 1287, 256, 43, 13, 1, false⟩, ⟨1287, 1291, 256, 43, 12, 1, false⟩,
   ⟨1291, 1295, 256, 43, 12, 1, false⟩, ⟨2590, 2597, 512, 43, 12, 1, false⟩,
   ⟨2597, 2604, 512, 43, 12, 1, false⟩]
private def m9sc_07b_od2_g0_boxes : List OddFastBox :=
  m9sc_07b_od2_g0_boxes_c0 ++ m9sc_07b_od2_g0_boxes_c1 ++ m9sc_07b_od2_g0_boxes_c2
private theorem m9sc_07b_od2_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_07b_pPos m9sc_07b_pNeg m9sc_07b_pPosCol m9sc_07b_pNegCol
      1033 1034 2755 2756 2000 2 48 1 2604 512
      1031 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_07b_pPos m9sc_07b_pNeg m9sc_07b_pPosCol m9sc_07b_pNegCol
      1033 1034 2755 2756 2000 2 48 1 2604 512
      477 128 (m9sc_07b_od2_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_59 <|
  hr
private theorem m9sc_07b_od2_g0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_07b_pPos m9sc_07b_pNeg m9sc_07b_pPosCol m9sc_07b_pNegCol
      1033 1034 2755 2756 2000 2 48 1 2604 512
      1147 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_07b_pPos m9sc_07b_pNeg m9sc_07b_pPosCol m9sc_07b_pNegCol
      1033 1034 2755 2756 2000 2 48 1 2604 512
      1031 256 (m9sc_07b_od2_g0_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_83 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_84 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_85 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_86 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_87 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_88 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_89 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_90 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_91 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_92 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_93 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_94 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_95 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_96 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_97 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_98 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_99 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_100 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_101 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_102 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_103 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_104 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_105 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_106 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_107 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_108 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_109 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_110 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_111 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_112 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_113 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_114 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_115 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_116 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_117 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_118 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_119 <|
  hr
private theorem m9sc_07b_od2_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_07b_pPos m9sc_07b_pNeg m9sc_07b_pPosCol m9sc_07b_pNegCol
      1033 1034 2755 2756 2000 2 48 1 2604 512
      1147 256 m9sc_07b_od2_g0_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_120 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_121 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_122 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_123 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_124 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_125 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_126 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_127 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_128 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_129 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_130 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_131 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_132 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_133 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_134 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_135 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_136 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_137 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_138 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_139 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_140 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_141 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_142 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_143 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_144 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_145 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_146 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_147 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_148 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_149 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_150 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_151 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_152 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_153 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_154 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_155 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_156 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_157 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_158 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_159 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_160 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_161 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_162 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_163 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_164 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_165 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_166 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_167 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_168 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_169 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_170 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_171 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_172 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_173 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_174 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_175 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_176 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_177 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od2_g0_178 <|
  checkOddSegFast_nil (by decide)
private theorem m9sc_07b_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_07b_pPos m9sc_07b_pNeg m9sc_07b_pPosCol m9sc_07b_pNegCol
      1033 1034 2755 2756 2000 2 48 1 2604 512
      477 128 m9sc_07b_od2_g0_boxes = true :=
  m9sc_07b_od2_g0_ok_s0 <|
  m9sc_07b_od2_g0_ok_s1 <|
  m9sc_07b_od2_g0_ok_last

private theorem m9sc_07b_od2_g0 :
    OnRect 1033 1034 2755 2756 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9sc_07b_alpha 48 1 2
        477 128 2604 512) :=
  m9sc_07b_gOddSeg 2 477 128 (by decide) 2604 512 (by decide)
    m9sc_07b_od2_g0_boxes rfl m9sc_07b_od2_g0_ok

private theorem m9sc_07b_od3_g0_0 :
    m9sc_07b_odBoxOk 3
      ⟨256, 257, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private def m9sc_07b_od3_g0_boxes : List OddFastBox :=
  [⟨256, 257, 64, 44, 15, 1, true⟩]
private theorem m9sc_07b_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_07b_pPos m9sc_07b_pNeg m9sc_07b_pPosCol m9sc_07b_pNegCol
      1033 1034 2755 2756 2000 3 48 1 257 64 256 64 m9sc_07b_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m9sc_07b_od3_g0 :
    OnRect 1033 1034 2755 2756 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9sc_07b_alpha 48 1 3
        256 64 257 64) :=
  m9sc_07b_gOddSeg 3 256 64 (by decide) 257 64 (by decide)
    m9sc_07b_od3_g0_boxes rfl m9sc_07b_od3_g0_ok

private theorem m9sc_07b_od3_g1_0 :
    m9sc_07b_odBoxOk 3
      ⟨4505, 4521, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_1 :
    m9sc_07b_odBoxOk 3
      ⟨4521, 4537, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_2 :
    m9sc_07b_odBoxOk 3
      ⟨4537, 4553, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_3 :
    m9sc_07b_odBoxOk 3
      ⟨4553, 4569, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_4 :
    m9sc_07b_odBoxOk 3
      ⟨4569, 4585, 1024, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_5 :
    m9sc_07b_odBoxOk 3
      ⟨4585, 4601, 1024, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_6 :
    m9sc_07b_odBoxOk 3
      ⟨4601, 4609, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_7 :
    m9sc_07b_odBoxOk 3
      ⟨4609, 4617, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_8 :
    m9sc_07b_odBoxOk 3
      ⟨4617, 4625, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_9 :
    m9sc_07b_odBoxOk 3
      ⟨4625, 4633, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_10 :
    m9sc_07b_odBoxOk 3
      ⟨4633, 4637, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_11 :
    m9sc_07b_odBoxOk 3
      ⟨4637, 4641, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_12 :
    m9sc_07b_odBoxOk 3
      ⟨4641, 4645, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_13 :
    m9sc_07b_odBoxOk 3
      ⟨4645, 4649, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_14 :
    m9sc_07b_odBoxOk 3
      ⟨4649, 4653, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_15 :
    m9sc_07b_odBoxOk 3
      ⟨4653, 4657, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_16 :
    m9sc_07b_odBoxOk 3
      ⟨4657, 4661, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_17 :
    m9sc_07b_odBoxOk 3
      ⟨4661, 4665, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_18 :
    m9sc_07b_odBoxOk 3
      ⟨4665, 4669, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_19 :
    m9sc_07b_odBoxOk 3
      ⟨4669, 4673, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_20 :
    m9sc_07b_odBoxOk 3
      ⟨4673, 4677, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_21 :
    m9sc_07b_odBoxOk 3
      ⟨4677, 4681, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_22 :
    m9sc_07b_odBoxOk 3
      ⟨4681, 4685, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_23 :
    m9sc_07b_odBoxOk 3
      ⟨4685, 4689, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_24 :
    m9sc_07b_odBoxOk 3
      ⟨4689, 4693, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_25 :
    m9sc_07b_odBoxOk 3
      ⟨4693, 4697, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_26 :
    m9sc_07b_odBoxOk 3
      ⟨4697, 4701, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_27 :
    m9sc_07b_odBoxOk 3
      ⟨4701, 4705, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_28 :
    m9sc_07b_odBoxOk 3
      ⟨4705, 4709, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_29 :
    m9sc_07b_odBoxOk 3
      ⟨4709, 4713, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_30 :
    m9sc_07b_odBoxOk 3
      ⟨4713, 4717, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_31 :
    m9sc_07b_odBoxOk 3
      ⟨4717, 4721, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_32 :
    m9sc_07b_odBoxOk 3
      ⟨4721, 4725, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_33 :
    m9sc_07b_odBoxOk 3
      ⟨4725, 4729, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_34 :
    m9sc_07b_odBoxOk 3
      ⟨4729, 4733, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_35 :
    m9sc_07b_odBoxOk 3
      ⟨4733, 4737, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_36 :
    m9sc_07b_odBoxOk 3
      ⟨4737, 4741, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_37 :
    m9sc_07b_odBoxOk 3
      ⟨4741, 4745, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_38 :
    m9sc_07b_odBoxOk 3
      ⟨4745, 4749, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_39 :
    m9sc_07b_odBoxOk 3
      ⟨4749, 4753, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_40 :
    m9sc_07b_odBoxOk 3
      ⟨4753, 4757, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_41 :
    m9sc_07b_odBoxOk 3
      ⟨4757, 4761, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_42 :
    m9sc_07b_odBoxOk 3
      ⟨4761, 4765, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_43 :
    m9sc_07b_odBoxOk 3
      ⟨4765, 4773, 1024, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_44 :
    m9sc_07b_odBoxOk 3
      ⟨4773, 4781, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_45 :
    m9sc_07b_odBoxOk 3
      ⟨4781, 4789, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_46 :
    m9sc_07b_odBoxOk 3
      ⟨4789, 4797, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_47 :
    m9sc_07b_odBoxOk 3
      ⟨4797, 4805, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_48 :
    m9sc_07b_odBoxOk 3
      ⟨4805, 4813, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_49 :
    m9sc_07b_odBoxOk 3
      ⟨4813, 4821, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_50 :
    m9sc_07b_odBoxOk 3
      ⟨4821, 4829, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_51 :
    m9sc_07b_odBoxOk 3
      ⟨4829, 4837, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_52 :
    m9sc_07b_odBoxOk 3
      ⟨4837, 4845, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_53 :
    m9sc_07b_odBoxOk 3
      ⟨4845, 4853, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_54 :
    m9sc_07b_odBoxOk 3
      ⟨4853, 4861, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_55 :
    m9sc_07b_odBoxOk 3
      ⟨4861, 4869, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_56 :
    m9sc_07b_odBoxOk 3
      ⟨4869, 4877, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_57 :
    m9sc_07b_odBoxOk 3
      ⟨4877, 4885, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_58 :
    m9sc_07b_odBoxOk 3
      ⟨4885, 4893, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_59 :
    m9sc_07b_odBoxOk 3
      ⟨4893, 4901, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_60 :
    m9sc_07b_odBoxOk 3
      ⟨4901, 4909, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_61 :
    m9sc_07b_odBoxOk 3
      ⟨4909, 4917, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_62 :
    m9sc_07b_odBoxOk 3
      ⟨4917, 4925, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_63 :
    m9sc_07b_odBoxOk 3
      ⟨4925, 4941, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_64 :
    m9sc_07b_odBoxOk 3
      ⟨4941, 4957, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_65 :
    m9sc_07b_odBoxOk 3
      ⟨4957, 4973, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_66 :
    m9sc_07b_odBoxOk 3
      ⟨4973, 4989, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_67 :
    m9sc_07b_odBoxOk 3
      ⟨4989, 5005, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_68 :
    m9sc_07b_odBoxOk 3
      ⟨5005, 5021, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_69 :
    m9sc_07b_odBoxOk 3
      ⟨5021, 5037, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_70 :
    m9sc_07b_odBoxOk 3
      ⟨5037, 5053, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_71 :
    m9sc_07b_odBoxOk 3
      ⟨5053, 5069, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_72 :
    m9sc_07b_odBoxOk 3
      ⟨5069, 5085, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_73 :
    m9sc_07b_odBoxOk 3
      ⟨5085, 5101, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_74 :
    m9sc_07b_odBoxOk 3
      ⟨5101, 5117, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_75 :
    m9sc_07b_odBoxOk 3
      ⟨5117, 5133, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_76 :
    m9sc_07b_odBoxOk 3
      ⟨5133, 5149, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_77 :
    m9sc_07b_odBoxOk 3
      ⟨5149, 5165, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_78 :
    m9sc_07b_odBoxOk 3
      ⟨5165, 5181, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_79 :
    m9sc_07b_odBoxOk 3
      ⟨5181, 5197, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_80 :
    m9sc_07b_odBoxOk 3
      ⟨5197, 5213, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_81 :
    m9sc_07b_odBoxOk 3
      ⟨5213, 5229, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_82 :
    m9sc_07b_odBoxOk 3
      ⟨5229, 5245, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_83 :
    m9sc_07b_odBoxOk 3
      ⟨5245, 5259, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od3_g1_84 :
    m9sc_07b_odBoxOk 3
      ⟨5259, 5273, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private def m9sc_07b_od3_g1_boxes_c0 : List OddFastBox :=
  [⟨4505, 4521, 1024, 44, 13, 1, true⟩, ⟨4521, 4537, 1024, 44, 14, 1, true⟩,
   ⟨4537, 4553, 1024, 44, 14, 1, true⟩, ⟨4553, 4569, 1024, 44, 14, 1, true⟩,
   ⟨4569, 4585, 1024, 44, 15, 1, true⟩, ⟨4585, 4601, 1024, 44, 16, 1, true⟩,
   ⟨4601, 4609, 1024, 44, 14, 1, true⟩, ⟨4609, 4617, 1024, 44, 15, 1, false⟩,
   ⟨4617, 4625, 1024, 44, 16, 1, false⟩, ⟨4625, 4633, 1024, 44, 16, 1, false⟩,
   ⟨4633, 4637, 1024, 50, 14, 1, false⟩, ⟨4637, 4641, 1024, 50, 14, 1, false⟩,
   ⟨4641, 4645, 1024, 50, 14, 1, false⟩, ⟨4645, 4649, 1024, 50, 14, 1, false⟩,
   ⟨4649, 4653, 1024, 50, 15, 1, false⟩, ⟨4653, 4657, 1024, 50, 15, 1, false⟩,
   ⟨4657, 4661, 1024, 50, 15, 1, false⟩, ⟨4661, 4665, 1024, 50, 15, 1, false⟩,
   ⟨4665, 4669, 1024, 50, 15, 1, false⟩, ⟨4669, 4673, 1024, 50, 15, 1, false⟩,
   ⟨4673, 4677, 1024, 50, 15, 1, false⟩, ⟨4677, 4681, 1024, 50, 15, 1, false⟩,
   ⟨4681, 4685, 1024, 50, 16, 1, false⟩, ⟨4685, 4689, 1024, 50, 16, 1, false⟩,
   ⟨4689, 4693, 1024, 50, 16, 1, false⟩, ⟨4693, 4697, 1024, 50, 16, 1, false⟩,
   ⟨4697, 4701, 1024, 50, 16, 1, false⟩, ⟨4701, 4705, 1024, 50, 16, 1, false⟩,
   ⟨4705, 4709, 1024, 50, 16, 1, false⟩, ⟨4709, 4713, 1024, 50, 16, 1, false⟩,
   ⟨4713, 4717, 1024, 50, 16, 1, false⟩, ⟨4717, 4721, 1024, 50, 16, 1, false⟩,
   ⟨4721, 4725, 1024, 50, 16, 1, false⟩, ⟨4725, 4729, 1024, 50, 16, 1, false⟩,
   ⟨4729, 4733, 1024, 50, 15, 1, false⟩, ⟨4733, 4737, 1024, 50, 15, 1, false⟩,
   ⟨4737, 4741, 1024, 50, 15, 1, false⟩, ⟨4741, 4745, 1024, 50, 15, 1, false⟩,
   ⟨4745, 4749, 1024, 50, 15, 1, false⟩, ⟨4749, 4753, 1024, 50, 15, 1, false⟩,
   ⟨4753, 4757, 1024, 50, 15, 1, false⟩, ⟨4757, 4761, 1024, 50, 15, 1, false⟩,
   ⟨4761, 4765, 1024, 50, 14, 1, false⟩, ⟨4765, 4773, 1024, 44, 17, 1, false⟩,
   ⟨4773, 4781, 1024, 44, 16, 1, false⟩, ⟨4781, 4789, 1024, 44, 15, 1, false⟩,
   ⟨4789, 4797, 1024, 44, 15, 1, false⟩, ⟨4797, 4805, 1024, 44, 15, 1, false⟩,
   ⟨4805, 4813, 1024, 44, 14, 1, false⟩, ⟨4813, 4821, 1024, 44, 14, 1, false⟩,
   ⟨4821, 4829, 1024, 44, 14, 1, false⟩, ⟨4829, 4837, 1024, 44, 14, 1, false⟩,
   ⟨4837, 4845, 1024, 44, 14, 1, false⟩, ⟨4845, 4853, 1024, 44, 14, 1, false⟩,
   ⟨4853, 4861, 1024, 44, 14, 1, false⟩, ⟨4861, 4869, 1024, 44, 14, 1, false⟩,
   ⟨4869, 4877, 1024, 44, 14, 1, false⟩, ⟨4877, 4885, 1024, 44, 13, 1, false⟩,
   ⟨4885, 4893, 1024, 44, 13, 1, false⟩, ⟨4893, 4901, 1024, 44, 13, 1, false⟩]
private def m9sc_07b_od3_g1_boxes_c1 : List OddFastBox :=
  [⟨4901, 4909, 1024, 44, 13, 1, false⟩, ⟨4909, 4917, 1024, 44, 13, 1, false⟩,
   ⟨4917, 4925, 1024, 44, 13, 1, false⟩, ⟨4925, 4941, 1024, 44, 15, 1, false⟩,
   ⟨4941, 4957, 1024, 44, 15, 1, false⟩, ⟨4957, 4973, 1024, 44, 14, 1, false⟩,
   ⟨4973, 4989, 1024, 44, 14, 1, false⟩, ⟨4989, 5005, 1024, 44, 14, 1, false⟩,
   ⟨5005, 5021, 1024, 44, 14, 1, false⟩, ⟨5021, 5037, 1024, 44, 14, 1, false⟩,
   ⟨5037, 5053, 1024, 44, 14, 1, false⟩, ⟨5053, 5069, 1024, 44, 13, 1, false⟩,
   ⟨5069, 5085, 1024, 44, 13, 1, false⟩, ⟨5085, 5101, 1024, 44, 13, 1, false⟩,
   ⟨5101, 5117, 1024, 44, 13, 1, false⟩, ⟨5117, 5133, 1024, 44, 13, 1, false⟩,
   ⟨5133, 5149, 1024, 43, 13, 1, false⟩, ⟨5149, 5165, 1024, 43, 13, 1, false⟩,
   ⟨5165, 5181, 1024, 43, 13, 1, false⟩, ⟨5181, 5197, 1024, 43, 13, 1, false⟩,
   ⟨5197, 5213, 1024, 43, 13, 1, false⟩, ⟨5213, 5229, 1024, 43, 13, 1, false⟩,
   ⟨5229, 5245, 1024, 43, 13, 1, false⟩, ⟨5245, 5259, 1024, 43, 12, 1, false⟩,
   ⟨5259, 5273, 1024, 43, 12, 1, false⟩]
private def m9sc_07b_od3_g1_boxes : List OddFastBox :=
  m9sc_07b_od3_g1_boxes_c0 ++ m9sc_07b_od3_g1_boxes_c1
private theorem m9sc_07b_od3_g1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_07b_pPos m9sc_07b_pNeg m9sc_07b_pPosCol m9sc_07b_pNegCol
      1033 1034 2755 2756 2000 3 48 1 5273 1024
      4901 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_07b_pPos m9sc_07b_pNeg m9sc_07b_pPosCol m9sc_07b_pNegCol
      1033 1034 2755 2756 2000 3 48 1 5273 1024
      4505 1024 (m9sc_07b_od3_g1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_55 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_56 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_57 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_58 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_59 <|
  hr
private theorem m9sc_07b_od3_g1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_07b_pPos m9sc_07b_pNeg m9sc_07b_pPosCol m9sc_07b_pNegCol
      1033 1034 2755 2756 2000 3 48 1 5273 1024
      4901 1024 m9sc_07b_od3_g1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_60 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_61 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_62 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_63 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_64 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_65 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_66 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_67 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_68 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_69 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_70 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_71 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_72 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_73 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_74 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_75 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_76 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_77 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_78 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_79 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_80 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_81 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_82 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_83 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od3_g1_84 <|
  checkOddSegFast_nil (by decide)
private theorem m9sc_07b_od3_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_07b_pPos m9sc_07b_pNeg m9sc_07b_pPosCol m9sc_07b_pNegCol
      1033 1034 2755 2756 2000 3 48 1 5273 1024
      4505 1024 m9sc_07b_od3_g1_boxes = true :=
  m9sc_07b_od3_g1_ok_s0 <|
  m9sc_07b_od3_g1_ok_last

private theorem m9sc_07b_od3_g1 :
    OnRect 1033 1034 2755 2756 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9sc_07b_alpha 48 1 3
        4505 1024 5273 1024) :=
  m9sc_07b_gOddSeg 3 4505 1024 (by decide) 5273 1024 (by decide)
    m9sc_07b_od3_g1_boxes rfl m9sc_07b_od3_g1_ok

private theorem m9sc_07b_od4_g0_0 :
    m9sc_07b_odBoxOk 4
      ⟨6211, 6223, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od4_g0_1 :
    m9sc_07b_odBoxOk 4
      ⟨6223, 6235, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od4_g0_2 :
    m9sc_07b_odBoxOk 4
      ⟨6235, 6241, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od4_g0_3 :
    m9sc_07b_odBoxOk 4
      ⟨6241, 6247, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od4_g0_4 :
    m9sc_07b_odBoxOk 4
      ⟨6247, 6253, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od4_g0_5 :
    m9sc_07b_odBoxOk 4
      ⟨6253, 6256, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od4_g0_6 :
    m9sc_07b_odBoxOk 4
      ⟨6256, 6259, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od4_g0_7 :
    m9sc_07b_odBoxOk 4
      ⟨6259, 6262, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od4_g0_8 :
    m9sc_07b_odBoxOk 4
      ⟨6262, 6265, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od4_g0_9 :
    m9sc_07b_odBoxOk 4
      ⟨6265, 6271, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od4_g0_10 :
    m9sc_07b_odBoxOk 4
      ⟨6271, 6277, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od4_g0_11 :
    m9sc_07b_odBoxOk 4
      ⟨6277, 6283, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od4_g0_12 :
    m9sc_07b_odBoxOk 4
      ⟨6283, 6295, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od4_g0_13 :
    m9sc_07b_odBoxOk 4
      ⟨6295, 6307, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private def m9sc_07b_od4_g0_boxes : List OddFastBox :=
  [⟨6211, 6223, 1024, 42, 13, 1, false⟩, ⟨6223, 6235, 1024, 42, 15, 1, false⟩,
   ⟨6235, 6241, 1024, 48, 13, 1, false⟩, ⟨6241, 6247, 1024, 48, 14, 1, false⟩,
   ⟨6247, 6253, 1024, 48, 16, 1, false⟩, ⟨6253, 6256, 1024, 48, 15, 1, false⟩,
   ⟨6256, 6259, 1024, 48, 15, 1, false⟩, ⟨6259, 6262, 1024, 48, 15, 1, false⟩,
   ⟨6262, 6265, 1024, 48, 15, 1, false⟩, ⟨6265, 6271, 1024, 48, 16, 1, false⟩,
   ⟨6271, 6277, 1024, 48, 14, 1, false⟩, ⟨6277, 6283, 1024, 48, 13, 1, false⟩,
   ⟨6283, 6295, 1024, 42, 15, 1, false⟩, ⟨6295, 6307, 1024, 42, 13, 1, false⟩]
private theorem m9sc_07b_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_07b_pPos m9sc_07b_pNeg m9sc_07b_pPosCol m9sc_07b_pNegCol
      1033 1034 2755 2756 2000 4 48 1 6307 1024 6211 1024 m9sc_07b_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od4_g0_13 <|
  checkOddSegFast_nil (by decide)

private theorem m9sc_07b_od4_g0 :
    OnRect 1033 1034 2755 2756 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9sc_07b_alpha 48 1 4
        6211 1024 6307 1024) :=
  m9sc_07b_gOddSeg 4 6211 1024 (by decide) 6307 1024 (by decide)
    m9sc_07b_od4_g0_boxes rfl m9sc_07b_od4_g0_ok

private theorem m9sc_07b_od5_g0_0 :
    m9sc_07b_odBoxOk 5
      ⟨6481, 6497, 1024, 42, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od5_g0_1 :
    m9sc_07b_odBoxOk 5
      ⟨6497, 6505, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od5_g0_2 :
    m9sc_07b_odBoxOk 5
      ⟨6505, 6513, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od5_g0_3 :
    m9sc_07b_odBoxOk 5
      ⟨6513, 6521, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od5_g0_4 :
    m9sc_07b_odBoxOk 5
      ⟨6521, 6529, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od5_g0_5 :
    m9sc_07b_odBoxOk 5
      ⟨6529, 6537, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od5_g0_6 :
    m9sc_07b_odBoxOk 5
      ⟨6537, 6545, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od5_g0_7 :
    m9sc_07b_odBoxOk 5
      ⟨6545, 6553, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od5_g0_8 :
    m9sc_07b_odBoxOk 5
      ⟨6553, 6561, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od5_g0_9 :
    m9sc_07b_odBoxOk 5
      ⟨6561, 6569, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od5_g0_10 :
    m9sc_07b_odBoxOk 5
      ⟨6569, 6577, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od5_g0_11 :
    m9sc_07b_odBoxOk 5
      ⟨6577, 6593, 1024, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od5_g0_12 :
    m9sc_07b_odBoxOk 5
      ⟨6593, 6609, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private def m9sc_07b_od5_g0_boxes : List OddFastBox :=
  [⟨6481, 6497, 1024, 42, 16, 4, true⟩, ⟨6497, 6505, 1024, 42, 13, 1, true⟩,
   ⟨6505, 6513, 1024, 42, 14, 1, true⟩, ⟨6513, 6521, 1024, 42, 14, 1, true⟩,
   ⟨6521, 6529, 1024, 42, 14, 1, true⟩, ⟨6529, 6537, 1024, 42, 14, 1, true⟩,
   ⟨6537, 6545, 1024, 42, 14, 1, true⟩, ⟨6545, 6553, 1024, 42, 14, 1, true⟩,
   ⟨6553, 6561, 1024, 42, 14, 1, true⟩, ⟨6561, 6569, 1024, 42, 13, 1, true⟩,
   ⟨6569, 6577, 1024, 42, 13, 1, true⟩, ⟨6577, 6593, 1024, 42, 15, 1, true⟩,
   ⟨6593, 6609, 1024, 42, 14, 1, true⟩]
private theorem m9sc_07b_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_07b_pPos m9sc_07b_pNeg m9sc_07b_pPosCol m9sc_07b_pNegCol
      1033 1034 2755 2756 2000 5 48 1 6609 1024 6481 1024 m9sc_07b_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od5_g0_12 <|
  checkOddSegFast_nil (by decide)

private theorem m9sc_07b_od5_g0 :
    OnRect 1033 1034 2755 2756 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9sc_07b_alpha 48 1 5
        6481 1024 6609 1024) :=
  m9sc_07b_gOddSeg 5 6481 1024 (by decide) 6609 1024 (by decide)
    m9sc_07b_od5_g0_boxes rfl m9sc_07b_od5_g0_ok

private theorem m9sc_07b_od5_g1_0 :
    m9sc_07b_odBoxOk 5
      ⟨7073, 7083, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od5_g1_1 :
    m9sc_07b_odBoxOk 5
      ⟨7083, 7093, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od5_g1_2 :
    m9sc_07b_odBoxOk 5
      ⟨7093, 7103, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od5_g1_3 :
    m9sc_07b_odBoxOk 5
      ⟨7103, 7113, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od5_g1_4 :
    m9sc_07b_odBoxOk 5
      ⟨7113, 7123, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od5_g1_5 :
    m9sc_07b_odBoxOk 5
      ⟨7123, 7133, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od5_g1_6 :
    m9sc_07b_odBoxOk 5
      ⟨7133, 7143, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od5_g1_7 :
    m9sc_07b_odBoxOk 5
      ⟨7143, 7153, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od5_g1_8 :
    m9sc_07b_odBoxOk 5
      ⟨7153, 7163, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od5_g1_9 :
    m9sc_07b_odBoxOk 5
      ⟨7163, 7173, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od5_g1_10 :
    m9sc_07b_odBoxOk 5
      ⟨7173, 7183, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od5_g1_11 :
    m9sc_07b_odBoxOk 5
      ⟨7183, 7193, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od5_g1_12 :
    m9sc_07b_odBoxOk 5
      ⟨7193, 7203, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od5_g1_13 :
    m9sc_07b_odBoxOk 5
      ⟨7203, 7213, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od5_g1_14 :
    m9sc_07b_odBoxOk 5
      ⟨7213, 7223, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od5_g1_15 :
    m9sc_07b_odBoxOk 5
      ⟨7223, 7233, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private def m9sc_07b_od5_g1_boxes : List OddFastBox :=
  [⟨7073, 7083, 1024, 42, 12, 1, false⟩, ⟨7083, 7093, 1024, 42, 12, 1, false⟩,
   ⟨7093, 7103, 1024, 42, 13, 1, false⟩, ⟨7103, 7113, 1024, 42, 13, 1, false⟩,
   ⟨7113, 7123, 1024, 42, 13, 1, false⟩, ⟨7123, 7133, 1024, 42, 13, 1, false⟩,
   ⟨7133, 7143, 1024, 42, 14, 1, false⟩, ⟨7143, 7153, 1024, 42, 14, 1, false⟩,
   ⟨7153, 7163, 1024, 42, 14, 1, false⟩, ⟨7163, 7173, 1024, 42, 14, 1, false⟩,
   ⟨7173, 7183, 1024, 41, 13, 1, false⟩, ⟨7183, 7193, 1024, 41, 13, 1, false⟩,
   ⟨7193, 7203, 1024, 41, 13, 1, false⟩, ⟨7203, 7213, 1024, 41, 12, 1, false⟩,
   ⟨7213, 7223, 1024, 41, 12, 1, false⟩, ⟨7223, 7233, 1024, 41, 12, 1, false⟩]
private theorem m9sc_07b_od5_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_07b_pPos m9sc_07b_pNeg m9sc_07b_pPosCol m9sc_07b_pNegCol
      1033 1034 2755 2756 2000 5 48 1 7233 1024 7073 1024 m9sc_07b_od5_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od5_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od5_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od5_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od5_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od5_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od5_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od5_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od5_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od5_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od5_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od5_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od5_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od5_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od5_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od5_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od5_g1_15 <|
  checkOddSegFast_nil (by decide)

private theorem m9sc_07b_od5_g1 :
    OnRect 1033 1034 2755 2756 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9sc_07b_alpha 48 1 5
        7073 1024 7233 1024) :=
  m9sc_07b_gOddSeg 5 7073 1024 (by decide) 7233 1024 (by decide)
    m9sc_07b_od5_g1_boxes rfl m9sc_07b_od5_g1_ok

private theorem m9sc_07b_od6_g0_0 :
    m9sc_07b_odBoxOk 6
      ⟨7923, 7931, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od6_g0_1 :
    m9sc_07b_odBoxOk 6
      ⟨7931, 7939, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od6_g0_2 :
    m9sc_07b_odBoxOk 6
      ⟨7939, 7947, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od6_g0_3 :
    m9sc_07b_odBoxOk 6
      ⟨7947, 7955, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od6_g0_4 :
    m9sc_07b_odBoxOk 6
      ⟨7955, 7963, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od6_g0_5 :
    m9sc_07b_odBoxOk 6
      ⟨7963, 7971, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od6_g0_6 :
    m9sc_07b_odBoxOk 6
      ⟨7971, 7979, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od6_g0_7 :
    m9sc_07b_odBoxOk 6
      ⟨7979, 7987, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private def m9sc_07b_od6_g0_boxes : List OddFastBox :=
  [⟨7923, 7931, 1024, 41, 12, 1, false⟩, ⟨7931, 7939, 1024, 41, 13, 1, false⟩,
   ⟨7939, 7947, 1024, 41, 13, 1, false⟩, ⟨7947, 7955, 1024, 41, 13, 1, false⟩,
   ⟨7955, 7963, 1024, 41, 13, 1, false⟩, ⟨7963, 7971, 1024, 41, 13, 1, false⟩,
   ⟨7971, 7979, 1024, 41, 12, 1, false⟩, ⟨7979, 7987, 1024, 41, 12, 1, false⟩]
private theorem m9sc_07b_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_07b_pPos m9sc_07b_pNeg m9sc_07b_pPosCol m9sc_07b_pNegCol
      1033 1034 2755 2756 2000 6 48 1 7987 1024 7923 1024 m9sc_07b_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od6_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od6_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9sc_07b_od6_g0 :
    OnRect 1033 1034 2755 2756 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9sc_07b_alpha 48 1 6
        7923 1024 7987 1024) :=
  m9sc_07b_gOddSeg 6 7923 1024 (by decide) 7987 1024 (by decide)
    m9sc_07b_od6_g0_boxes rfl m9sc_07b_od6_g0_ok

private theorem m9sc_07b_od7_g0_0 :
    m9sc_07b_odBoxOk 7
      ⟨9045, 9061, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private def m9sc_07b_od7_g0_boxes : List OddFastBox :=
  [⟨9045, 9061, 1024, 40, 12, 1, false⟩]
private theorem m9sc_07b_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_07b_pPos m9sc_07b_pNeg m9sc_07b_pPosCol m9sc_07b_pNegCol
      1033 1034 2755 2756 2000 7 48 1 9061 1024 9045 1024 m9sc_07b_od7_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od7_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m9sc_07b_od7_g0 :
    OnRect 1033 1034 2755 2756 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9sc_07b_alpha 48 1 7
        9045 1024 9061 1024) :=
  m9sc_07b_gOddSeg 7 9045 1024 (by decide) 9061 1024 (by decide)
    m9sc_07b_od7_g0_boxes rfl m9sc_07b_od7_g0_ok

private theorem m9sc_07b_od8_g0_0 :
    m9sc_07b_odBoxOk 8
      ⟨10409, 10425, 1024, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od8_g0_1 :
    m9sc_07b_odBoxOk 8
      ⟨10425, 10441, 1024, 38, 12, 1, false⟩ = true := by
  decide +kernel
private def m9sc_07b_od8_g0_boxes : List OddFastBox :=
  [⟨10409, 10425, 1024, 38, 12, 1, false⟩, ⟨10425, 10441, 1024, 38, 12, 1, false⟩]
private theorem m9sc_07b_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9sc_07b_pPos m9sc_07b_pNeg m9sc_07b_pPosCol m9sc_07b_pNegCol
      1033 1034 2755 2756 2000 8 48 1 10441 1024 10409 1024 m9sc_07b_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9sc_07b_od8_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m9sc_07b_od8_g0 :
    OnRect 1033 1034 2755 2756 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9sc_07b_alpha 48 1 8
        10409 1024 10441 1024) :=
  m9sc_07b_gOddSeg 8 10409 1024 (by decide) 10441 1024 (by decide)
    m9sc_07b_od8_g0_boxes rfl m9sc_07b_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
