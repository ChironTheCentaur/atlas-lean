/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiA00bbCore

/-!
# Tile-level gap boxes for `m7bbha_00bb` (windows the parent `pcp087` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7bbha_00bb_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7bbha_00bb_m11 m7bbha_00bb_m12 m7bbha_00bb_m22
      m7bbha_00bb_m11Col m7bbha_00bb_m12Col m7bbha_00bb_m22Col
      m7bbha_00bb_hsI m7bbha_00bb_hσI m7bbha_00bb_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4102 4108 10875 10890 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7bbha_00bb_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7bbha_00bb_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7bbha_00bb_m11 m7bbha_00bb_m12 m7bbha_00bb_m22
    m7bbha_00bb_m11Col m7bbha_00bb_m12Col m7bbha_00bb_m22Col
    (by decide) (by decide) (by decide) m7bbha_00bb_mat_ok
    m7bbha_00bb_m11Col_ok m7bbha_00bb_m12Col_ok m7bbha_00bb_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7bbha_00bb_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7bbha_00bb_pPos m7bbha_00bb_pNeg
      m7bbha_00bb_pPosCol m7bbha_00bb_pNegCol
      4102 4108 10875 10890 8000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4102 4108 10875 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bbha_00bb_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7bbha_00bb_δ0I.Mem s35_scale
      (((10875 + 10890 - (4102 + 4108) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7bbha_00bb_hδI.Mem s35_scale
      (((10890 - 10875 + (4108 - 4102) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7bbha_00bb_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7bbha_00bb_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7bbha_00bb_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7bbha_00bb_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7bbha_00bb_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7bbha_00bb_psi_ok
    m7bbha_00bb_pPosCol_ok m7bbha_00bb_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7bbha_00bb_od2_g0_0 :
    m7bbha_00bb_odBoxOk 2
      ⟨915, 919, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_1 :
    m7bbha_00bb_odBoxOk 2
      ⟨919, 923, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_2 :
    m7bbha_00bb_odBoxOk 2
      ⟨923, 927, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_3 :
    m7bbha_00bb_odBoxOk 2
      ⟨927, 931, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_4 :
    m7bbha_00bb_odBoxOk 2
      ⟨931, 935, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_5 :
    m7bbha_00bb_odBoxOk 2
      ⟨935, 939, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_6 :
    m7bbha_00bb_odBoxOk 2
      ⟨939, 943, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_7 :
    m7bbha_00bb_odBoxOk 2
      ⟨943, 947, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_8 :
    m7bbha_00bb_odBoxOk 2
      ⟨947, 951, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_9 :
    m7bbha_00bb_odBoxOk 2
      ⟨951, 955, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_10 :
    m7bbha_00bb_odBoxOk 2
      ⟨955, 959, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_11 :
    m7bbha_00bb_odBoxOk 2
      ⟨959, 963, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_12 :
    m7bbha_00bb_odBoxOk 2
      ⟨963, 967, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_13 :
    m7bbha_00bb_odBoxOk 2
      ⟨967, 971, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_14 :
    m7bbha_00bb_odBoxOk 2
      ⟨971, 975, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_15 :
    m7bbha_00bb_odBoxOk 2
      ⟨975, 979, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_16 :
    m7bbha_00bb_odBoxOk 2
      ⟨979, 983, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_17 :
    m7bbha_00bb_odBoxOk 2
      ⟨983, 987, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_18 :
    m7bbha_00bb_odBoxOk 2
      ⟨987, 991, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_19 :
    m7bbha_00bb_odBoxOk 2
      ⟨991, 995, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_20 :
    m7bbha_00bb_odBoxOk 2
      ⟨995, 999, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_21 :
    m7bbha_00bb_odBoxOk 2
      ⟨999, 1003, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_22 :
    m7bbha_00bb_odBoxOk 2
      ⟨1003, 1007, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_23 :
    m7bbha_00bb_odBoxOk 2
      ⟨1007, 1011, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_24 :
    m7bbha_00bb_odBoxOk 2
      ⟨1011, 1015, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_25 :
    m7bbha_00bb_odBoxOk 2
      ⟨1015, 1019, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_26 :
    m7bbha_00bb_odBoxOk 2
      ⟨1019, 1023, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_27 :
    m7bbha_00bb_odBoxOk 2
      ⟨1023, 1027, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_28 :
    m7bbha_00bb_odBoxOk 2
      ⟨1027, 1031, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_29 :
    m7bbha_00bb_odBoxOk 2
      ⟨1031, 1035, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_30 :
    m7bbha_00bb_odBoxOk 2
      ⟨1035, 1039, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_31 :
    m7bbha_00bb_odBoxOk 2
      ⟨1039, 1043, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_32 :
    m7bbha_00bb_odBoxOk 2
      ⟨1043, 1047, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_33 :
    m7bbha_00bb_odBoxOk 2
      ⟨1047, 1051, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_34 :
    m7bbha_00bb_odBoxOk 2
      ⟨1051, 1055, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_35 :
    m7bbha_00bb_odBoxOk 2
      ⟨1055, 1059, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_36 :
    m7bbha_00bb_odBoxOk 2
      ⟨1059, 1063, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_37 :
    m7bbha_00bb_odBoxOk 2
      ⟨1063, 1067, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_38 :
    m7bbha_00bb_odBoxOk 2
      ⟨1067, 1071, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_39 :
    m7bbha_00bb_odBoxOk 2
      ⟨1071, 1075, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_40 :
    m7bbha_00bb_odBoxOk 2
      ⟨1075, 1079, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_41 :
    m7bbha_00bb_odBoxOk 2
      ⟨1079, 1083, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_42 :
    m7bbha_00bb_odBoxOk 2
      ⟨1083, 1087, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_43 :
    m7bbha_00bb_odBoxOk 2
      ⟨1087, 1091, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_44 :
    m7bbha_00bb_odBoxOk 2
      ⟨1091, 1095, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_45 :
    m7bbha_00bb_odBoxOk 2
      ⟨1095, 1099, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_46 :
    m7bbha_00bb_odBoxOk 2
      ⟨1099, 1103, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_47 :
    m7bbha_00bb_odBoxOk 2
      ⟨1103, 1107, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_48 :
    m7bbha_00bb_odBoxOk 2
      ⟨1107, 1111, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_49 :
    m7bbha_00bb_odBoxOk 2
      ⟨1111, 1115, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_50 :
    m7bbha_00bb_odBoxOk 2
      ⟨1115, 1119, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_51 :
    m7bbha_00bb_odBoxOk 2
      ⟨1119, 1123, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_52 :
    m7bbha_00bb_odBoxOk 2
      ⟨1123, 1127, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_53 :
    m7bbha_00bb_odBoxOk 2
      ⟨1127, 1131, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_54 :
    m7bbha_00bb_odBoxOk 2
      ⟨1131, 1135, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_55 :
    m7bbha_00bb_odBoxOk 2
      ⟨1135, 1139, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_56 :
    m7bbha_00bb_odBoxOk 2
      ⟨1139, 1143, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_57 :
    m7bbha_00bb_odBoxOk 2
      ⟨1143, 1147, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_58 :
    m7bbha_00bb_odBoxOk 2
      ⟨1147, 1151, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_59 :
    m7bbha_00bb_odBoxOk 2
      ⟨1151, 1155, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_60 :
    m7bbha_00bb_odBoxOk 2
      ⟨1155, 1159, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_61 :
    m7bbha_00bb_odBoxOk 2
      ⟨1159, 1163, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_62 :
    m7bbha_00bb_odBoxOk 2
      ⟨1163, 1167, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_63 :
    m7bbha_00bb_odBoxOk 2
      ⟨1167, 1175, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_64 :
    m7bbha_00bb_odBoxOk 2
      ⟨1175, 1183, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_65 :
    m7bbha_00bb_odBoxOk 2
      ⟨1183, 1191, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_66 :
    m7bbha_00bb_odBoxOk 2
      ⟨1191, 1197, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od2_g0_67 :
    m7bbha_00bb_odBoxOk 2
      ⟨1197, 1203, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def m7bbha_00bb_od2_g0_boxes : List OddFastBox :=
  [⟨915, 919, 256, 45, 12, 1, false⟩, ⟨919, 923, 256, 45, 12, 1, false⟩,
   ⟨923, 927, 256, 45, 12, 1, false⟩, ⟨927, 931, 256, 45, 12, 1, false⟩,
   ⟨931, 935, 256, 45, 12, 1, false⟩, ⟨935, 939, 256, 45, 12, 1, false⟩,
   ⟨939, 943, 256, 45, 13, 1, false⟩, ⟨943, 947, 256, 45, 13, 1, false⟩,
   ⟨947, 951, 256, 45, 13, 1, false⟩, ⟨951, 955, 256, 45, 13, 1, false⟩,
   ⟨955, 959, 256, 45, 13, 1, false⟩, ⟨959, 963, 256, 45, 13, 1, false⟩,
   ⟨963, 967, 256, 45, 13, 1, false⟩, ⟨967, 971, 256, 45, 13, 1, false⟩,
   ⟨971, 975, 256, 45, 13, 1, false⟩, ⟨975, 979, 256, 45, 13, 1, false⟩,
   ⟨979, 983, 256, 45, 13, 1, false⟩, ⟨983, 987, 256, 45, 13, 1, false⟩,
   ⟨987, 991, 256, 45, 13, 1, false⟩, ⟨991, 995, 256, 45, 13, 1, false⟩,
   ⟨995, 999, 256, 45, 13, 1, false⟩, ⟨999, 1003, 256, 45, 13, 1, false⟩,
   ⟨1003, 1007, 256, 45, 13, 1, false⟩, ⟨1007, 1011, 256, 45, 13, 1, false⟩,
   ⟨1011, 1015, 256, 45, 13, 1, false⟩, ⟨1015, 1019, 256, 45, 13, 1, false⟩,
   ⟨1019, 1023, 256, 45, 13, 1, false⟩, ⟨1023, 1027, 256, 45, 13, 1, false⟩,
   ⟨1027, 1031, 256, 44, 13, 1, false⟩, ⟨1031, 1035, 256, 44, 13, 1, false⟩,
   ⟨1035, 1039, 256, 44, 13, 1, false⟩, ⟨1039, 1043, 256, 44, 13, 1, false⟩,
   ⟨1043, 1047, 256, 44, 13, 1, false⟩, ⟨1047, 1051, 256, 44, 13, 1, false⟩,
   ⟨1051, 1055, 256, 44, 13, 1, false⟩, ⟨1055, 1059, 256, 44, 13, 1, false⟩,
   ⟨1059, 1063, 256, 44, 13, 1, false⟩, ⟨1063, 1067, 256, 44, 13, 1, false⟩,
   ⟨1067, 1071, 256, 44, 13, 1, false⟩, ⟨1071, 1075, 256, 44, 13, 1, false⟩,
   ⟨1075, 1079, 256, 44, 13, 1, false⟩, ⟨1079, 1083, 256, 44, 13, 1, false⟩,
   ⟨1083, 1087, 256, 44, 13, 1, false⟩, ⟨1087, 1091, 256, 44, 13, 1, false⟩,
   ⟨1091, 1095, 256, 44, 13, 1, false⟩, ⟨1095, 1099, 256, 44, 13, 1, false⟩,
   ⟨1099, 1103, 256, 44, 13, 1, false⟩, ⟨1103, 1107, 256, 44, 13, 1, false⟩,
   ⟨1107, 1111, 256, 44, 13, 1, false⟩, ⟨1111, 1115, 256, 44, 13, 1, false⟩,
   ⟨1115, 1119, 256, 44, 13, 1, false⟩, ⟨1119, 1123, 256, 44, 13, 1, false⟩,
   ⟨1123, 1127, 256, 44, 13, 1, false⟩, ⟨1127, 1131, 256, 44, 13, 1, false⟩,
   ⟨1131, 1135, 256, 44, 13, 1, false⟩, ⟨1135, 1139, 256, 44, 13, 1, false⟩,
   ⟨1139, 1143, 256, 44, 13, 1, false⟩, ⟨1143, 1147, 256, 44, 12, 1, false⟩,
   ⟨1147, 1151, 256, 44, 12, 1, false⟩, ⟨1151, 1155, 256, 44, 12, 1, false⟩,
   ⟨1155, 1159, 256, 44, 12, 1, false⟩, ⟨1159, 1163, 256, 44, 12, 1, false⟩,
   ⟨1163, 1167, 256, 44, 12, 1, false⟩, ⟨1167, 1175, 256, 44, 15, 1, false⟩,
   ⟨1175, 1183, 256, 44, 13, 1, false⟩, ⟨1183, 1191, 256, 44, 13, 1, false⟩,
   ⟨1191, 1197, 256, 44, 12, 1, false⟩, ⟨1197, 1203, 256, 44, 11, 1, false⟩]
private theorem m7bbha_00bb_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bbha_00bb_pPos m7bbha_00bb_pNeg m7bbha_00bb_pPosCol m7bbha_00bb_pNegCol
      4102 4108 10875 10890 8000 2 48 1 1203 256 915 256 m7bbha_00bb_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od2_g0_67 <|
  checkOddSegFast_nil (by decide)

private theorem m7bbha_00bb_od2_g0 :
    OnRect 4102 4108 10875 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bbha_00bb_alpha 48 1 2
        915 256 1203 256) :=
  m7bbha_00bb_gOddSeg 2 915 256 (by decide) 1203 256 (by decide)
    m7bbha_00bb_od2_g0_boxes rfl m7bbha_00bb_od2_g0_ok

private theorem m7bbha_00bb_od3_g0_0 :
    m7bbha_00bb_odBoxOk 3
      ⟨2205, 2221, 512, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_g0_1 :
    m7bbha_00bb_odBoxOk 3
      ⟨2221, 2237, 512, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_g0_2 :
    m7bbha_00bb_odBoxOk 3
      ⟨2237, 2253, 512, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_g0_3 :
    m7bbha_00bb_odBoxOk 3
      ⟨2253, 2261, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_g0_4 :
    m7bbha_00bb_odBoxOk 3
      ⟨2261, 2269, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_g0_5 :
    m7bbha_00bb_odBoxOk 3
      ⟨2269, 2277, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_g0_6 :
    m7bbha_00bb_odBoxOk 3
      ⟨2277, 2285, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_g0_7 :
    m7bbha_00bb_odBoxOk 3
      ⟨2285, 2293, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_g0_8 :
    m7bbha_00bb_odBoxOk 3
      ⟨2293, 2301, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_g0_9 :
    m7bbha_00bb_odBoxOk 3
      ⟨2301, 2309, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_g0_10 :
    m7bbha_00bb_odBoxOk 3
      ⟨2309, 2317, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_g0_11 :
    m7bbha_00bb_odBoxOk 3
      ⟨2317, 2325, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_g0_12 :
    m7bbha_00bb_odBoxOk 3
      ⟨2325, 2333, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_g0_13 :
    m7bbha_00bb_odBoxOk 3
      ⟨2333, 2341, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_g0_14 :
    m7bbha_00bb_odBoxOk 3
      ⟨2341, 2349, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_g0_15 :
    m7bbha_00bb_odBoxOk 3
      ⟨2349, 2357, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_g0_16 :
    m7bbha_00bb_odBoxOk 3
      ⟨2357, 2365, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_g0_17 :
    m7bbha_00bb_odBoxOk 3
      ⟨2365, 2373, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_g0_18 :
    m7bbha_00bb_odBoxOk 3
      ⟨2373, 2381, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_g0_19 :
    m7bbha_00bb_odBoxOk 3
      ⟨2381, 2389, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_g0_20 :
    m7bbha_00bb_odBoxOk 3
      ⟨2389, 2397, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_g0_21 :
    m7bbha_00bb_odBoxOk 3
      ⟨2397, 2405, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_g0_22 :
    m7bbha_00bb_odBoxOk 3
      ⟨2405, 2413, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_g0_23 :
    m7bbha_00bb_odBoxOk 3
      ⟨2413, 2421, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_g0_24 :
    m7bbha_00bb_odBoxOk 3
      ⟨2421, 2429, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_g0_25 :
    m7bbha_00bb_odBoxOk 3
      ⟨2429, 2437, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_g0_26 :
    m7bbha_00bb_odBoxOk 3
      ⟨2437, 2445, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_g0_27 :
    m7bbha_00bb_odBoxOk 3
      ⟨2445, 2453, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_g0_28 :
    m7bbha_00bb_odBoxOk 3
      ⟨2453, 2461, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_g0_29 :
    m7bbha_00bb_odBoxOk 3
      ⟨2461, 2469, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_g0_30 :
    m7bbha_00bb_odBoxOk 3
      ⟨2469, 2477, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_g0_31 :
    m7bbha_00bb_odBoxOk 3
      ⟨2477, 2485, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_g0_32 :
    m7bbha_00bb_odBoxOk 3
      ⟨2485, 2493, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_g0_33 :
    m7bbha_00bb_odBoxOk 3
      ⟨2493, 2501, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_g0_34 :
    m7bbha_00bb_odBoxOk 3
      ⟨2501, 2509, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_g0_35 :
    m7bbha_00bb_odBoxOk 3
      ⟨2509, 2525, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_g0_36 :
    m7bbha_00bb_odBoxOk 3
      ⟨2525, 2541, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_g0_37 :
    m7bbha_00bb_odBoxOk 3
      ⟨2541, 2557, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_g0_38 :
    m7bbha_00bb_odBoxOk 3
      ⟨2557, 2569, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_g0_39 :
    m7bbha_00bb_odBoxOk 3
      ⟨2569, 2581, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private def m7bbha_00bb_od3_g0_boxes : List OddFastBox :=
  [⟨2205, 2221, 512, 44, 14, 1, true⟩, ⟨2221, 2237, 512, 44, 14, 1, true⟩,
   ⟨2237, 2253, 512, 44, 16, 1, true⟩, ⟨2253, 2261, 512, 44, 12, 1, true⟩,
   ⟨2261, 2269, 512, 44, 13, 1, true⟩, ⟨2269, 2277, 512, 44, 13, 1, true⟩,
   ⟨2277, 2285, 512, 44, 13, 1, true⟩, ⟨2285, 2293, 512, 44, 13, 1, true⟩,
   ⟨2293, 2301, 512, 44, 13, 1, true⟩, ⟨2301, 2309, 512, 44, 13, 1, true⟩,
   ⟨2309, 2317, 512, 44, 14, 1, false⟩, ⟨2317, 2325, 512, 44, 14, 1, false⟩,
   ⟨2325, 2333, 512, 44, 14, 1, false⟩, ⟨2333, 2341, 512, 44, 14, 1, false⟩,
   ⟨2341, 2349, 512, 44, 13, 1, false⟩, ⟨2349, 2357, 512, 44, 13, 1, false⟩,
   ⟨2357, 2365, 512, 44, 13, 1, false⟩, ⟨2365, 2373, 512, 44, 13, 1, false⟩,
   ⟨2373, 2381, 512, 44, 13, 1, false⟩, ⟨2381, 2389, 512, 44, 13, 1, false⟩,
   ⟨2389, 2397, 512, 44, 12, 1, false⟩, ⟨2397, 2405, 512, 44, 12, 1, false⟩,
   ⟨2405, 2413, 512, 44, 12, 1, false⟩, ⟨2413, 2421, 512, 44, 12, 1, false⟩,
   ⟨2421, 2429, 512, 44, 12, 1, false⟩, ⟨2429, 2437, 512, 44, 12, 1, false⟩,
   ⟨2437, 2445, 512, 44, 12, 1, false⟩, ⟨2445, 2453, 512, 44, 12, 1, false⟩,
   ⟨2453, 2461, 512, 44, 12, 1, false⟩, ⟨2461, 2469, 512, 44, 12, 1, false⟩,
   ⟨2469, 2477, 512, 44, 12, 1, false⟩, ⟨2477, 2485, 512, 44, 12, 1, false⟩,
   ⟨2485, 2493, 512, 44, 12, 1, false⟩, ⟨2493, 2501, 512, 44, 12, 1, false⟩,
   ⟨2501, 2509, 512, 44, 12, 1, false⟩, ⟨2509, 2525, 512, 44, 14, 1, false⟩,
   ⟨2525, 2541, 512, 44, 14, 1, false⟩, ⟨2541, 2557, 512, 44, 13, 1, false⟩,
   ⟨2557, 2569, 512, 44, 12, 1, false⟩, ⟨2569, 2581, 512, 43, 12, 1, false⟩]
private theorem m7bbha_00bb_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bbha_00bb_pPos m7bbha_00bb_pNeg m7bbha_00bb_pPosCol m7bbha_00bb_pNegCol
      4102 4108 10875 10890 8000 3 48 1 2581 512 2205 512 m7bbha_00bb_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbha_00bb_od3_g0_39 <|
  checkOddSegFast_nil (by decide)

private theorem m7bbha_00bb_od3_g0 :
    OnRect 4102 4108 10875 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bbha_00bb_alpha 48 1 3
        2205 512 2581 512) :=
  m7bbha_00bb_gOddSeg 3 2205 512 (by decide) 2581 512 (by decide)
    m7bbha_00bb_od3_g0_boxes rfl m7bbha_00bb_od3_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
