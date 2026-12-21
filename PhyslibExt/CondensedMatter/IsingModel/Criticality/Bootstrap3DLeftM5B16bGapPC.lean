/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B16bCore

/-!
# Tile-level gap boxes for `m5b_16b` (windows the parent `pcp080` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m5b_16b_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m5b_16b_m11 m5b_16b_m12 m5b_16b_m22
      m5b_16b_m11Col m5b_16b_m12Col m5b_16b_m22Col
      m5b_16b_hsI m5b_16b_hσI m5b_16b_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1018 1021 2645 2650 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m5b_16b_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m5b_16b_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m5b_16b_m11 m5b_16b_m12 m5b_16b_m22
    m5b_16b_m11Col m5b_16b_m12Col m5b_16b_m22Col
    (by decide) (by decide) (by decide) m5b_16b_mat_ok
    m5b_16b_m11Col_ok m5b_16b_m12Col_ok m5b_16b_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m5b_16b_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m5b_16b_pPos m5b_16b_pNeg
      m5b_16b_pPosCol m5b_16b_pNegCol
      1018 1021 2645 2650 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1018 1021 2645 2650 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_16b_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m5b_16b_δ0I.Mem s35_scale
      (((2645 + 2650 - (1018 + 1021) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m5b_16b_hδI.Mem s35_scale
      (((2650 - 2645 + (1021 - 1018) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m5b_16b_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m5b_16b_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m5b_16b_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m5b_16b_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m5b_16b_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m5b_16b_psi_ok
    m5b_16b_pPosCol_ok m5b_16b_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m5b_16b_od2_g0_0 :
    m5b_16b_odBoxOk 2
      ⟨849, 865, 256, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_1 :
    m5b_16b_odBoxOk 2
      ⟨865, 873, 256, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_2 :
    m5b_16b_odBoxOk 2
      ⟨873, 881, 256, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_3 :
    m5b_16b_odBoxOk 2
      ⟨881, 889, 256, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_4 :
    m5b_16b_odBoxOk 2
      ⟨889, 897, 256, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_5 :
    m5b_16b_odBoxOk 2
      ⟨897, 901, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_6 :
    m5b_16b_odBoxOk 2
      ⟨901, 905, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_7 :
    m5b_16b_odBoxOk 2
      ⟨905, 909, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_8 :
    m5b_16b_odBoxOk 2
      ⟨909, 913, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_9 :
    m5b_16b_odBoxOk 2
      ⟨913, 917, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_10 :
    m5b_16b_odBoxOk 2
      ⟨917, 921, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_11 :
    m5b_16b_odBoxOk 2
      ⟨921, 929, 256, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_12 :
    m5b_16b_odBoxOk 2
      ⟨929, 937, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_13 :
    m5b_16b_odBoxOk 2
      ⟨937, 945, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_14 :
    m5b_16b_odBoxOk 2
      ⟨945, 953, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_15 :
    m5b_16b_odBoxOk 2
      ⟨953, 961, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_16 :
    m5b_16b_odBoxOk 2
      ⟨961, 969, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_17 :
    m5b_16b_odBoxOk 2
      ⟨969, 977, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_18 :
    m5b_16b_odBoxOk 2
      ⟨977, 985, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_19 :
    m5b_16b_odBoxOk 2
      ⟨985, 993, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_20 :
    m5b_16b_odBoxOk 2
      ⟨993, 1001, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_21 :
    m5b_16b_odBoxOk 2
      ⟨1001, 1009, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_22 :
    m5b_16b_odBoxOk 2
      ⟨1009, 1017, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_23 :
    m5b_16b_odBoxOk 2
      ⟨1017, 1025, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_24 :
    m5b_16b_odBoxOk 2
      ⟨1025, 1033, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_25 :
    m5b_16b_odBoxOk 2
      ⟨1033, 1041, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_26 :
    m5b_16b_odBoxOk 2
      ⟨1041, 1049, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_27 :
    m5b_16b_odBoxOk 2
      ⟨1049, 1057, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_28 :
    m5b_16b_odBoxOk 2
      ⟨1057, 1065, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_29 :
    m5b_16b_odBoxOk 2
      ⟨1065, 1073, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_30 :
    m5b_16b_odBoxOk 2
      ⟨1073, 1081, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_31 :
    m5b_16b_odBoxOk 2
      ⟨1081, 1089, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_32 :
    m5b_16b_odBoxOk 2
      ⟨1089, 1097, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_33 :
    m5b_16b_odBoxOk 2
      ⟨1097, 1105, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_34 :
    m5b_16b_odBoxOk 2
      ⟨1105, 1113, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_35 :
    m5b_16b_odBoxOk 2
      ⟨1113, 1121, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_36 :
    m5b_16b_odBoxOk 2
      ⟨1121, 1129, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_37 :
    m5b_16b_odBoxOk 2
      ⟨1129, 1137, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_38 :
    m5b_16b_odBoxOk 2
      ⟨1137, 1145, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_39 :
    m5b_16b_odBoxOk 2
      ⟨1145, 1153, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_40 :
    m5b_16b_odBoxOk 2
      ⟨1153, 1161, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_41 :
    m5b_16b_odBoxOk 2
      ⟨1161, 1169, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_42 :
    m5b_16b_odBoxOk 2
      ⟨1169, 1177, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_43 :
    m5b_16b_odBoxOk 2
      ⟨1177, 1185, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_44 :
    m5b_16b_odBoxOk 2
      ⟨1185, 1193, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_45 :
    m5b_16b_odBoxOk 2
      ⟨1193, 1201, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_46 :
    m5b_16b_odBoxOk 2
      ⟨1201, 1209, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_47 :
    m5b_16b_odBoxOk 2
      ⟨1209, 1217, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_48 :
    m5b_16b_odBoxOk 2
      ⟨1217, 1225, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_49 :
    m5b_16b_odBoxOk 2
      ⟨1225, 1241, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od2_g0_50 :
    m5b_16b_odBoxOk 2
      ⟨1241, 1249, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private def m5b_16b_od2_g0_boxes : List OddFastBox :=
  [⟨849, 865, 256, 45, 12, 1, true⟩, ⟨865, 873, 256, 45, 11, 1, true⟩,
   ⟨873, 881, 256, 45, 12, 1, true⟩, ⟨881, 889, 256, 45, 12, 1, true⟩,
   ⟨889, 897, 256, 45, 12, 1, true⟩, ⟨897, 901, 256, 45, 12, 1, false⟩,
   ⟨901, 905, 256, 45, 12, 1, false⟩, ⟨905, 909, 256, 45, 12, 1, false⟩,
   ⟨909, 913, 256, 45, 12, 1, false⟩, ⟨913, 917, 256, 45, 12, 1, false⟩,
   ⟨917, 921, 256, 45, 12, 1, false⟩, ⟨921, 929, 256, 45, 15, 1, false⟩,
   ⟨929, 937, 256, 45, 14, 1, false⟩, ⟨937, 945, 256, 45, 14, 1, false⟩,
   ⟨945, 953, 256, 45, 13, 1, false⟩, ⟨953, 961, 256, 45, 13, 1, false⟩,
   ⟨961, 969, 256, 45, 13, 1, false⟩, ⟨969, 977, 256, 45, 12, 1, false⟩,
   ⟨977, 985, 256, 45, 12, 1, false⟩, ⟨985, 993, 256, 45, 12, 1, false⟩,
   ⟨993, 1001, 256, 45, 12, 1, false⟩, ⟨1001, 1009, 256, 45, 12, 1, false⟩,
   ⟨1009, 1017, 256, 45, 12, 1, false⟩, ⟨1017, 1025, 256, 45, 12, 1, false⟩,
   ⟨1025, 1033, 256, 44, 12, 1, false⟩, ⟨1033, 1041, 256, 44, 12, 1, false⟩,
   ⟨1041, 1049, 256, 44, 12, 1, false⟩, ⟨1049, 1057, 256, 44, 12, 1, false⟩,
   ⟨1057, 1065, 256, 44, 13, 1, false⟩, ⟨1065, 1073, 256, 44, 13, 1, false⟩,
   ⟨1073, 1081, 256, 44, 13, 1, false⟩, ⟨1081, 1089, 256, 44, 13, 1, false⟩,
   ⟨1089, 1097, 256, 44, 14, 1, false⟩, ⟨1097, 1105, 256, 44, 14, 1, false⟩,
   ⟨1105, 1113, 256, 44, 14, 1, false⟩, ⟨1113, 1121, 256, 44, 14, 1, false⟩,
   ⟨1121, 1129, 256, 44, 14, 1, false⟩, ⟨1129, 1137, 256, 44, 14, 1, false⟩,
   ⟨1137, 1145, 256, 44, 13, 1, false⟩, ⟨1145, 1153, 256, 44, 13, 1, false⟩,
   ⟨1153, 1161, 256, 44, 12, 1, false⟩, ⟨1161, 1169, 256, 44, 12, 1, false⟩,
   ⟨1169, 1177, 256, 44, 12, 1, false⟩, ⟨1177, 1185, 256, 44, 11, 1, false⟩,
   ⟨1185, 1193, 256, 44, 11, 1, false⟩, ⟨1193, 1201, 256, 44, 11, 1, false⟩,
   ⟨1201, 1209, 256, 44, 11, 1, false⟩, ⟨1209, 1217, 256, 44, 11, 1, false⟩,
   ⟨1217, 1225, 256, 44, 10, 1, false⟩, ⟨1225, 1241, 256, 44, 12, 1, false⟩,
   ⟨1241, 1249, 256, 44, 10, 1, false⟩]
private theorem m5b_16b_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_16b_pPos m5b_16b_pNeg m5b_16b_pPosCol m5b_16b_pNegCol
      1018 1021 2645 2650 2000 2 48 1 1249 256 849 256 m5b_16b_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od2_g0_50 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_16b_od2_g0 :
    OnRect 1018 1021 2645 2650 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_16b_alpha 48 1 2
        849 256 1249 256) :=
  m5b_16b_gOddSeg 2 849 256 (by decide) 1249 256 (by decide)
    m5b_16b_od2_g0_boxes rfl m5b_16b_od2_g0_ok

private theorem m5b_16b_od3_g0_0 :
    m5b_16b_odBoxOk 3
      ⟨2167, 2199, 512, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_16b_od3_g0_1 :
    m5b_16b_odBoxOk 3
      ⟨2199, 2215, 512, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_16b_od3_g0_2 :
    m5b_16b_odBoxOk 3
      ⟨2215, 2231, 512, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_16b_od3_g0_3 :
    m5b_16b_odBoxOk 3
      ⟨2231, 2247, 512, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_16b_od3_g0_4 :
    m5b_16b_odBoxOk 3
      ⟨2247, 2263, 512, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_16b_od3_g0_5 :
    m5b_16b_odBoxOk 3
      ⟨2263, 2279, 512, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_16b_od3_g0_6 :
    m5b_16b_odBoxOk 3
      ⟨2279, 2295, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_16b_od3_g0_7 :
    m5b_16b_odBoxOk 3
      ⟨2295, 2311, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_16b_od3_g0_8 :
    m5b_16b_odBoxOk 3
      ⟨2311, 2327, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od3_g0_9 :
    m5b_16b_odBoxOk 3
      ⟨2327, 2343, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od3_g0_10 :
    m5b_16b_odBoxOk 3
      ⟨2343, 2359, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od3_g0_11 :
    m5b_16b_odBoxOk 3
      ⟨2359, 2375, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od3_g0_12 :
    m5b_16b_odBoxOk 3
      ⟨2375, 2391, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od3_g0_13 :
    m5b_16b_odBoxOk 3
      ⟨2391, 2407, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od3_g0_14 :
    m5b_16b_odBoxOk 3
      ⟨2407, 2423, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od3_g0_15 :
    m5b_16b_odBoxOk 3
      ⟨2423, 2439, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od3_g0_16 :
    m5b_16b_odBoxOk 3
      ⟨2439, 2455, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od3_g0_17 :
    m5b_16b_odBoxOk 3
      ⟨2455, 2471, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od3_g0_18 :
    m5b_16b_odBoxOk 3
      ⟨2471, 2487, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od3_g0_19 :
    m5b_16b_odBoxOk 3
      ⟨2487, 2503, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od3_g0_20 :
    m5b_16b_odBoxOk 3
      ⟨2503, 2519, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od3_g0_21 :
    m5b_16b_odBoxOk 3
      ⟨2519, 2543, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def m5b_16b_od3_g0_boxes : List OddFastBox :=
  [⟨2167, 2199, 512, 44, 14, 1, true⟩, ⟨2199, 2215, 512, 44, 11, 1, true⟩,
   ⟨2215, 2231, 512, 44, 11, 1, true⟩, ⟨2231, 2247, 512, 44, 11, 1, true⟩,
   ⟨2247, 2263, 512, 44, 11, 1, true⟩, ⟨2263, 2279, 512, 44, 11, 1, true⟩,
   ⟨2279, 2295, 512, 44, 12, 1, true⟩, ⟨2295, 2311, 512, 44, 12, 1, true⟩,
   ⟨2311, 2327, 512, 44, 15, 1, false⟩, ⟨2327, 2343, 512, 44, 14, 1, false⟩,
   ⟨2343, 2359, 512, 44, 14, 1, false⟩, ⟨2359, 2375, 512, 44, 13, 1, false⟩,
   ⟨2375, 2391, 512, 44, 13, 1, false⟩, ⟨2391, 2407, 512, 44, 13, 1, false⟩,
   ⟨2407, 2423, 512, 44, 12, 1, false⟩, ⟨2423, 2439, 512, 44, 12, 1, false⟩,
   ⟨2439, 2455, 512, 44, 12, 1, false⟩, ⟨2455, 2471, 512, 44, 11, 1, false⟩,
   ⟨2471, 2487, 512, 44, 11, 1, false⟩, ⟨2487, 2503, 512, 44, 11, 1, false⟩,
   ⟨2503, 2519, 512, 44, 11, 1, false⟩, ⟨2519, 2543, 512, 44, 11, 1, false⟩]
private theorem m5b_16b_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_16b_pPos m5b_16b_pNeg m5b_16b_pPosCol m5b_16b_pNegCol
      1018 1021 2645 2650 2000 3 48 1 2543 512 2167 512 m5b_16b_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od3_g0_21 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_16b_od3_g0 :
    OnRect 1018 1021 2645 2650 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_16b_alpha 48 1 3
        2167 512 2543 512) :=
  m5b_16b_gOddSeg 3 2167 512 (by decide) 2543 512 (by decide)
    m5b_16b_od3_g0_boxes rfl m5b_16b_od3_g0_ok

private theorem m5b_16b_od4_g0_0 :
    m5b_16b_odBoxOk 4
      ⟨6097, 6127, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od4_g0_1 :
    m5b_16b_odBoxOk 4
      ⟨6127, 6157, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od4_g0_2 :
    m5b_16b_odBoxOk 4
      ⟨6157, 6187, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od4_g0_3 :
    m5b_16b_odBoxOk 4
      ⟨6187, 6217, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od4_g0_4 :
    m5b_16b_odBoxOk 4
      ⟨6217, 6247, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od4_g0_5 :
    m5b_16b_odBoxOk 4
      ⟨6247, 6277, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od4_g0_6 :
    m5b_16b_odBoxOk 4
      ⟨6277, 6307, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od4_g0_7 :
    m5b_16b_odBoxOk 4
      ⟨6307, 6337, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private def m5b_16b_od4_g0_boxes : List OddFastBox :=
  [⟨6097, 6127, 1024, 43, 11, 1, false⟩, ⟨6127, 6157, 1024, 43, 11, 1, false⟩,
   ⟨6157, 6187, 1024, 42, 12, 1, false⟩, ⟨6187, 6217, 1024, 42, 12, 1, false⟩,
   ⟨6217, 6247, 1024, 42, 12, 1, false⟩, ⟨6247, 6277, 1024, 42, 11, 1, false⟩,
   ⟨6277, 6307, 1024, 42, 11, 1, false⟩, ⟨6307, 6337, 1024, 42, 10, 1, false⟩]
private theorem m5b_16b_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_16b_pPos m5b_16b_pNeg m5b_16b_pPosCol m5b_16b_pNegCol
      1018 1021 2645 2650 2000 4 48 1 6337 1024 6097 1024 m5b_16b_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od4_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_16b_od4_g0 :
    OnRect 1018 1021 2645 2650 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_16b_alpha 48 1 4
        6097 1024 6337 1024) :=
  m5b_16b_gOddSeg 4 6097 1024 (by decide) 6337 1024 (by decide)
    m5b_16b_od4_g0_boxes rfl m5b_16b_od4_g0_ok

private theorem m5b_16b_od5_g0_0 :
    m5b_16b_odBoxOk 5
      ⟨7177, 7201, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od5_g0_1 :
    m5b_16b_odBoxOk 5
      ⟨7201, 7225, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od5_g0_2 :
    m5b_16b_odBoxOk 5
      ⟨7225, 7249, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od5_g0_3 :
    m5b_16b_odBoxOk 5
      ⟨7249, 7273, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od5_g0_4 :
    m5b_16b_odBoxOk 5
      ⟨7273, 7297, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od5_g0_5 :
    m5b_16b_odBoxOk 5
      ⟨7297, 7321, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od5_g0_6 :
    m5b_16b_odBoxOk 5
      ⟨7321, 7345, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_16b_od5_g0_7 :
    m5b_16b_odBoxOk 5
      ⟨7345, 7369, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private def m5b_16b_od5_g0_boxes : List OddFastBox :=
  [⟨7177, 7201, 1024, 41, 10, 1, false⟩, ⟨7201, 7225, 1024, 41, 10, 1, false⟩,
   ⟨7225, 7249, 1024, 41, 10, 1, false⟩, ⟨7249, 7273, 1024, 41, 10, 1, false⟩,
   ⟨7273, 7297, 1024, 41, 10, 1, false⟩, ⟨7297, 7321, 1024, 41, 10, 1, false⟩,
   ⟨7321, 7345, 1024, 41, 10, 1, false⟩, ⟨7345, 7369, 1024, 41, 10, 1, false⟩]
private theorem m5b_16b_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_16b_pPos m5b_16b_pNeg m5b_16b_pPosCol m5b_16b_pNegCol
      1018 1021 2645 2650 2000 5 48 1 7369 1024 7177 1024 m5b_16b_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_16b_od5_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_16b_od5_g0 :
    OnRect 1018 1021 2645 2650 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_16b_alpha 48 1 5
        7177 1024 7369 1024) :=
  m5b_16b_gOddSeg 5 7177 1024 (by decide) 7369 1024 (by decide)
    m5b_16b_od5_g0_boxes rfl m5b_16b_od5_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
