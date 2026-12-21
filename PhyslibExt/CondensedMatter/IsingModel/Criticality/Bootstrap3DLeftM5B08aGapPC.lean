/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B08aCore

/-!
# Tile-level gap boxes for `m5b_08a` (windows the parent `pcp075` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m5b_08a_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m5b_08a_m11 m5b_08a_m12 m5b_08a_m22
      m5b_08a_m11Col m5b_08a_m12Col m5b_08a_m22Col
      m5b_08a_hsI m5b_08a_hσI m5b_08a_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1018 1021 2560 2565 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m5b_08a_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m5b_08a_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m5b_08a_m11 m5b_08a_m12 m5b_08a_m22
    m5b_08a_m11Col m5b_08a_m12Col m5b_08a_m22Col
    (by decide) (by decide) (by decide) m5b_08a_mat_ok
    m5b_08a_m11Col_ok m5b_08a_m12Col_ok m5b_08a_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m5b_08a_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m5b_08a_pPos m5b_08a_pNeg
      m5b_08a_pPosCol m5b_08a_pNegCol
      1018 1021 2560 2565 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1018 1021 2560 2565 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_08a_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m5b_08a_δ0I.Mem s35_scale
      (((2560 + 2565 - (1018 + 1021) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m5b_08a_hδI.Mem s35_scale
      (((2565 - 2560 + (1021 - 1018) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m5b_08a_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m5b_08a_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m5b_08a_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m5b_08a_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m5b_08a_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m5b_08a_psi_ok
    m5b_08a_pPosCol_ok m5b_08a_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m5b_08a_od2_g0_0 :
    m5b_08a_odBoxOk 2
      ⟨873, 889, 256, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_1 :
    m5b_08a_odBoxOk 2
      ⟨889, 905, 256, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_2 :
    m5b_08a_odBoxOk 2
      ⟨905, 913, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_3 :
    m5b_08a_odBoxOk 2
      ⟨913, 921, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_4 :
    m5b_08a_odBoxOk 2
      ⟨921, 929, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_5 :
    m5b_08a_odBoxOk 2
      ⟨929, 937, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_6 :
    m5b_08a_odBoxOk 2
      ⟨937, 945, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_7 :
    m5b_08a_odBoxOk 2
      ⟨945, 953, 256, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_8 :
    m5b_08a_odBoxOk 2
      ⟨953, 961, 256, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_9 :
    m5b_08a_odBoxOk 2
      ⟨961, 969, 256, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_10 :
    m5b_08a_odBoxOk 2
      ⟨969, 977, 256, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_11 :
    m5b_08a_odBoxOk 2
      ⟨977, 985, 256, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_12 :
    m5b_08a_odBoxOk 2
      ⟨985, 993, 256, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_13 :
    m5b_08a_odBoxOk 2
      ⟨993, 1001, 256, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_14 :
    m5b_08a_odBoxOk 2
      ⟨1001, 1009, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_15 :
    m5b_08a_odBoxOk 2
      ⟨1009, 1017, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_16 :
    m5b_08a_odBoxOk 2
      ⟨1017, 1025, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_17 :
    m5b_08a_odBoxOk 2
      ⟨1025, 1033, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_18 :
    m5b_08a_odBoxOk 2
      ⟨1033, 1041, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_19 :
    m5b_08a_odBoxOk 2
      ⟨1041, 1049, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_20 :
    m5b_08a_odBoxOk 2
      ⟨1049, 1057, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_21 :
    m5b_08a_odBoxOk 2
      ⟨1057, 1065, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_22 :
    m5b_08a_odBoxOk 2
      ⟨1065, 1073, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_23 :
    m5b_08a_odBoxOk 2
      ⟨1073, 1081, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_24 :
    m5b_08a_odBoxOk 2
      ⟨1081, 1089, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_25 :
    m5b_08a_odBoxOk 2
      ⟨1089, 1097, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_26 :
    m5b_08a_odBoxOk 2
      ⟨1097, 1105, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_27 :
    m5b_08a_odBoxOk 2
      ⟨1105, 1113, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_28 :
    m5b_08a_odBoxOk 2
      ⟨1113, 1121, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_29 :
    m5b_08a_odBoxOk 2
      ⟨1121, 1129, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_30 :
    m5b_08a_odBoxOk 2
      ⟨1129, 1137, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_31 :
    m5b_08a_odBoxOk 2
      ⟨1137, 1145, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_32 :
    m5b_08a_odBoxOk 2
      ⟨1145, 1153, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_33 :
    m5b_08a_odBoxOk 2
      ⟨1153, 1161, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_34 :
    m5b_08a_odBoxOk 2
      ⟨1161, 1169, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_35 :
    m5b_08a_odBoxOk 2
      ⟨1169, 1177, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_36 :
    m5b_08a_odBoxOk 2
      ⟨1177, 1185, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_37 :
    m5b_08a_odBoxOk 2
      ⟨1185, 1193, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_38 :
    m5b_08a_odBoxOk 2
      ⟨1193, 1201, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_39 :
    m5b_08a_odBoxOk 2
      ⟨1201, 1209, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_40 :
    m5b_08a_odBoxOk 2
      ⟨1209, 1217, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_41 :
    m5b_08a_odBoxOk 2
      ⟨1217, 1225, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_42 :
    m5b_08a_odBoxOk 2
      ⟨1225, 1233, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od2_g0_43 :
    m5b_08a_odBoxOk 2
      ⟨1233, 1249, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m5b_08a_od2_g0_boxes : List OddFastBox :=
  [⟨873, 889, 256, 45, 12, 1, true⟩, ⟨889, 905, 256, 45, 12, 1, true⟩,
   ⟨905, 913, 256, 45, 11, 1, false⟩, ⟨913, 921, 256, 45, 11, 1, false⟩,
   ⟨921, 929, 256, 45, 11, 1, false⟩, ⟨929, 937, 256, 45, 11, 1, false⟩,
   ⟨937, 945, 256, 45, 11, 1, false⟩, ⟨945, 953, 256, 45, 10, 1, false⟩,
   ⟨953, 961, 256, 45, 10, 1, false⟩, ⟨961, 969, 256, 45, 10, 1, false⟩,
   ⟨969, 977, 256, 45, 10, 1, false⟩, ⟨977, 985, 256, 45, 10, 1, false⟩,
   ⟨985, 993, 256, 45, 10, 1, false⟩, ⟨993, 1001, 256, 45, 10, 1, false⟩,
   ⟨1001, 1009, 256, 45, 11, 1, false⟩, ⟨1009, 1017, 256, 45, 11, 1, false⟩,
   ⟨1017, 1025, 256, 45, 11, 1, false⟩, ⟨1025, 1033, 256, 44, 11, 1, false⟩,
   ⟨1033, 1041, 256, 44, 11, 1, false⟩, ⟨1041, 1049, 256, 44, 11, 1, false⟩,
   ⟨1049, 1057, 256, 44, 11, 1, false⟩, ⟨1057, 1065, 256, 44, 11, 1, false⟩,
   ⟨1065, 1073, 256, 44, 11, 1, false⟩, ⟨1073, 1081, 256, 44, 11, 1, false⟩,
   ⟨1081, 1089, 256, 44, 11, 1, false⟩, ⟨1089, 1097, 256, 44, 12, 1, false⟩,
   ⟨1097, 1105, 256, 44, 12, 1, false⟩, ⟨1105, 1113, 256, 44, 12, 1, false⟩,
   ⟨1113, 1121, 256, 44, 12, 1, false⟩, ⟨1121, 1129, 256, 44, 12, 1, false⟩,
   ⟨1129, 1137, 256, 44, 12, 1, false⟩, ⟨1137, 1145, 256, 44, 12, 1, false⟩,
   ⟨1145, 1153, 256, 44, 12, 1, false⟩, ⟨1153, 1161, 256, 44, 12, 1, false⟩,
   ⟨1161, 1169, 256, 44, 12, 1, false⟩, ⟨1169, 1177, 256, 44, 12, 1, false⟩,
   ⟨1177, 1185, 256, 44, 11, 1, false⟩, ⟨1185, 1193, 256, 44, 11, 1, false⟩,
   ⟨1193, 1201, 256, 44, 11, 1, false⟩, ⟨1201, 1209, 256, 44, 11, 1, false⟩,
   ⟨1209, 1217, 256, 44, 11, 1, false⟩, ⟨1217, 1225, 256, 44, 10, 1, false⟩,
   ⟨1225, 1233, 256, 44, 10, 1, false⟩, ⟨1233, 1249, 256, 44, 12, 1, false⟩]
private theorem m5b_08a_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_08a_pPos m5b_08a_pNeg m5b_08a_pPosCol m5b_08a_pNegCol
      1018 1021 2560 2565 2000 2 48 1 1249 256 873 256 m5b_08a_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od2_g0_43 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_08a_od2_g0 :
    OnRect 1018 1021 2560 2565 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_08a_alpha 48 1 2
        873 256 1249 256) :=
  m5b_08a_gOddSeg 2 873 256 (by decide) 1249 256 (by decide)
    m5b_08a_od2_g0_boxes rfl m5b_08a_od2_g0_ok

private theorem m5b_08a_od3_g0_0 :
    m5b_08a_odBoxOk 3
      ⟨4223, 4287, 1024, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_08a_od3_g0_1 :
    m5b_08a_odBoxOk 3
      ⟨4287, 4319, 1024, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_08a_od3_g0_2 :
    m5b_08a_odBoxOk 3
      ⟨4319, 4351, 1024, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_08a_od3_g0_3 :
    m5b_08a_odBoxOk 3
      ⟨4351, 4383, 1024, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_08a_od3_g0_4 :
    m5b_08a_odBoxOk 3
      ⟨4383, 4415, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_08a_od3_g0_5 :
    m5b_08a_odBoxOk 3
      ⟨4415, 4447, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_08a_od3_g0_6 :
    m5b_08a_odBoxOk 3
      ⟨4447, 4479, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_08a_od3_g0_7 :
    m5b_08a_odBoxOk 3
      ⟨4479, 4511, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_08a_od3_g0_8 :
    m5b_08a_odBoxOk 3
      ⟨4511, 4543, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_08a_od3_g0_9 :
    m5b_08a_odBoxOk 3
      ⟨4543, 4575, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_08a_od3_g0_10 :
    m5b_08a_odBoxOk 3
      ⟨4575, 4607, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_08a_od3_g0_11 :
    m5b_08a_odBoxOk 3
      ⟨4607, 4639, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_08a_od3_g0_12 :
    m5b_08a_odBoxOk 3
      ⟨4639, 4655, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od3_g0_13 :
    m5b_08a_odBoxOk 3
      ⟨4655, 4671, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od3_g0_14 :
    m5b_08a_odBoxOk 3
      ⟨4671, 4703, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od3_g0_15 :
    m5b_08a_odBoxOk 3
      ⟨4703, 4735, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od3_g0_16 :
    m5b_08a_odBoxOk 3
      ⟨4735, 4767, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od3_g0_17 :
    m5b_08a_odBoxOk 3
      ⟨4767, 4799, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od3_g0_18 :
    m5b_08a_odBoxOk 3
      ⟨4799, 4831, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od3_g0_19 :
    m5b_08a_odBoxOk 3
      ⟨4831, 4863, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od3_g0_20 :
    m5b_08a_odBoxOk 3
      ⟨4863, 4895, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od3_g0_21 :
    m5b_08a_odBoxOk 3
      ⟨4895, 4943, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m5b_08a_od3_g0_boxes : List OddFastBox :=
  [⟨4223, 4287, 1024, 44, 13, 4, true⟩, ⟨4287, 4319, 1024, 44, 11, 1, true⟩,
   ⟨4319, 4351, 1024, 44, 11, 1, true⟩, ⟨4351, 4383, 1024, 44, 11, 1, true⟩,
   ⟨4383, 4415, 1024, 44, 12, 1, true⟩, ⟨4415, 4447, 1024, 44, 12, 1, true⟩,
   ⟨4447, 4479, 1024, 44, 12, 1, true⟩, ⟨4479, 4511, 1024, 44, 12, 1, true⟩,
   ⟨4511, 4543, 1024, 44, 12, 1, true⟩, ⟨4543, 4575, 1024, 44, 13, 1, true⟩,
   ⟨4575, 4607, 1024, 44, 13, 1, true⟩, ⟨4607, 4639, 1024, 44, 13, 1, true⟩,
   ⟨4639, 4655, 1024, 44, 11, 1, false⟩, ⟨4655, 4671, 1024, 44, 11, 1, false⟩,
   ⟨4671, 4703, 1024, 44, 14, 1, false⟩, ⟨4703, 4735, 1024, 44, 13, 1, false⟩,
   ⟨4735, 4767, 1024, 44, 12, 1, false⟩, ⟨4767, 4799, 1024, 44, 12, 1, false⟩,
   ⟨4799, 4831, 1024, 44, 11, 1, false⟩, ⟨4831, 4863, 1024, 44, 11, 1, false⟩,
   ⟨4863, 4895, 1024, 44, 11, 1, false⟩, ⟨4895, 4943, 1024, 44, 12, 1, false⟩]
private theorem m5b_08a_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_08a_pPos m5b_08a_pNeg m5b_08a_pPosCol m5b_08a_pNegCol
      1018 1021 2560 2565 2000 3 48 1 4943 1024 4223 1024 m5b_08a_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od3_g0_21 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_08a_od3_g0 :
    OnRect 1018 1021 2560 2565 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_08a_alpha 48 1 3
        4223 1024 4943 1024) :=
  m5b_08a_gOddSeg 3 4223 1024 (by decide) 4943 1024 (by decide)
    m5b_08a_od3_g0_boxes rfl m5b_08a_od3_g0_ok

private theorem m5b_08a_od4_g0_0 :
    m5b_08a_odBoxOk 4
      ⟨3046, 3059, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od4_g0_1 :
    m5b_08a_odBoxOk 4
      ⟨3059, 3072, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od4_g0_2 :
    m5b_08a_odBoxOk 4
      ⟨3072, 3085, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od4_g0_3 :
    m5b_08a_odBoxOk 4
      ⟨3085, 3098, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od4_g0_4 :
    m5b_08a_odBoxOk 4
      ⟨3098, 3111, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od4_g0_5 :
    m5b_08a_odBoxOk 4
      ⟨3111, 3124, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od4_g0_6 :
    m5b_08a_odBoxOk 4
      ⟨3124, 3137, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_08a_od4_g0_7 :
    m5b_08a_odBoxOk 4
      ⟨3137, 3150, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private def m5b_08a_od4_g0_boxes : List OddFastBox :=
  [⟨3046, 3059, 512, 43, 10, 1, false⟩, ⟨3059, 3072, 512, 43, 11, 1, false⟩,
   ⟨3072, 3085, 512, 42, 11, 1, false⟩, ⟨3085, 3098, 512, 42, 11, 1, false⟩,
   ⟨3098, 3111, 512, 42, 11, 1, false⟩, ⟨3111, 3124, 512, 42, 11, 1, false⟩,
   ⟨3124, 3137, 512, 42, 10, 1, false⟩, ⟨3137, 3150, 512, 42, 10, 1, false⟩]
private theorem m5b_08a_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_08a_pPos m5b_08a_pNeg m5b_08a_pPosCol m5b_08a_pNegCol
      1018 1021 2560 2565 2000 4 48 1 3150 512 3046 512 m5b_08a_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_08a_od4_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_08a_od4_g0 :
    OnRect 1018 1021 2560 2565 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_08a_alpha 48 1 4
        3046 512 3150 512) :=
  m5b_08a_gOddSeg 4 3046 512 (by decide) 3150 512 (by decide)
    m5b_08a_od4_g0_boxes rfl m5b_08a_od4_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
