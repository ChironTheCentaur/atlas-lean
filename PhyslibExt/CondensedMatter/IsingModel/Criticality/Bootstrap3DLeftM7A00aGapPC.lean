/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A00aCore

/-!
# Tile-level gap boxes for `m7a_00a` (windows the parent `pcp119` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7a_00a_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7a_00a_m11 m7a_00a_m12 m7a_00a_m22
      m7a_00a_m11Col m7a_00a_m12Col m7a_00a_m22Col
      m7a_00a_hsI m7a_00a_hσI m7a_00a_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1024 1027 2400 2405 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7a_00a_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_00a_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7a_00a_m11 m7a_00a_m12 m7a_00a_m22
    m7a_00a_m11Col m7a_00a_m12Col m7a_00a_m22Col
    (by decide) (by decide) (by decide) m7a_00a_mat_ok
    m7a_00a_m11Col_ok m7a_00a_m12Col_ok m7a_00a_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7a_00a_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7a_00a_pPos m7a_00a_pNeg
      m7a_00a_pPosCol m7a_00a_pNegCol
      1024 1027 2400 2405 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1024 1027 2400 2405 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_00a_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7a_00a_δ0I.Mem s35_scale
      (((2400 + 2405 - (1024 + 1027) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7a_00a_hδI.Mem s35_scale
      (((2405 - 2400 + (1027 - 1024) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_00a_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_00a_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7a_00a_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7a_00a_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_00a_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7a_00a_psi_ok
    m7a_00a_pPosCol_ok m7a_00a_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7a_00a_od2_g0_0 :
    m7a_00a_odBoxOk 2
      ⟨833, 841, 256, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_1 :
    m7a_00a_odBoxOk 2
      ⟨841, 849, 256, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_2 :
    m7a_00a_odBoxOk 2
      ⟨849, 857, 256, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_3 :
    m7a_00a_odBoxOk 2
      ⟨857, 865, 256, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_4 :
    m7a_00a_odBoxOk 2
      ⟨865, 869, 256, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_5 :
    m7a_00a_odBoxOk 2
      ⟨869, 873, 256, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_6 :
    m7a_00a_odBoxOk 2
      ⟨873, 877, 256, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_7 :
    m7a_00a_odBoxOk 2
      ⟨877, 881, 256, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_8 :
    m7a_00a_odBoxOk 2
      ⟨881, 885, 256, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_9 :
    m7a_00a_odBoxOk 2
      ⟨885, 889, 256, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_10 :
    m7a_00a_odBoxOk 2
      ⟨889, 893, 256, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_11 :
    m7a_00a_odBoxOk 2
      ⟨893, 897, 256, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_12 :
    m7a_00a_odBoxOk 2
      ⟨897, 899, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_13 :
    m7a_00a_odBoxOk 2
      ⟨899, 903, 256, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_14 :
    m7a_00a_odBoxOk 2
      ⟨903, 907, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_15 :
    m7a_00a_odBoxOk 2
      ⟨907, 911, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_16 :
    m7a_00a_odBoxOk 2
      ⟨911, 915, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_17 :
    m7a_00a_odBoxOk 2
      ⟨915, 919, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_18 :
    m7a_00a_odBoxOk 2
      ⟨919, 923, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_19 :
    m7a_00a_odBoxOk 2
      ⟨923, 927, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_20 :
    m7a_00a_odBoxOk 2
      ⟨927, 931, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_21 :
    m7a_00a_odBoxOk 2
      ⟨931, 935, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_22 :
    m7a_00a_odBoxOk 2
      ⟨935, 943, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_23 :
    m7a_00a_odBoxOk 2
      ⟨943, 951, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_24 :
    m7a_00a_odBoxOk 2
      ⟨951, 959, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_25 :
    m7a_00a_odBoxOk 2
      ⟨959, 967, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_26 :
    m7a_00a_odBoxOk 2
      ⟨967, 975, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_27 :
    m7a_00a_odBoxOk 2
      ⟨975, 983, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_28 :
    m7a_00a_odBoxOk 2
      ⟨983, 991, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_29 :
    m7a_00a_odBoxOk 2
      ⟨991, 999, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_30 :
    m7a_00a_odBoxOk 2
      ⟨999, 1007, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_31 :
    m7a_00a_odBoxOk 2
      ⟨1007, 1015, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_32 :
    m7a_00a_odBoxOk 2
      ⟨1015, 1023, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_33 :
    m7a_00a_odBoxOk 2
      ⟨1023, 1031, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_34 :
    m7a_00a_odBoxOk 2
      ⟨1031, 1039, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_35 :
    m7a_00a_odBoxOk 2
      ⟨1039, 1047, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_36 :
    m7a_00a_odBoxOk 2
      ⟨1047, 1055, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_37 :
    m7a_00a_odBoxOk 2
      ⟨1055, 1063, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_38 :
    m7a_00a_odBoxOk 2
      ⟨1063, 1071, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_39 :
    m7a_00a_odBoxOk 2
      ⟨1071, 1079, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_40 :
    m7a_00a_odBoxOk 2
      ⟨1079, 1087, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_41 :
    m7a_00a_odBoxOk 2
      ⟨1087, 1095, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_42 :
    m7a_00a_odBoxOk 2
      ⟨1095, 1103, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_43 :
    m7a_00a_odBoxOk 2
      ⟨1103, 1111, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_44 :
    m7a_00a_odBoxOk 2
      ⟨1111, 1119, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_45 :
    m7a_00a_odBoxOk 2
      ⟨1119, 1127, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_46 :
    m7a_00a_odBoxOk 2
      ⟨1127, 1135, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_47 :
    m7a_00a_odBoxOk 2
      ⟨1135, 1151, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od2_g0_48 :
    m7a_00a_odBoxOk 2
      ⟨1151, 1157, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private def m7a_00a_od2_g0_boxes : List OddFastBox :=
  [⟨833, 841, 256, 45, 12, 1, true⟩, ⟨841, 849, 256, 45, 13, 1, true⟩,
   ⟨849, 857, 256, 45, 13, 1, true⟩, ⟨857, 865, 256, 45, 15, 1, true⟩,
   ⟨865, 869, 256, 45, 13, 1, true⟩, ⟨869, 873, 256, 45, 14, 1, true⟩,
   ⟨873, 877, 256, 45, 15, 1, true⟩, ⟨877, 881, 256, 45, 15, 1, true⟩,
   ⟨881, 885, 256, 45, 15, 1, true⟩, ⟨885, 889, 256, 45, 15, 1, true⟩,
   ⟨889, 893, 256, 45, 15, 1, true⟩, ⟨893, 897, 256, 45, 15, 1, true⟩,
   ⟨897, 899, 256, 45, 13, 1, false⟩, ⟨899, 903, 256, 45, 15, 1, false⟩,
   ⟨903, 907, 256, 45, 14, 1, false⟩, ⟨907, 911, 256, 45, 13, 1, false⟩,
   ⟨911, 915, 256, 45, 13, 1, false⟩, ⟨915, 919, 256, 45, 13, 1, false⟩,
   ⟨919, 923, 256, 45, 13, 1, false⟩, ⟨923, 927, 256, 45, 12, 1, false⟩,
   ⟨927, 931, 256, 45, 12, 1, false⟩, ⟨931, 935, 256, 45, 12, 1, false⟩,
   ⟨935, 943, 256, 45, 13, 1, false⟩, ⟨943, 951, 256, 45, 13, 1, false⟩,
   ⟨951, 959, 256, 45, 12, 1, false⟩, ⟨959, 967, 256, 45, 12, 1, false⟩,
   ⟨967, 975, 256, 45, 12, 1, false⟩, ⟨975, 983, 256, 45, 11, 1, false⟩,
   ⟨983, 991, 256, 45, 11, 1, false⟩, ⟨991, 999, 256, 45, 11, 1, false⟩,
   ⟨999, 1007, 256, 45, 11, 1, false⟩, ⟨1007, 1015, 256, 45, 11, 1, false⟩,
   ⟨1015, 1023, 256, 45, 11, 1, false⟩, ⟨1023, 1031, 256, 45, 11, 1, false⟩,
   ⟨1031, 1039, 256, 44, 11, 1, false⟩, ⟨1039, 1047, 256, 44, 11, 1, false⟩,
   ⟨1047, 1055, 256, 44, 11, 1, false⟩, ⟨1055, 1063, 256, 44, 11, 1, false⟩,
   ⟨1063, 1071, 256, 44, 11, 1, false⟩, ⟨1071, 1079, 256, 44, 11, 1, false⟩,
   ⟨1079, 1087, 256, 44, 11, 1, false⟩, ⟨1087, 1095, 256, 44, 11, 1, false⟩,
   ⟨1095, 1103, 256, 44, 11, 1, false⟩, ⟨1103, 1111, 256, 44, 11, 1, false⟩,
   ⟨1111, 1119, 256, 44, 11, 1, false⟩, ⟨1119, 1127, 256, 44, 11, 1, false⟩,
   ⟨1127, 1135, 256, 44, 11, 1, false⟩, ⟨1135, 1151, 256, 44, 13, 1, false⟩,
   ⟨1151, 1157, 256, 44, 10, 1, false⟩]
private theorem m7a_00a_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_00a_pPos m7a_00a_pNeg m7a_00a_pPosCol m7a_00a_pNegCol
      1024 1027 2400 2405 2000 2 48 1 1157 256 833 256 m7a_00a_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od2_g0_48 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_00a_od2_g0 :
    OnRect 1024 1027 2400 2405 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_00a_alpha 48 1 2
        833 256 1157 256) :=
  m7a_00a_gOddSeg 2 833 256 (by decide) 1157 256 (by decide)
    m7a_00a_od2_g0_boxes rfl m7a_00a_od2_g0_ok

private theorem m7a_00a_od3_g0_0 :
    m7a_00a_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_00a_od3_g0_1 :
    m7a_00a_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_00a_od3_g0_2 :
    m7a_00a_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_00a_od3_g0_3 :
    m7a_00a_odBoxOk 3
      ⟨139, 140, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_00a_od3_g0_4 :
    m7a_00a_odBoxOk 3
      ⟨140, 141, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_00a_od3_g0_5 :
    m7a_00a_odBoxOk 3
      ⟨141, 142, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_00a_od3_g0_6 :
    m7a_00a_odBoxOk 3
      ⟨142, 143, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_00a_od3_g0_7 :
    m7a_00a_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_00a_od3_g0_8 :
    m7a_00a_odBoxOk 3
      ⟨287, 288, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_00a_od3_g0_9 :
    m7a_00a_odBoxOk 3
      ⟨288, 289, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od3_g0_10 :
    m7a_00a_odBoxOk 3
      ⟨289, 290, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od3_g0_11 :
    m7a_00a_odBoxOk 3
      ⟨290, 291, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od3_g0_12 :
    m7a_00a_odBoxOk 3
      ⟨291, 292, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od3_g0_13 :
    m7a_00a_odBoxOk 3
      ⟨292, 293, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od3_g0_14 :
    m7a_00a_odBoxOk 3
      ⟨293, 294, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od3_g0_15 :
    m7a_00a_odBoxOk 3
      ⟨294, 295, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od3_g0_16 :
    m7a_00a_odBoxOk 3
      ⟨295, 296, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od3_g0_17 :
    m7a_00a_odBoxOk 3
      ⟨296, 297, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od3_g0_18 :
    m7a_00a_odBoxOk 3
      ⟨297, 298, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od3_g0_19 :
    m7a_00a_odBoxOk 3
      ⟨298, 299, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od3_g0_20 :
    m7a_00a_odBoxOk 3
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od3_g0_21 :
    m7a_00a_odBoxOk 3
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od3_g0_22 :
    m7a_00a_odBoxOk 3
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od3_g0_23 :
    m7a_00a_odBoxOk 3
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od3_g0_24 :
    m7a_00a_odBoxOk 3
      ⟨303, 305, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od3_g0_25 :
    m7a_00a_odBoxOk 3
      ⟨305, 307, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od3_g0_26 :
    m7a_00a_odBoxOk 3
      ⟨307, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od3_g0_27 :
    m7a_00a_odBoxOk 3
      ⟨309, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od3_g0_28 :
    m7a_00a_odBoxOk 3
      ⟨311, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od3_g0_29 :
    m7a_00a_odBoxOk 3
      ⟨313, 315, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od3_g0_30 :
    m7a_00a_odBoxOk 3
      ⟨315, 317, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od3_g0_31 :
    m7a_00a_odBoxOk 3
      ⟨317, 319, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def m7a_00a_od3_g0_boxes : List OddFastBox :=
  [⟨136, 137, 32, 44, 12, 1, true⟩, ⟨137, 138, 32, 44, 12, 1, true⟩,
   ⟨138, 139, 32, 44, 12, 1, true⟩, ⟨139, 140, 32, 44, 13, 1, true⟩,
   ⟨140, 141, 32, 44, 13, 1, true⟩, ⟨141, 142, 32, 44, 14, 1, true⟩,
   ⟨142, 143, 32, 44, 15, 4, true⟩, ⟨286, 287, 64, 44, 13, 1, true⟩,
   ⟨287, 288, 64, 44, 13, 1, true⟩, ⟨288, 289, 64, 44, 15, 1, false⟩,
   ⟨289, 290, 64, 44, 16, 1, false⟩, ⟨290, 291, 64, 44, 16, 1, false⟩,
   ⟨291, 292, 64, 44, 16, 1, false⟩, ⟨292, 293, 64, 44, 15, 1, false⟩,
   ⟨293, 294, 64, 44, 14, 1, false⟩, ⟨294, 295, 64, 44, 14, 1, false⟩,
   ⟨295, 296, 64, 44, 14, 1, false⟩, ⟨296, 297, 64, 44, 13, 1, false⟩,
   ⟨297, 298, 64, 44, 13, 1, false⟩, ⟨298, 299, 64, 44, 13, 1, false⟩,
   ⟨299, 300, 64, 44, 12, 1, false⟩, ⟨300, 301, 64, 44, 12, 1, false⟩,
   ⟨301, 302, 64, 44, 12, 1, false⟩, ⟨302, 303, 64, 44, 12, 1, false⟩,
   ⟨303, 305, 64, 44, 14, 1, false⟩, ⟨305, 307, 64, 44, 13, 1, false⟩,
   ⟨307, 309, 64, 44, 12, 1, false⟩, ⟨309, 311, 64, 44, 12, 1, false⟩,
   ⟨311, 313, 64, 44, 12, 1, false⟩, ⟨313, 315, 64, 44, 11, 1, false⟩,
   ⟨315, 317, 64, 44, 11, 1, false⟩, ⟨317, 319, 64, 44, 11, 1, false⟩]
private theorem m7a_00a_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_00a_pPos m7a_00a_pNeg m7a_00a_pPosCol m7a_00a_pNegCol
      1024 1027 2400 2405 2000 3 48 1 319 64 136 32 m7a_00a_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od3_g0_31 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_00a_od3_g0 :
    OnRect 1024 1027 2400 2405 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_00a_alpha 48 1 3
        136 32 319 64) :=
  m7a_00a_gOddSeg 3 136 32 (by decide) 319 64 (by decide)
    m7a_00a_od3_g0_boxes rfl m7a_00a_od3_g0_ok

private theorem m7a_00a_od5_g0_0 :
    m7a_00a_odBoxOk 5
      ⟨3281, 3293, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_00a_od5_g0_1 :
    m7a_00a_odBoxOk 5
      ⟨3293, 3305, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_00a_od5_g0_2 :
    m7a_00a_odBoxOk 5
      ⟨3305, 3317, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_00a_od5_g0_3 :
    m7a_00a_odBoxOk 5
      ⟨3317, 3329, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_00a_od5_g0_4 :
    m7a_00a_odBoxOk 5
      ⟨3329, 3341, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od5_g0_5 :
    m7a_00a_odBoxOk 5
      ⟨3341, 3353, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od5_g0_6 :
    m7a_00a_odBoxOk 5
      ⟨3353, 3365, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_00a_od5_g0_7 :
    m7a_00a_odBoxOk 5
      ⟨3365, 3377, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private def m7a_00a_od5_g0_boxes : List OddFastBox :=
  [⟨3281, 3293, 512, 42, 12, 1, true⟩, ⟨3293, 3305, 512, 42, 12, 1, true⟩,
   ⟨3305, 3317, 512, 42, 12, 1, true⟩, ⟨3317, 3329, 512, 42, 12, 1, true⟩,
   ⟨3329, 3341, 512, 42, 12, 1, false⟩, ⟨3341, 3353, 512, 42, 12, 1, false⟩,
   ⟨3353, 3365, 512, 42, 11, 1, false⟩, ⟨3365, 3377, 512, 42, 11, 1, false⟩]
private theorem m7a_00a_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_00a_pPos m7a_00a_pNeg m7a_00a_pPosCol m7a_00a_pNegCol
      1024 1027 2400 2405 2000 5 48 1 3377 512 3281 512 m7a_00a_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_00a_od5_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_00a_od5_g0 :
    OnRect 1024 1027 2400 2405 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_00a_alpha 48 1 5
        3281 512 3377 512) :=
  m7a_00a_gOddSeg 5 3281 512 (by decide) 3377 512 (by decide)
    m7a_00a_od5_g0_boxes rfl m7a_00a_od5_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
