/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A03aCore

/-!
# Tile-level gap boxes for `m7a_03a` (windows the parent `pcp082` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7a_03a_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7a_03a_m11 m7a_03a_m12 m7a_03a_m22
      m7a_03a_m11Col m7a_03a_m12Col m7a_03a_m22Col
      m7a_03a_hsI m7a_03a_hσI m7a_03a_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1024 1027 2430 2435 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7a_03a_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_03a_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7a_03a_m11 m7a_03a_m12 m7a_03a_m22
    m7a_03a_m11Col m7a_03a_m12Col m7a_03a_m22Col
    (by decide) (by decide) (by decide) m7a_03a_mat_ok
    m7a_03a_m11Col_ok m7a_03a_m12Col_ok m7a_03a_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7a_03a_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7a_03a_pPos m7a_03a_pNeg
      m7a_03a_pPosCol m7a_03a_pNegCol
      1024 1027 2430 2435 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1024 1027 2430 2435 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_03a_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7a_03a_δ0I.Mem s35_scale
      (((2430 + 2435 - (1024 + 1027) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7a_03a_hδI.Mem s35_scale
      (((2435 - 2430 + (1027 - 1024) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_03a_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_03a_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7a_03a_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7a_03a_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_03a_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7a_03a_psi_ok
    m7a_03a_pPosCol_ok m7a_03a_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7a_03a_od0_g0_0 :
    m7a_03a_odBoxOk 0
      ⟨192, 193, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private def m7a_03a_od0_g0_boxes : List OddFastBox :=
  [⟨192, 193, 64, 45, 10, 1, false⟩]
private theorem m7a_03a_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_03a_pPos m7a_03a_pNeg m7a_03a_pPosCol m7a_03a_pNegCol
      1024 1027 2430 2435 2000 0 48 1 193 64 192 64 m7a_03a_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_03a_od0_g0 :
    OnRect 1024 1027 2430 2435 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_03a_alpha 48 1 0
        192 64 193 64) :=
  m7a_03a_gOddSeg 0 192 64 (by decide) 193 64 (by decide)
    m7a_03a_od0_g0_boxes rfl m7a_03a_od0_g0_ok

private theorem m7a_03a_od1_g0_0 :
    m7a_03a_odBoxOk 1
      ⟨128, 129, 64, 46, 12, 1, true⟩ = true := by
  decide +kernel
private def m7a_03a_od1_g0_boxes : List OddFastBox :=
  [⟨128, 129, 64, 46, 12, 1, true⟩]
private theorem m7a_03a_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_03a_pPos m7a_03a_pNeg m7a_03a_pPosCol m7a_03a_pNegCol
      1024 1027 2430 2435 2000 1 48 1 129 64 128 64 m7a_03a_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od1_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_03a_od1_g0 :
    OnRect 1024 1027 2430 2435 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_03a_alpha 48 1 1
        128 64 129 64) :=
  m7a_03a_gOddSeg 1 128 64 (by decide) 129 64 (by decide)
    m7a_03a_od1_g0_boxes rfl m7a_03a_od1_g0_ok

private theorem m7a_03a_od2_g0_0 :
    m7a_03a_odBoxOk 2
      ⟨833, 841, 256, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_1 :
    m7a_03a_odBoxOk 2
      ⟨841, 849, 256, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_2 :
    m7a_03a_odBoxOk 2
      ⟨849, 857, 256, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_3 :
    m7a_03a_odBoxOk 2
      ⟨857, 865, 256, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_4 :
    m7a_03a_odBoxOk 2
      ⟨865, 869, 256, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_5 :
    m7a_03a_odBoxOk 2
      ⟨869, 873, 256, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_6 :
    m7a_03a_odBoxOk 2
      ⟨873, 877, 256, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_7 :
    m7a_03a_odBoxOk 2
      ⟨877, 881, 256, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_8 :
    m7a_03a_odBoxOk 2
      ⟨881, 885, 256, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_9 :
    m7a_03a_odBoxOk 2
      ⟨885, 889, 256, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_10 :
    m7a_03a_odBoxOk 2
      ⟨889, 893, 256, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_11 :
    m7a_03a_odBoxOk 2
      ⟨893, 897, 256, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_12 :
    m7a_03a_odBoxOk 2
      ⟨897, 899, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_13 :
    m7a_03a_odBoxOk 2
      ⟨899, 901, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_14 :
    m7a_03a_odBoxOk 2
      ⟨901, 905, 256, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_15 :
    m7a_03a_odBoxOk 2
      ⟨905, 909, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_16 :
    m7a_03a_odBoxOk 2
      ⟨909, 913, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_17 :
    m7a_03a_odBoxOk 2
      ⟨913, 917, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_18 :
    m7a_03a_odBoxOk 2
      ⟨917, 921, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_19 :
    m7a_03a_odBoxOk 2
      ⟨921, 925, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_20 :
    m7a_03a_odBoxOk 2
      ⟨925, 929, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_21 :
    m7a_03a_odBoxOk 2
      ⟨929, 933, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_22 :
    m7a_03a_odBoxOk 2
      ⟨933, 941, 256, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_23 :
    m7a_03a_odBoxOk 2
      ⟨941, 949, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_24 :
    m7a_03a_odBoxOk 2
      ⟨949, 957, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_25 :
    m7a_03a_odBoxOk 2
      ⟨957, 965, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_26 :
    m7a_03a_odBoxOk 2
      ⟨965, 973, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_27 :
    m7a_03a_odBoxOk 2
      ⟨973, 981, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_28 :
    m7a_03a_odBoxOk 2
      ⟨981, 989, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_29 :
    m7a_03a_odBoxOk 2
      ⟨989, 997, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_30 :
    m7a_03a_odBoxOk 2
      ⟨997, 1005, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_31 :
    m7a_03a_odBoxOk 2
      ⟨1005, 1013, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_32 :
    m7a_03a_odBoxOk 2
      ⟨1013, 1021, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_33 :
    m7a_03a_odBoxOk 2
      ⟨1021, 1029, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_34 :
    m7a_03a_odBoxOk 2
      ⟨1029, 1037, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_35 :
    m7a_03a_odBoxOk 2
      ⟨1037, 1045, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_36 :
    m7a_03a_odBoxOk 2
      ⟨1045, 1053, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_37 :
    m7a_03a_odBoxOk 2
      ⟨1053, 1061, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_38 :
    m7a_03a_odBoxOk 2
      ⟨1061, 1069, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_39 :
    m7a_03a_odBoxOk 2
      ⟨1069, 1077, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_40 :
    m7a_03a_odBoxOk 2
      ⟨1077, 1085, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_41 :
    m7a_03a_odBoxOk 2
      ⟨1085, 1093, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_42 :
    m7a_03a_odBoxOk 2
      ⟨1093, 1101, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_43 :
    m7a_03a_odBoxOk 2
      ⟨1101, 1109, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_44 :
    m7a_03a_odBoxOk 2
      ⟨1109, 1117, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_45 :
    m7a_03a_odBoxOk 2
      ⟨1117, 1125, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_46 :
    m7a_03a_odBoxOk 2
      ⟨1125, 1133, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_47 :
    m7a_03a_odBoxOk 2
      ⟨1133, 1141, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_48 :
    m7a_03a_odBoxOk 2
      ⟨1141, 1149, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_49 :
    m7a_03a_odBoxOk 2
      ⟨1149, 1157, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od2_g0_50 :
    m7a_03a_odBoxOk 2
      ⟨1157, 1173, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private def m7a_03a_od2_g0_boxes : List OddFastBox :=
  [⟨833, 841, 256, 45, 12, 1, true⟩, ⟨841, 849, 256, 45, 13, 1, true⟩,
   ⟨849, 857, 256, 45, 13, 1, true⟩, ⟨857, 865, 256, 45, 15, 1, true⟩,
   ⟨865, 869, 256, 45, 13, 1, true⟩, ⟨869, 873, 256, 45, 14, 1, true⟩,
   ⟨873, 877, 256, 45, 15, 1, true⟩, ⟨877, 881, 256, 45, 15, 1, true⟩,
   ⟨881, 885, 256, 45, 16, 1, true⟩, ⟨885, 889, 256, 45, 16, 1, true⟩,
   ⟨889, 893, 256, 45, 15, 1, true⟩, ⟨893, 897, 256, 45, 15, 1, true⟩,
   ⟨897, 899, 256, 45, 13, 1, false⟩, ⟨899, 901, 256, 45, 13, 1, false⟩,
   ⟨901, 905, 256, 45, 15, 1, false⟩, ⟨905, 909, 256, 45, 14, 1, false⟩,
   ⟨909, 913, 256, 45, 13, 1, false⟩, ⟨913, 917, 256, 45, 13, 1, false⟩,
   ⟨917, 921, 256, 45, 13, 1, false⟩, ⟨921, 925, 256, 45, 13, 1, false⟩,
   ⟨925, 929, 256, 45, 12, 1, false⟩, ⟨929, 933, 256, 45, 12, 1, false⟩,
   ⟨933, 941, 256, 45, 15, 1, false⟩, ⟨941, 949, 256, 45, 13, 1, false⟩,
   ⟨949, 957, 256, 45, 13, 1, false⟩, ⟨957, 965, 256, 45, 12, 1, false⟩,
   ⟨965, 973, 256, 45, 12, 1, false⟩, ⟨973, 981, 256, 45, 12, 1, false⟩,
   ⟨981, 989, 256, 45, 11, 1, false⟩, ⟨989, 997, 256, 45, 11, 1, false⟩,
   ⟨997, 1005, 256, 45, 11, 1, false⟩, ⟨1005, 1013, 256, 45, 11, 1, false⟩,
   ⟨1013, 1021, 256, 45, 11, 1, false⟩, ⟨1021, 1029, 256, 45, 11, 1, false⟩,
   ⟨1029, 1037, 256, 44, 11, 1, false⟩, ⟨1037, 1045, 256, 44, 11, 1, false⟩,
   ⟨1045, 1053, 256, 44, 11, 1, false⟩, ⟨1053, 1061, 256, 44, 11, 1, false⟩,
   ⟨1061, 1069, 256, 44, 11, 1, false⟩, ⟨1069, 1077, 256, 44, 11, 1, false⟩,
   ⟨1077, 1085, 256, 44, 11, 1, false⟩, ⟨1085, 1093, 256, 44, 11, 1, false⟩,
   ⟨1093, 1101, 256, 44, 11, 1, false⟩, ⟨1101, 1109, 256, 44, 11, 1, false⟩,
   ⟨1109, 1117, 256, 44, 11, 1, false⟩, ⟨1117, 1125, 256, 44, 11, 1, false⟩,
   ⟨1125, 1133, 256, 44, 11, 1, false⟩, ⟨1133, 1141, 256, 44, 11, 1, false⟩,
   ⟨1141, 1149, 256, 44, 11, 1, false⟩, ⟨1149, 1157, 256, 44, 11, 1, false⟩,
   ⟨1157, 1173, 256, 44, 13, 1, false⟩]
private theorem m7a_03a_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_03a_pPos m7a_03a_pNeg m7a_03a_pPosCol m7a_03a_pNegCol
      1024 1027 2430 2435 2000 2 48 1 1173 256 833 256 m7a_03a_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od2_g0_50 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_03a_od2_g0 :
    OnRect 1024 1027 2430 2435 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_03a_alpha 48 1 2
        833 256 1173 256) :=
  m7a_03a_gOddSeg 2 833 256 (by decide) 1173 256 (by decide)
    m7a_03a_od2_g0_boxes rfl m7a_03a_od2_g0_ok

private theorem m7a_03a_od3_g0_0 :
    m7a_03a_odBoxOk 3
      ⟨4343, 4375, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_03a_od3_g0_1 :
    m7a_03a_odBoxOk 3
      ⟨4375, 4407, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_03a_od3_g0_2 :
    m7a_03a_odBoxOk 3
      ⟨4407, 4439, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_03a_od3_g0_3 :
    m7a_03a_odBoxOk 3
      ⟨4439, 4471, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_03a_od3_g0_4 :
    m7a_03a_odBoxOk 3
      ⟨4471, 4503, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_03a_od3_g0_5 :
    m7a_03a_odBoxOk 3
      ⟨4503, 4535, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_03a_od3_g0_6 :
    m7a_03a_odBoxOk 3
      ⟨4535, 4567, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_03a_od3_g0_7 :
    m7a_03a_odBoxOk 3
      ⟨4567, 4599, 1024, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_03a_od3_g0_8 :
    m7a_03a_odBoxOk 3
      ⟨4599, 4615, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_03a_od3_g0_9 :
    m7a_03a_odBoxOk 3
      ⟨4615, 4631, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od3_g0_10 :
    m7a_03a_odBoxOk 3
      ⟨4631, 4647, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od3_g0_11 :
    m7a_03a_odBoxOk 3
      ⟨4647, 4663, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od3_g0_12 :
    m7a_03a_odBoxOk 3
      ⟨4663, 4679, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od3_g0_13 :
    m7a_03a_odBoxOk 3
      ⟨4679, 4695, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od3_g0_14 :
    m7a_03a_odBoxOk 3
      ⟨4695, 4711, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od3_g0_15 :
    m7a_03a_odBoxOk 3
      ⟨4711, 4727, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od3_g0_16 :
    m7a_03a_odBoxOk 3
      ⟨4727, 4743, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od3_g0_17 :
    m7a_03a_odBoxOk 3
      ⟨4743, 4759, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od3_g0_18 :
    m7a_03a_odBoxOk 3
      ⟨4759, 4775, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od3_g0_19 :
    m7a_03a_odBoxOk 3
      ⟨4775, 4791, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od3_g0_20 :
    m7a_03a_odBoxOk 3
      ⟨4791, 4807, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od3_g0_21 :
    m7a_03a_odBoxOk 3
      ⟨4807, 4823, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od3_g0_22 :
    m7a_03a_odBoxOk 3
      ⟨4823, 4855, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od3_g0_23 :
    m7a_03a_odBoxOk 3
      ⟨4855, 4887, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od3_g0_24 :
    m7a_03a_odBoxOk 3
      ⟨4887, 4919, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od3_g0_25 :
    m7a_03a_odBoxOk 3
      ⟨4919, 4951, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od3_g0_26 :
    m7a_03a_odBoxOk 3
      ⟨4951, 4983, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od3_g0_27 :
    m7a_03a_odBoxOk 3
      ⟨4983, 5015, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od3_g0_28 :
    m7a_03a_odBoxOk 3
      ⟨5015, 5047, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_03a_od3_g0_29 :
    m7a_03a_odBoxOk 3
      ⟨5047, 5095, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m7a_03a_od3_g0_boxes : List OddFastBox :=
  [⟨4343, 4375, 1024, 44, 12, 1, true⟩, ⟨4375, 4407, 1024, 44, 12, 1, true⟩,
   ⟨4407, 4439, 1024, 44, 12, 1, true⟩, ⟨4439, 4471, 1024, 44, 12, 1, true⟩,
   ⟨4471, 4503, 1024, 44, 13, 1, true⟩, ⟨4503, 4535, 1024, 44, 14, 1, true⟩,
   ⟨4535, 4567, 1024, 44, 14, 1, true⟩, ⟨4567, 4599, 1024, 44, 14, 4, true⟩,
   ⟨4599, 4615, 1024, 44, 13, 1, true⟩, ⟨4615, 4631, 1024, 44, 14, 1, false⟩,
   ⟨4631, 4647, 1024, 44, 14, 1, false⟩, ⟨4647, 4663, 1024, 44, 14, 1, false⟩,
   ⟨4663, 4679, 1024, 44, 13, 1, false⟩, ⟨4679, 4695, 1024, 44, 13, 1, false⟩,
   ⟨4695, 4711, 1024, 44, 13, 1, false⟩, ⟨4711, 4727, 1024, 44, 13, 1, false⟩,
   ⟨4727, 4743, 1024, 44, 13, 1, false⟩, ⟨4743, 4759, 1024, 44, 12, 1, false⟩,
   ⟨4759, 4775, 1024, 44, 12, 1, false⟩, ⟨4775, 4791, 1024, 44, 12, 1, false⟩,
   ⟨4791, 4807, 1024, 44, 12, 1, false⟩, ⟨4807, 4823, 1024, 44, 12, 1, false⟩,
   ⟨4823, 4855, 1024, 44, 14, 1, false⟩, ⟨4855, 4887, 1024, 44, 13, 1, false⟩,
   ⟨4887, 4919, 1024, 44, 12, 1, false⟩, ⟨4919, 4951, 1024, 44, 12, 1, false⟩,
   ⟨4951, 4983, 1024, 44, 12, 1, false⟩, ⟨4983, 5015, 1024, 44, 11, 1, false⟩,
   ⟨5015, 5047, 1024, 44, 11, 1, false⟩, ⟨5047, 5095, 1024, 44, 12, 1, false⟩]
private theorem m7a_03a_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_03a_pPos m7a_03a_pNeg m7a_03a_pPosCol m7a_03a_pNegCol
      1024 1027 2430 2435 2000 3 48 1 5095 1024 4343 1024 m7a_03a_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_03a_od3_g0_29 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_03a_od3_g0 :
    OnRect 1024 1027 2430 2435 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_03a_alpha 48 1 3
        4343 1024 5095 1024) :=
  m7a_03a_gOddSeg 3 4343 1024 (by decide) 5095 1024 (by decide)
    m7a_03a_od3_g0_boxes rfl m7a_03a_od3_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
