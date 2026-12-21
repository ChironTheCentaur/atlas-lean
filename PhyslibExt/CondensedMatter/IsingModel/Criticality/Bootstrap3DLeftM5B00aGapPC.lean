/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B00aCore

/-!
# Tile-level gap boxes for `m5b_00a` (windows the parent `pcp093` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m5b_00a_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m5b_00a_m11 m5b_00a_m12 m5b_00a_m22
      m5b_00a_m11Col m5b_00a_m12Col m5b_00a_m22Col
      m5b_00a_hsI m5b_00a_hσI m5b_00a_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1018 1021 2480 2485 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m5b_00a_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m5b_00a_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m5b_00a_m11 m5b_00a_m12 m5b_00a_m22
    m5b_00a_m11Col m5b_00a_m12Col m5b_00a_m22Col
    (by decide) (by decide) (by decide) m5b_00a_mat_ok
    m5b_00a_m11Col_ok m5b_00a_m12Col_ok m5b_00a_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m5b_00a_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m5b_00a_pPos m5b_00a_pNeg
      m5b_00a_pPosCol m5b_00a_pNegCol
      1018 1021 2480 2485 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1018 1021 2480 2485 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_00a_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m5b_00a_δ0I.Mem s35_scale
      (((2480 + 2485 - (1018 + 1021) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m5b_00a_hδI.Mem s35_scale
      (((2485 - 2480 + (1021 - 1018) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m5b_00a_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m5b_00a_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m5b_00a_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m5b_00a_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m5b_00a_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m5b_00a_psi_ok
    m5b_00a_pPosCol_ok m5b_00a_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m5b_00a_ev4_g0_0 :
    m5b_00a_evBoxOk 4
      ⟨5327, 5337, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_00a_ev4_g0_1 :
    m5b_00a_evBoxOk 4
      ⟨5337, 5347, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_00a_ev4_g0_2 :
    m5b_00a_evBoxOk 4
      ⟨5347, 5357, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_00a_ev4_g0_3 :
    m5b_00a_evBoxOk 4
      ⟨5357, 5367, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_00a_ev4_g0_4 :
    m5b_00a_evBoxOk 4
      ⟨5367, 5377, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_00a_ev4_g0_5 :
    m5b_00a_evBoxOk 4
      ⟨5377, 5387, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_00a_ev4_g0_6 :
    m5b_00a_evBoxOk 4
      ⟨5387, 5397, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_00a_ev4_g0_7 :
    m5b_00a_evBoxOk 4
      ⟨5397, 5407, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private def m5b_00a_ev4_g0_boxes : List EvenFastBox :=
  [⟨5327, 5337, 1024, 22, 7, 1⟩, ⟨5337, 5347, 1024, 22, 7, 1⟩, ⟨5347, 5357, 1024, 22, 7, 1⟩,
   ⟨5357, 5367, 1024, 22, 7, 1⟩, ⟨5367, 5377, 1024, 22, 7, 1⟩, ⟨5377, 5387, 1024, 22, 7, 1⟩,
   ⟨5387, 5397, 1024, 22, 6, 1⟩, ⟨5397, 5407, 1024, 22, 6, 1⟩]
private theorem m5b_00a_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m5b_00a_m11 m5b_00a_m12 m5b_00a_m22
      m5b_00a_m11Col m5b_00a_m12Col m5b_00a_m22Col
      m5b_00a_hsI m5b_00a_hσI m5b_00a_heI
      4 48 1 5407 1024 5327 1024 m5b_00a_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m5b_00a_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m5b_00a_ev4_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m5b_00a_ev4_g0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m5b_00a_ev4_g0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) m5b_00a_ev4_g0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) m5b_00a_ev4_g0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) m5b_00a_ev4_g0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) m5b_00a_ev4_g0_7 <|
  checkEvenSegFast_nil (by decide)

private theorem m5b_00a_ev4_g0 :
    OnRect 1018 1021 2480 2485 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m5b_00a_alpha 48 1 4
        5327 1024 5407 1024) :=
  m5b_00a_gEvenSeg 4 5327 1024 (by decide) 5407 1024 (by decide)
    m5b_00a_ev4_g0_boxes rfl m5b_00a_ev4_g0_ok

private theorem m5b_00a_od2_g0_0 :
    m5b_00a_odBoxOk 2
      ⟨969, 985, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od2_g0_1 :
    m5b_00a_odBoxOk 2
      ⟨985, 1001, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od2_g0_2 :
    m5b_00a_odBoxOk 2
      ⟨1001, 1017, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od2_g0_3 :
    m5b_00a_odBoxOk 2
      ⟨1017, 1033, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od2_g0_4 :
    m5b_00a_odBoxOk 2
      ⟨1033, 1049, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od2_g0_5 :
    m5b_00a_odBoxOk 2
      ⟨1049, 1057, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od2_g0_6 :
    m5b_00a_odBoxOk 2
      ⟨1057, 1065, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od2_g0_7 :
    m5b_00a_odBoxOk 2
      ⟨1065, 1073, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od2_g0_8 :
    m5b_00a_odBoxOk 2
      ⟨1073, 1081, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od2_g0_9 :
    m5b_00a_odBoxOk 2
      ⟨1081, 1089, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od2_g0_10 :
    m5b_00a_odBoxOk 2
      ⟨1089, 1097, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od2_g0_11 :
    m5b_00a_odBoxOk 2
      ⟨1097, 1105, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od2_g0_12 :
    m5b_00a_odBoxOk 2
      ⟨1105, 1113, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od2_g0_13 :
    m5b_00a_odBoxOk 2
      ⟨1113, 1121, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od2_g0_14 :
    m5b_00a_odBoxOk 2
      ⟨1121, 1129, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od2_g0_15 :
    m5b_00a_odBoxOk 2
      ⟨1129, 1137, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od2_g0_16 :
    m5b_00a_odBoxOk 2
      ⟨1137, 1145, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od2_g0_17 :
    m5b_00a_odBoxOk 2
      ⟨1145, 1153, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od2_g0_18 :
    m5b_00a_odBoxOk 2
      ⟨1153, 1161, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od2_g0_19 :
    m5b_00a_odBoxOk 2
      ⟨1161, 1169, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od2_g0_20 :
    m5b_00a_odBoxOk 2
      ⟨1169, 1177, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od2_g0_21 :
    m5b_00a_odBoxOk 2
      ⟨1177, 1185, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od2_g0_22 :
    m5b_00a_odBoxOk 2
      ⟨1185, 1193, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od2_g0_23 :
    m5b_00a_odBoxOk 2
      ⟨1193, 1201, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od2_g0_24 :
    m5b_00a_odBoxOk 2
      ⟨1201, 1209, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od2_g0_25 :
    m5b_00a_odBoxOk 2
      ⟨1209, 1217, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od2_g0_26 :
    m5b_00a_odBoxOk 2
      ⟨1217, 1225, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od2_g0_27 :
    m5b_00a_odBoxOk 2
      ⟨1225, 1233, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od2_g0_28 :
    m5b_00a_odBoxOk 2
      ⟨1233, 1241, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od2_g0_29 :
    m5b_00a_odBoxOk 2
      ⟨1241, 1257, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m5b_00a_od2_g0_boxes : List OddFastBox :=
  [⟨969, 985, 256, 45, 11, 1, false⟩, ⟨985, 1001, 256, 45, 11, 1, false⟩,
   ⟨1001, 1017, 256, 45, 12, 1, false⟩, ⟨1017, 1033, 256, 45, 12, 1, false⟩,
   ⟨1033, 1049, 256, 44, 13, 1, false⟩, ⟨1049, 1057, 256, 44, 10, 1, false⟩,
   ⟨1057, 1065, 256, 44, 10, 1, false⟩, ⟨1065, 1073, 256, 44, 11, 1, false⟩,
   ⟨1073, 1081, 256, 44, 11, 1, false⟩, ⟨1081, 1089, 256, 44, 11, 1, false⟩,
   ⟨1089, 1097, 256, 44, 11, 1, false⟩, ⟨1097, 1105, 256, 44, 11, 1, false⟩,
   ⟨1105, 1113, 256, 44, 12, 1, false⟩, ⟨1113, 1121, 256, 44, 12, 1, false⟩,
   ⟨1121, 1129, 256, 44, 12, 1, false⟩, ⟨1129, 1137, 256, 44, 13, 1, false⟩,
   ⟨1137, 1145, 256, 44, 13, 1, false⟩, ⟨1145, 1153, 256, 44, 14, 1, false⟩,
   ⟨1153, 1161, 256, 44, 14, 1, false⟩, ⟨1161, 1169, 256, 44, 14, 1, false⟩,
   ⟨1169, 1177, 256, 44, 13, 1, false⟩, ⟨1177, 1185, 256, 44, 12, 1, false⟩,
   ⟨1185, 1193, 256, 44, 12, 1, false⟩, ⟨1193, 1201, 256, 44, 12, 1, false⟩,
   ⟨1201, 1209, 256, 44, 11, 1, false⟩, ⟨1209, 1217, 256, 44, 11, 1, false⟩,
   ⟨1217, 1225, 256, 44, 11, 1, false⟩, ⟨1225, 1233, 256, 44, 10, 1, false⟩,
   ⟨1233, 1241, 256, 44, 10, 1, false⟩, ⟨1241, 1257, 256, 44, 12, 1, false⟩]
private theorem m5b_00a_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_00a_pPos m5b_00a_pNeg m5b_00a_pPosCol m5b_00a_pNegCol
      1018 1021 2480 2485 2000 2 48 1 1257 256 969 256 m5b_00a_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od2_g0_29 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_00a_od2_g0 :
    OnRect 1018 1021 2480 2485 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_00a_alpha 48 1 2
        969 256 1257 256) :=
  m5b_00a_gOddSeg 2 969 256 (by decide) 1257 256 (by decide)
    m5b_00a_od2_g0_boxes rfl m5b_00a_od2_g0_ok

private theorem m5b_00a_od3_g0_0 :
    m5b_00a_odBoxOk 3
      ⟨2081, 2097, 512, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_00a_od3_g0_1 :
    m5b_00a_odBoxOk 3
      ⟨2097, 2113, 512, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_00a_od3_g0_2 :
    m5b_00a_odBoxOk 3
      ⟨2113, 2129, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_00a_od3_g0_3 :
    m5b_00a_odBoxOk 3
      ⟨2129, 2145, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_00a_od3_g0_4 :
    m5b_00a_odBoxOk 3
      ⟨2145, 2161, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_00a_od3_g0_5 :
    m5b_00a_odBoxOk 3
      ⟨2161, 2177, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_00a_od3_g0_6 :
    m5b_00a_odBoxOk 3
      ⟨2177, 2193, 512, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_00a_od3_g0_7 :
    m5b_00a_odBoxOk 3
      ⟨2193, 2209, 512, 44, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_00a_od3_g0_8 :
    m5b_00a_odBoxOk 3
      ⟨2209, 2217, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_00a_od3_g0_9 :
    m5b_00a_odBoxOk 3
      ⟨2217, 2225, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_00a_od3_g0_10 :
    m5b_00a_odBoxOk 3
      ⟨2225, 2233, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_00a_od3_g0_11 :
    m5b_00a_odBoxOk 3
      ⟨2233, 2241, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_00a_od3_g0_12 :
    m5b_00a_odBoxOk 3
      ⟨2241, 2249, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_00a_od3_g0_13 :
    m5b_00a_odBoxOk 3
      ⟨2249, 2257, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_00a_od3_g0_14 :
    m5b_00a_odBoxOk 3
      ⟨2257, 2265, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_00a_od3_g0_15 :
    m5b_00a_odBoxOk 3
      ⟨2265, 2273, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_00a_od3_g0_16 :
    m5b_00a_odBoxOk 3
      ⟨2273, 2281, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_00a_od3_g0_17 :
    m5b_00a_odBoxOk 3
      ⟨2281, 2297, 512, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_00a_od3_g0_18 :
    m5b_00a_odBoxOk 3
      ⟨2297, 2313, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_00a_od3_g0_19 :
    m5b_00a_odBoxOk 3
      ⟨2313, 2321, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od3_g0_20 :
    m5b_00a_odBoxOk 3
      ⟨2321, 2337, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od3_g0_21 :
    m5b_00a_odBoxOk 3
      ⟨2337, 2353, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od3_g0_22 :
    m5b_00a_odBoxOk 3
      ⟨2353, 2369, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od3_g0_23 :
    m5b_00a_odBoxOk 3
      ⟨2369, 2385, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od3_g0_24 :
    m5b_00a_odBoxOk 3
      ⟨2385, 2401, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od3_g0_25 :
    m5b_00a_odBoxOk 3
      ⟨2401, 2425, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m5b_00a_od3_g0_boxes : List OddFastBox :=
  [⟨2081, 2097, 512, 44, 11, 1, true⟩, ⟨2097, 2113, 512, 44, 11, 1, true⟩,
   ⟨2113, 2129, 512, 44, 12, 1, true⟩, ⟨2129, 2145, 512, 44, 12, 1, true⟩,
   ⟨2145, 2161, 512, 44, 13, 1, true⟩, ⟨2161, 2177, 512, 44, 13, 1, true⟩,
   ⟨2177, 2193, 512, 44, 14, 1, true⟩, ⟨2193, 2209, 512, 44, 17, 4, true⟩,
   ⟨2209, 2217, 512, 44, 13, 1, true⟩, ⟨2217, 2225, 512, 44, 13, 1, true⟩,
   ⟨2225, 2233, 512, 44, 13, 1, true⟩, ⟨2233, 2241, 512, 44, 13, 1, true⟩,
   ⟨2241, 2249, 512, 44, 13, 1, true⟩, ⟨2249, 2257, 512, 44, 13, 1, true⟩,
   ⟨2257, 2265, 512, 44, 13, 1, true⟩, ⟨2265, 2273, 512, 44, 13, 1, true⟩,
   ⟨2273, 2281, 512, 44, 12, 1, true⟩, ⟨2281, 2297, 512, 44, 15, 4, true⟩,
   ⟨2297, 2313, 512, 44, 13, 1, true⟩, ⟨2313, 2321, 512, 44, 11, 1, false⟩,
   ⟨2321, 2337, 512, 44, 15, 1, false⟩, ⟨2337, 2353, 512, 44, 12, 1, false⟩,
   ⟨2353, 2369, 512, 44, 11, 1, false⟩, ⟨2369, 2385, 512, 44, 11, 1, false⟩,
   ⟨2385, 2401, 512, 44, 11, 1, false⟩, ⟨2401, 2425, 512, 44, 12, 1, false⟩]
private theorem m5b_00a_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_00a_pPos m5b_00a_pNeg m5b_00a_pPosCol m5b_00a_pNegCol
      1018 1021 2480 2485 2000 3 48 1 2425 512 2081 512 m5b_00a_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od3_g0_25 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_00a_od3_g0 :
    OnRect 1018 1021 2480 2485 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_00a_alpha 48 1 3
        2081 512 2425 512) :=
  m5b_00a_gOddSeg 3 2081 512 (by decide) 2425 512 (by decide)
    m5b_00a_od3_g0_boxes rfl m5b_00a_od3_g0_ok

private theorem m5b_00a_od4_g0_0 :
    m5b_00a_odBoxOk 4
      ⟨6077, 6103, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_g0_1 :
    m5b_00a_odBoxOk 4
      ⟨6103, 6129, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_g0_2 :
    m5b_00a_odBoxOk 4
      ⟨6129, 6155, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_g0_3 :
    m5b_00a_odBoxOk 4
      ⟨6155, 6181, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_g0_4 :
    m5b_00a_odBoxOk 4
      ⟨6181, 6207, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_g0_5 :
    m5b_00a_odBoxOk 4
      ⟨6207, 6233, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_g0_6 :
    m5b_00a_odBoxOk 4
      ⟨6233, 6259, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_g0_7 :
    m5b_00a_odBoxOk 4
      ⟨6259, 6285, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private def m5b_00a_od4_g0_boxes : List OddFastBox :=
  [⟨6077, 6103, 1024, 43, 10, 1, false⟩, ⟨6103, 6129, 1024, 43, 11, 1, false⟩,
   ⟨6129, 6155, 1024, 43, 11, 1, false⟩, ⟨6155, 6181, 1024, 42, 11, 1, false⟩,
   ⟨6181, 6207, 1024, 42, 11, 1, false⟩, ⟨6207, 6233, 1024, 42, 11, 1, false⟩,
   ⟨6233, 6259, 1024, 42, 11, 1, false⟩, ⟨6259, 6285, 1024, 42, 10, 1, false⟩]
private theorem m5b_00a_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_00a_pPos m5b_00a_pNeg m5b_00a_pPosCol m5b_00a_pNegCol
      1018 1021 2480 2485 2000 4 48 1 6285 1024 6077 1024 m5b_00a_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od4_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_00a_od4_g0 :
    OnRect 1018 1021 2480 2485 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_00a_alpha 48 1 4
        6077 1024 6285 1024) :=
  m5b_00a_gOddSeg 4 6077 1024 (by decide) 6285 1024 (by decide)
    m5b_00a_od4_g0_boxes rfl m5b_00a_od4_g0_ok

private theorem m5b_00a_od5_g0_0 :
    m5b_00a_odBoxOk 5
      ⟨1655, 1665, 256, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_00a_od5_g0_1 :
    m5b_00a_odBoxOk 5
      ⟨1665, 1670, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od5_g0_2 :
    m5b_00a_odBoxOk 5
      ⟨1670, 1675, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od5_g0_3 :
    m5b_00a_odBoxOk 5
      ⟨1675, 1680, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od5_g0_4 :
    m5b_00a_odBoxOk 5
      ⟨1680, 1685, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od5_g0_5 :
    m5b_00a_odBoxOk 5
      ⟨1685, 1690, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od5_g0_6 :
    m5b_00a_odBoxOk 5
      ⟨1690, 1695, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od5_g0_7 :
    m5b_00a_odBoxOk 5
      ⟨1695, 1700, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od5_g0_8 :
    m5b_00a_odBoxOk 5
      ⟨1700, 1705, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od5_g0_9 :
    m5b_00a_odBoxOk 5
      ⟨1705, 1710, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od5_g0_10 :
    m5b_00a_odBoxOk 5
      ⟨1710, 1715, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od5_g0_11 :
    m5b_00a_odBoxOk 5
      ⟨1715, 1720, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od5_g0_12 :
    m5b_00a_odBoxOk 5
      ⟨1720, 1725, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od5_g0_13 :
    m5b_00a_odBoxOk 5
      ⟨1725, 1730, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od5_g0_14 :
    m5b_00a_odBoxOk 5
      ⟨1730, 1735, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private def m5b_00a_od5_g0_boxes : List OddFastBox :=
  [⟨1655, 1665, 256, 42, 13, 1, true⟩, ⟨1665, 1670, 256, 42, 11, 1, false⟩,
   ⟨1670, 1675, 256, 42, 11, 1, false⟩, ⟨1675, 1680, 256, 42, 11, 1, false⟩,
   ⟨1680, 1685, 256, 42, 11, 1, false⟩, ⟨1685, 1690, 256, 42, 11, 1, false⟩,
   ⟨1690, 1695, 256, 42, 11, 1, false⟩, ⟨1695, 1700, 256, 42, 11, 1, false⟩,
   ⟨1700, 1705, 256, 42, 11, 1, false⟩, ⟨1705, 1710, 256, 42, 11, 1, false⟩,
   ⟨1710, 1715, 256, 42, 11, 1, false⟩, ⟨1715, 1720, 256, 42, 11, 1, false⟩,
   ⟨1720, 1725, 256, 42, 10, 1, false⟩, ⟨1725, 1730, 256, 42, 10, 1, false⟩,
   ⟨1730, 1735, 256, 42, 10, 1, false⟩]
private theorem m5b_00a_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_00a_pPos m5b_00a_pNeg m5b_00a_pPosCol m5b_00a_pNegCol
      1018 1021 2480 2485 2000 5 48 1 1735 256 1655 256 m5b_00a_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_00a_od5_g0_14 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_00a_od5_g0 :
    OnRect 1018 1021 2480 2485 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_00a_alpha 48 1 5
        1655 256 1735 256) :=
  m5b_00a_gOddSeg 5 1655 256 (by decide) 1735 256 (by decide)
    m5b_00a_od5_g0_boxes rfl m5b_00a_od5_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
