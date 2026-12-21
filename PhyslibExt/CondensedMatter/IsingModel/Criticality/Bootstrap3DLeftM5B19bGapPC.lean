/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B19bCore

/-!
# Tile-level gap boxes for `m5b_19b` (windows the parent `pcp039` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m5b_19b_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m5b_19b_m11 m5b_19b_m12 m5b_19b_m22
      m5b_19b_m11Col m5b_19b_m12Col m5b_19b_m22Col
      m5b_19b_hsI m5b_19b_hσI m5b_19b_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1021 1024 2495 2500 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m5b_19b_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m5b_19b_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m5b_19b_m11 m5b_19b_m12 m5b_19b_m22
    m5b_19b_m11Col m5b_19b_m12Col m5b_19b_m22Col
    (by decide) (by decide) (by decide) m5b_19b_mat_ok
    m5b_19b_m11Col_ok m5b_19b_m12Col_ok m5b_19b_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m5b_19b_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m5b_19b_pPos m5b_19b_pNeg
      m5b_19b_pPosCol m5b_19b_pNegCol
      1021 1024 2495 2500 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1021 1024 2495 2500 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_19b_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m5b_19b_δ0I.Mem s35_scale
      (((2495 + 2500 - (1021 + 1024) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m5b_19b_hδI.Mem s35_scale
      (((2500 - 2495 + (1024 - 1021) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m5b_19b_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m5b_19b_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m5b_19b_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m5b_19b_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m5b_19b_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m5b_19b_psi_ok
    m5b_19b_pPosCol_ok m5b_19b_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m5b_19b_ev4_g0_0 :
    m5b_19b_evBoxOk 4
      ⟨640, 641, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m5b_19b_ev4_g0_1 :
    m5b_19b_evBoxOk 4
      ⟨641, 642, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private def m5b_19b_ev4_g0_boxes : List EvenFastBox :=
  [⟨640, 641, 128, 22, 6, 1⟩, ⟨641, 642, 128, 22, 5, 1⟩]
private theorem m5b_19b_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m5b_19b_m11 m5b_19b_m12 m5b_19b_m22
      m5b_19b_m11Col m5b_19b_m12Col m5b_19b_m22Col
      m5b_19b_hsI m5b_19b_hσI m5b_19b_heI
      4 48 1 642 128 640 128 m5b_19b_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m5b_19b_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m5b_19b_ev4_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem m5b_19b_ev4_g0 :
    OnRect 1021 1024 2495 2500 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m5b_19b_alpha 48 1 4
        640 128 642 128) :=
  m5b_19b_gEvenSeg 4 640 128 (by decide) 642 128 (by decide)
    m5b_19b_ev4_g0_boxes rfl m5b_19b_ev4_g0_ok

private theorem m5b_19b_ev4_g1_0 :
    m5b_19b_evBoxOk 4
      ⟨1329, 1332, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_19b_ev4_g1_1 :
    m5b_19b_evBoxOk 4
      ⟨1332, 1335, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_19b_ev4_g1_2 :
    m5b_19b_evBoxOk 4
      ⟨1335, 1338, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_19b_ev4_g1_3 :
    m5b_19b_evBoxOk 4
      ⟨1338, 1341, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_19b_ev4_g1_4 :
    m5b_19b_evBoxOk 4
      ⟨1341, 1344, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_19b_ev4_g1_5 :
    m5b_19b_evBoxOk 4
      ⟨1344, 1347, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_19b_ev4_g1_6 :
    m5b_19b_evBoxOk 4
      ⟨1347, 1350, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m5b_19b_ev4_g1_7 :
    m5b_19b_evBoxOk 4
      ⟨1350, 1353, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private def m5b_19b_ev4_g1_boxes : List EvenFastBox :=
  [⟨1329, 1332, 256, 22, 7, 1⟩, ⟨1332, 1335, 256, 22, 7, 1⟩, ⟨1335, 1338, 256, 22, 7, 1⟩,
   ⟨1338, 1341, 256, 22, 7, 1⟩, ⟨1341, 1344, 256, 22, 7, 1⟩, ⟨1344, 1347, 256, 22, 7, 1⟩,
   ⟨1347, 1350, 256, 22, 7, 1⟩, ⟨1350, 1353, 256, 22, 7, 1⟩]
private theorem m5b_19b_ev4_g1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m5b_19b_m11 m5b_19b_m12 m5b_19b_m22
      m5b_19b_m11Col m5b_19b_m12Col m5b_19b_m22Col
      m5b_19b_hsI m5b_19b_hσI m5b_19b_heI
      4 48 1 1353 256 1329 256 m5b_19b_ev4_g1_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m5b_19b_ev4_g1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m5b_19b_ev4_g1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m5b_19b_ev4_g1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m5b_19b_ev4_g1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) m5b_19b_ev4_g1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) m5b_19b_ev4_g1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) m5b_19b_ev4_g1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) m5b_19b_ev4_g1_7 <|
  checkEvenSegFast_nil (by decide)

private theorem m5b_19b_ev4_g1 :
    OnRect 1021 1024 2495 2500 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m5b_19b_alpha 48 1 4
        1329 256 1353 256) :=
  m5b_19b_gEvenSeg 4 1329 256 (by decide) 1353 256 (by decide)
    m5b_19b_ev4_g1_boxes rfl m5b_19b_ev4_g1_ok

private theorem m5b_19b_od2_g0_0 :
    m5b_19b_odBoxOk 2
      ⟨59, 60, 16, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_1 :
    m5b_19b_odBoxOk 2
      ⟨60, 61, 16, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_2 :
    m5b_19b_odBoxOk 2
      ⟨61, 62, 16, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_3 :
    m5b_19b_odBoxOk 2
      ⟨62, 63, 16, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_4 :
    m5b_19b_odBoxOk 2
      ⟨63, 64, 16, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_5 :
    m5b_19b_odBoxOk 2
      ⟨128, 129, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_6 :
    m5b_19b_odBoxOk 2
      ⟨129, 130, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_7 :
    m5b_19b_odBoxOk 2
      ⟨130, 131, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_8 :
    m5b_19b_odBoxOk 2
      ⟨131, 132, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_9 :
    m5b_19b_odBoxOk 2
      ⟨132, 133, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_10 :
    m5b_19b_odBoxOk 2
      ⟨133, 134, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_11 :
    m5b_19b_odBoxOk 2
      ⟨134, 135, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_12 :
    m5b_19b_odBoxOk 2
      ⟨135, 136, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_13 :
    m5b_19b_odBoxOk 2
      ⟨136, 137, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_14 :
    m5b_19b_odBoxOk 2
      ⟨137, 138, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_15 :
    m5b_19b_odBoxOk 2
      ⟨138, 139, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_16 :
    m5b_19b_odBoxOk 2
      ⟨139, 140, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_17 :
    m5b_19b_odBoxOk 2
      ⟨280, 281, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_18 :
    m5b_19b_odBoxOk 2
      ⟨281, 282, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_19 :
    m5b_19b_odBoxOk 2
      ⟨282, 283, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_20 :
    m5b_19b_odBoxOk 2
      ⟨283, 284, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_21 :
    m5b_19b_odBoxOk 2
      ⟨284, 285, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_22 :
    m5b_19b_odBoxOk 2
      ⟨285, 286, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_23 :
    m5b_19b_odBoxOk 2
      ⟨572, 573, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_24 :
    m5b_19b_odBoxOk 2
      ⟨573, 574, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_25 :
    m5b_19b_odBoxOk 2
      ⟨574, 575, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_26 :
    m5b_19b_odBoxOk 2
      ⟨575, 576, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_27 :
    m5b_19b_odBoxOk 2
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_28 :
    m5b_19b_odBoxOk 2
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_29 :
    m5b_19b_odBoxOk 2
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_30 :
    m5b_19b_odBoxOk 2
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_31 :
    m5b_19b_odBoxOk 2
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_32 :
    m5b_19b_odBoxOk 2
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_33 :
    m5b_19b_odBoxOk 2
      ⟨291, 292, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_34 :
    m5b_19b_odBoxOk 2
      ⟨292, 293, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_35 :
    m5b_19b_odBoxOk 2
      ⟨293, 294, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_36 :
    m5b_19b_odBoxOk 2
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_37 :
    m5b_19b_odBoxOk 2
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_38 :
    m5b_19b_odBoxOk 2
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_39 :
    m5b_19b_odBoxOk 2
      ⟨297, 299, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_40 :
    m5b_19b_odBoxOk 2
      ⟨299, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_41 :
    m5b_19b_odBoxOk 2
      ⟨301, 303, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_42 :
    m5b_19b_odBoxOk 2
      ⟨303, 305, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_43 :
    m5b_19b_odBoxOk 2
      ⟨305, 307, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_44 :
    m5b_19b_odBoxOk 2
      ⟨307, 309, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_45 :
    m5b_19b_odBoxOk 2
      ⟨309, 311, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od2_g0_46 :
    m5b_19b_odBoxOk 2
      ⟨311, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m5b_19b_od2_g0_boxes : List OddFastBox :=
  [⟨59, 60, 16, 45, 12, 1, false⟩, ⟨60, 61, 16, 45, 12, 1, false⟩, ⟨61, 62, 16, 45, 12, 1, false⟩,
   ⟨62, 63, 16, 45, 12, 1, false⟩, ⟨63, 64, 16, 45, 13, 1, false⟩,
   ⟨128, 129, 32, 44, 10, 1, false⟩, ⟨129, 130, 32, 44, 10, 1, false⟩,
   ⟨130, 131, 32, 44, 10, 1, false⟩, ⟨131, 132, 32, 44, 11, 1, false⟩,
   ⟨132, 133, 32, 44, 11, 1, false⟩, ⟨133, 134, 32, 44, 11, 1, false⟩,
   ⟨134, 135, 32, 44, 11, 1, false⟩, ⟨135, 136, 32, 44, 11, 1, false⟩,
   ⟨136, 137, 32, 44, 12, 1, false⟩, ⟨137, 138, 32, 44, 12, 1, false⟩,
   ⟨138, 139, 32, 44, 12, 1, false⟩, ⟨139, 140, 32, 44, 14, 1, false⟩,
   ⟨280, 281, 64, 44, 12, 1, false⟩, ⟨281, 282, 64, 44, 12, 1, false⟩,
   ⟨282, 283, 64, 44, 13, 1, false⟩, ⟨283, 284, 64, 44, 13, 1, false⟩,
   ⟨284, 285, 64, 44, 14, 1, false⟩, ⟨285, 286, 64, 44, 14, 1, false⟩,
   ⟨572, 573, 128, 44, 14, 1, false⟩, ⟨573, 574, 128, 44, 14, 1, false⟩,
   ⟨574, 575, 128, 44, 14, 1, false⟩, ⟨575, 576, 128, 44, 14, 1, false⟩,
   ⟨576, 577, 128, 44, 14, 1, false⟩, ⟨577, 578, 128, 44, 14, 1, false⟩,
   ⟨578, 579, 128, 44, 14, 1, false⟩, ⟨579, 580, 128, 44, 14, 1, false⟩,
   ⟨580, 581, 128, 44, 14, 1, false⟩, ⟨581, 582, 128, 44, 14, 1, false⟩,
   ⟨291, 292, 64, 44, 15, 1, false⟩, ⟨292, 293, 64, 44, 14, 1, false⟩,
   ⟨293, 294, 64, 44, 13, 1, false⟩, ⟨294, 295, 64, 44, 12, 1, false⟩,
   ⟨295, 296, 64, 44, 12, 1, false⟩, ⟨296, 297, 64, 44, 12, 1, false⟩,
   ⟨297, 299, 64, 44, 13, 1, false⟩, ⟨299, 301, 64, 44, 12, 1, false⟩,
   ⟨301, 303, 64, 44, 11, 1, false⟩, ⟨303, 305, 64, 44, 11, 1, false⟩,
   ⟨305, 307, 64, 44, 11, 1, false⟩, ⟨307, 309, 64, 44, 10, 1, false⟩,
   ⟨309, 311, 64, 44, 10, 1, false⟩, ⟨311, 315, 64, 44, 12, 1, false⟩]
private theorem m5b_19b_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_19b_pPos m5b_19b_pNeg m5b_19b_pPosCol m5b_19b_pNegCol
      1021 1024 2495 2500 2000 2 48 1 315 64 59 16 m5b_19b_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od2_g0_46 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_19b_od2_g0 :
    OnRect 1021 1024 2495 2500 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_19b_alpha 48 1 2
        59 16 315 64) :=
  m5b_19b_gOddSeg 2 59 16 (by decide) 315 64 (by decide)
    m5b_19b_od2_g0_boxes rfl m5b_19b_od2_g0_ok

private theorem m5b_19b_od3_g0_0 :
    m5b_19b_odBoxOk 3
      ⟨4147, 4179, 1024, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_g0_1 :
    m5b_19b_odBoxOk 3
      ⟨4179, 4211, 1024, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_g0_2 :
    m5b_19b_odBoxOk 3
      ⟨4211, 4243, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_g0_3 :
    m5b_19b_odBoxOk 3
      ⟨4243, 4275, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_g0_4 :
    m5b_19b_odBoxOk 3
      ⟨4275, 4307, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_g0_5 :
    m5b_19b_odBoxOk 3
      ⟨4307, 4339, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_g0_6 :
    m5b_19b_odBoxOk 3
      ⟨4339, 4371, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_g0_7 :
    m5b_19b_odBoxOk 3
      ⟨4371, 4387, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_g0_8 :
    m5b_19b_odBoxOk 3
      ⟨4387, 4403, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_g0_9 :
    m5b_19b_odBoxOk 3
      ⟨4403, 4419, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_g0_10 :
    m5b_19b_odBoxOk 3
      ⟨4419, 4435, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_g0_11 :
    m5b_19b_odBoxOk 3
      ⟨4435, 4451, 1024, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_g0_12 :
    m5b_19b_odBoxOk 3
      ⟨4451, 4467, 1024, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_g0_13 :
    m5b_19b_odBoxOk 3
      ⟨4467, 4475, 1024, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_g0_14 :
    m5b_19b_odBoxOk 3
      ⟨4475, 4483, 1024, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_g0_15 :
    m5b_19b_odBoxOk 3
      ⟨4483, 4491, 1024, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_g0_16 :
    m5b_19b_odBoxOk 3
      ⟨4491, 4499, 1024, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_g0_17 :
    m5b_19b_odBoxOk 3
      ⟨4499, 4507, 1024, 44, 16, 5, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_g0_18 :
    m5b_19b_odBoxOk 3
      ⟨4507, 4515, 1024, 44, 16, 5, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_g0_19 :
    m5b_19b_odBoxOk 3
      ⟨4515, 4523, 1024, 44, 15, 5, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_g0_20 :
    m5b_19b_odBoxOk 3
      ⟨4523, 4531, 1024, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_g0_21 :
    m5b_19b_odBoxOk 3
      ⟨4531, 4539, 1024, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_g0_22 :
    m5b_19b_odBoxOk 3
      ⟨4539, 4547, 1024, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_g0_23 :
    m5b_19b_odBoxOk 3
      ⟨4547, 4563, 1024, 44, 15, 5, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_g0_24 :
    m5b_19b_odBoxOk 3
      ⟨4563, 4579, 1024, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_g0_25 :
    m5b_19b_odBoxOk 3
      ⟨4579, 4595, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_g0_26 :
    m5b_19b_odBoxOk 3
      ⟨4595, 4611, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_g0_27 :
    m5b_19b_odBoxOk 3
      ⟨4611, 4627, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_g0_28 :
    m5b_19b_odBoxOk 3
      ⟨4627, 4643, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_g0_29 :
    m5b_19b_odBoxOk 3
      ⟨4643, 4659, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_g0_30 :
    m5b_19b_odBoxOk 3
      ⟨4659, 4675, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_g0_31 :
    m5b_19b_odBoxOk 3
      ⟨4675, 4691, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_g0_32 :
    m5b_19b_odBoxOk 3
      ⟨4691, 4723, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_g0_33 :
    m5b_19b_odBoxOk 3
      ⟨4723, 4755, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_g0_34 :
    m5b_19b_odBoxOk 3
      ⟨4755, 4787, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_g0_35 :
    m5b_19b_odBoxOk 3
      ⟨4787, 4819, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_g0_36 :
    m5b_19b_odBoxOk 3
      ⟨4819, 4851, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od3_g0_37 :
    m5b_19b_odBoxOk 3
      ⟨4851, 4883, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private def m5b_19b_od3_g0_boxes : List OddFastBox :=
  [⟨4147, 4179, 1024, 44, 11, 1, true⟩, ⟨4179, 4211, 1024, 44, 11, 1, true⟩,
   ⟨4211, 4243, 1024, 44, 12, 1, true⟩, ⟨4243, 4275, 1024, 44, 12, 1, true⟩,
   ⟨4275, 4307, 1024, 44, 12, 1, true⟩, ⟨4307, 4339, 1024, 44, 13, 1, true⟩,
   ⟨4339, 4371, 1024, 44, 14, 1, true⟩, ⟨4371, 4387, 1024, 44, 13, 1, true⟩,
   ⟨4387, 4403, 1024, 44, 13, 1, true⟩, ⟨4403, 4419, 1024, 44, 13, 1, true⟩,
   ⟨4419, 4435, 1024, 44, 14, 1, true⟩, ⟨4435, 4451, 1024, 44, 15, 1, true⟩,
   ⟨4451, 4467, 1024, 44, 16, 4, true⟩, ⟨4467, 4475, 1024, 44, 15, 1, true⟩,
   ⟨4475, 4483, 1024, 44, 14, 4, true⟩, ⟨4483, 4491, 1024, 44, 15, 4, true⟩,
   ⟨4491, 4499, 1024, 44, 16, 4, true⟩, ⟨4499, 4507, 1024, 44, 16, 5, true⟩,
   ⟨4507, 4515, 1024, 44, 16, 5, true⟩, ⟨4515, 4523, 1024, 44, 15, 5, true⟩,
   ⟨4523, 4531, 1024, 44, 15, 4, true⟩, ⟨4531, 4539, 1024, 44, 14, 4, true⟩,
   ⟨4539, 4547, 1024, 44, 15, 1, true⟩, ⟨4547, 4563, 1024, 44, 15, 5, true⟩,
   ⟨4563, 4579, 1024, 44, 15, 1, true⟩, ⟨4579, 4595, 1024, 44, 13, 1, true⟩,
   ⟨4595, 4611, 1024, 44, 13, 1, true⟩, ⟨4611, 4627, 1024, 44, 13, 1, false⟩,
   ⟨4627, 4643, 1024, 44, 12, 1, false⟩, ⟨4643, 4659, 1024, 44, 12, 1, false⟩,
   ⟨4659, 4675, 1024, 44, 12, 1, false⟩, ⟨4675, 4691, 1024, 44, 11, 1, false⟩,
   ⟨4691, 4723, 1024, 44, 13, 1, false⟩, ⟨4723, 4755, 1024, 44, 12, 1, false⟩,
   ⟨4755, 4787, 1024, 44, 11, 1, false⟩, ⟨4787, 4819, 1024, 44, 11, 1, false⟩,
   ⟨4819, 4851, 1024, 44, 11, 1, false⟩, ⟨4851, 4883, 1024, 44, 10, 1, false⟩]
private theorem m5b_19b_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_19b_pPos m5b_19b_pNeg m5b_19b_pPosCol m5b_19b_pNegCol
      1021 1024 2495 2500 2000 3 48 1 4883 1024 4147 1024 m5b_19b_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od3_g0_37 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_19b_od3_g0 :
    OnRect 1021 1024 2495 2500 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_19b_alpha 48 1 3
        4147 1024 4883 1024) :=
  m5b_19b_gOddSeg 3 4147 1024 (by decide) 4883 1024 (by decide)
    m5b_19b_od3_g0_boxes rfl m5b_19b_od3_g0_ok

private theorem m5b_19b_od4_g0_0 :
    m5b_19b_odBoxOk 4
      ⟨3027, 3044, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od4_g0_1 :
    m5b_19b_odBoxOk 4
      ⟨3044, 3061, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od4_g0_2 :
    m5b_19b_odBoxOk 4
      ⟨6122, 6139, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od4_g0_3 :
    m5b_19b_odBoxOk 4
      ⟨6139, 6156, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od4_g0_4 :
    m5b_19b_odBoxOk 4
      ⟨6156, 6173, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od4_g0_5 :
    m5b_19b_odBoxOk 4
      ⟨6173, 6190, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od4_g0_6 :
    m5b_19b_odBoxOk 4
      ⟨6190, 6207, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od4_g0_7 :
    m5b_19b_odBoxOk 4
      ⟨6207, 6224, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od4_g0_8 :
    m5b_19b_odBoxOk 4
      ⟨6224, 6241, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od4_g0_9 :
    m5b_19b_odBoxOk 4
      ⟨6241, 6258, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od4_g0_10 :
    m5b_19b_odBoxOk 4
      ⟨3129, 3146, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od4_g0_11 :
    m5b_19b_odBoxOk 4
      ⟨3146, 3163, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private def m5b_19b_od4_g0_boxes : List OddFastBox :=
  [⟨3027, 3044, 512, 43, 11, 1, false⟩, ⟨3044, 3061, 512, 43, 13, 1, false⟩,
   ⟨6122, 6139, 1024, 43, 11, 1, false⟩, ⟨6139, 6156, 1024, 43, 12, 1, false⟩,
   ⟨6156, 6173, 1024, 42, 13, 1, false⟩, ⟨6173, 6190, 1024, 42, 14, 1, false⟩,
   ⟨6190, 6207, 1024, 42, 13, 1, false⟩, ⟨6207, 6224, 1024, 42, 12, 1, false⟩,
   ⟨6224, 6241, 1024, 42, 12, 1, false⟩, ⟨6241, 6258, 1024, 42, 11, 1, false⟩,
   ⟨3129, 3146, 512, 42, 12, 1, false⟩, ⟨3146, 3163, 512, 42, 11, 1, false⟩]
private theorem m5b_19b_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_19b_pPos m5b_19b_pNeg m5b_19b_pPosCol m5b_19b_pNegCol
      1021 1024 2495 2500 2000 4 48 1 3163 512 3027 512 m5b_19b_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od4_g0_11 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_19b_od4_g0 :
    OnRect 1021 1024 2495 2500 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_19b_alpha 48 1 4
        3027 512 3163 512) :=
  m5b_19b_gOddSeg 4 3027 512 (by decide) 3163 512 (by decide)
    m5b_19b_od4_g0_boxes rfl m5b_19b_od4_g0_ok

private theorem m5b_19b_od5_g0_0 :
    m5b_19b_odBoxOk 5
      ⟨6567, 6597, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od5_g0_1 :
    m5b_19b_odBoxOk 5
      ⟨6597, 6627, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od5_g0_2 :
    m5b_19b_odBoxOk 5
      ⟨6627, 6657, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od5_g0_3 :
    m5b_19b_odBoxOk 5
      ⟨6657, 6672, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od5_g0_4 :
    m5b_19b_odBoxOk 5
      ⟨6672, 6687, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od5_g0_5 :
    m5b_19b_odBoxOk 5
      ⟨6687, 6702, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od5_g0_6 :
    m5b_19b_odBoxOk 5
      ⟨6702, 6717, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od5_g0_7 :
    m5b_19b_odBoxOk 5
      ⟨6717, 6732, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od5_g0_8 :
    m5b_19b_odBoxOk 5
      ⟨6732, 6747, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od5_g0_9 :
    m5b_19b_odBoxOk 5
      ⟨6747, 6762, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od5_g0_10 :
    m5b_19b_odBoxOk 5
      ⟨6762, 6777, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od5_g0_11 :
    m5b_19b_odBoxOk 5
      ⟨6777, 6792, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od5_g0_12 :
    m5b_19b_odBoxOk 5
      ⟨6792, 6807, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od5_g0_13 :
    m5b_19b_odBoxOk 5
      ⟨6807, 6822, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od5_g0_14 :
    m5b_19b_odBoxOk 5
      ⟨6822, 6837, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od5_g0_15 :
    m5b_19b_odBoxOk 5
      ⟨6837, 6852, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od5_g0_16 :
    m5b_19b_odBoxOk 5
      ⟨6852, 6867, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od5_g0_17 :
    m5b_19b_odBoxOk 5
      ⟨6867, 6882, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od5_g0_18 :
    m5b_19b_odBoxOk 5
      ⟨6882, 6897, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od5_g0_19 :
    m5b_19b_odBoxOk 5
      ⟨6897, 6927, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od5_g0_20 :
    m5b_19b_odBoxOk 5
      ⟨6927, 6957, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od5_g0_21 :
    m5b_19b_odBoxOk 5
      ⟨6957, 6987, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od5_g0_22 :
    m5b_19b_odBoxOk 5
      ⟨6987, 7017, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od5_g0_23 :
    m5b_19b_odBoxOk 5
      ⟨7017, 7047, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private def m5b_19b_od5_g0_boxes : List OddFastBox :=
  [⟨6567, 6597, 1024, 42, 11, 1, true⟩, ⟨6597, 6627, 1024, 42, 11, 1, true⟩,
   ⟨6627, 6657, 1024, 42, 11, 1, true⟩, ⟨6657, 6672, 1024, 42, 11, 1, false⟩,
   ⟨6672, 6687, 1024, 42, 11, 1, false⟩, ⟨6687, 6702, 1024, 42, 11, 1, false⟩,
   ⟨6702, 6717, 1024, 42, 11, 1, false⟩, ⟨6717, 6732, 1024, 42, 11, 1, false⟩,
   ⟨6732, 6747, 1024, 42, 11, 1, false⟩, ⟨6747, 6762, 1024, 42, 11, 1, false⟩,
   ⟨6762, 6777, 1024, 42, 11, 1, false⟩, ⟨6777, 6792, 1024, 42, 11, 1, false⟩,
   ⟨6792, 6807, 1024, 42, 11, 1, false⟩, ⟨6807, 6822, 1024, 42, 11, 1, false⟩,
   ⟨6822, 6837, 1024, 42, 11, 1, false⟩, ⟨6837, 6852, 1024, 42, 11, 1, false⟩,
   ⟨6852, 6867, 1024, 42, 11, 1, false⟩, ⟨6867, 6882, 1024, 42, 11, 1, false⟩,
   ⟨6882, 6897, 1024, 42, 11, 1, false⟩, ⟨6897, 6927, 1024, 42, 13, 1, false⟩,
   ⟨6927, 6957, 1024, 42, 12, 1, false⟩, ⟨6957, 6987, 1024, 42, 11, 1, false⟩,
   ⟨6987, 7017, 1024, 42, 11, 1, false⟩, ⟨7017, 7047, 1024, 42, 11, 1, false⟩]
private theorem m5b_19b_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_19b_pPos m5b_19b_pNeg m5b_19b_pPosCol m5b_19b_pNegCol
      1021 1024 2495 2500 2000 5 48 1 7047 1024 6567 1024 m5b_19b_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od5_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od5_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od5_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od5_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od5_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od5_g0_23 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_19b_od5_g0 :
    OnRect 1021 1024 2495 2500 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_19b_alpha 48 1 5
        6567 1024 7047 1024) :=
  m5b_19b_gOddSeg 5 6567 1024 (by decide) 7047 1024 (by decide)
    m5b_19b_od5_g0_boxes rfl m5b_19b_od5_g0_ok

private theorem m5b_19b_od7_g0_0 :
    m5b_19b_odBoxOk 7
      ⟨535, 537, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od7_g0_1 :
    m5b_19b_odBoxOk 7
      ⟨537, 539, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od7_g0_2 :
    m5b_19b_odBoxOk 7
      ⟨539, 541, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od7_g0_3 :
    m5b_19b_odBoxOk 7
      ⟨541, 543, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
private def m5b_19b_od7_g0_boxes : List OddFastBox :=
  [⟨535, 537, 64, 40, 11, 1, true⟩, ⟨537, 539, 64, 40, 11, 1, true⟩,
   ⟨539, 541, 64, 40, 11, 1, true⟩, ⟨541, 543, 64, 40, 11, 1, true⟩]
private theorem m5b_19b_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_19b_pPos m5b_19b_pNeg m5b_19b_pPosCol m5b_19b_pNegCol
      1021 1024 2495 2500 2000 7 48 1 543 64 535 64 m5b_19b_od7_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od7_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od7_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od7_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od7_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_19b_od7_g0 :
    OnRect 1021 1024 2495 2500 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_19b_alpha 48 1 7
        535 64 543 64) :=
  m5b_19b_gOddSeg 7 535 64 (by decide) 543 64 (by decide)
    m5b_19b_od7_g0_boxes rfl m5b_19b_od7_g0_ok

private theorem m5b_19b_od8_g0_0 :
    m5b_19b_odBoxOk 8
      ⟨10331, 10359, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_g0_1 :
    m5b_19b_odBoxOk 8
      ⟨10359, 10387, 1024, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_g0_2 :
    m5b_19b_odBoxOk 8
      ⟨10387, 10415, 1024, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_g0_3 :
    m5b_19b_odBoxOk 8
      ⟨10415, 10443, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
private def m5b_19b_od8_g0_boxes : List OddFastBox :=
  [⟨10331, 10359, 1024, 38, 11, 1, false⟩, ⟨10359, 10387, 1024, 38, 12, 1, false⟩,
   ⟨10387, 10415, 1024, 38, 12, 1, false⟩, ⟨10415, 10443, 1024, 38, 11, 1, false⟩]
private theorem m5b_19b_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_19b_pPos m5b_19b_pNeg m5b_19b_pPosCol m5b_19b_pNegCol
      1021 1024 2495 2500 2000 8 48 1 10443 1024 10331 1024 m5b_19b_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od8_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od8_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_19b_od8_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_19b_od8_g0 :
    OnRect 1021 1024 2495 2500 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_19b_alpha 48 1 8
        10331 1024 10443 1024) :=
  m5b_19b_gOddSeg 8 10331 1024 (by decide) 10443 1024 (by decide)
    m5b_19b_od8_g0_boxes rfl m5b_19b_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
