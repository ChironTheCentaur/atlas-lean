/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba09bbaCore

/-!
# Tile-level gap boxes for `m7ba_09bba` (windows the parent `pcp019` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7ba_09bba_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7ba_09bba_m11 m7ba_09bba_m12 m7ba_09bba_m22
      m7ba_09bba_m11Col m7ba_09bba_m12Col m7ba_09bba_m22Col
      m7ba_09bba_hsI m7ba_09bba_hσI m7ba_09bba_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2057 2060 5170 5175 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7ba_09bba_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7ba_09bba_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7ba_09bba_m11 m7ba_09bba_m12 m7ba_09bba_m22
    m7ba_09bba_m11Col m7ba_09bba_m12Col m7ba_09bba_m22Col
    (by decide) (by decide) (by decide) m7ba_09bba_mat_ok
    m7ba_09bba_m11Col_ok m7ba_09bba_m12Col_ok m7ba_09bba_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7ba_09bba_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7ba_09bba_pPos m7ba_09bba_pNeg
      m7ba_09bba_pPosCol m7ba_09bba_pNegCol
      2057 2060 5170 5175 4000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2057 2060 5170 5175 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7ba_09bba_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7ba_09bba_δ0I.Mem s35_scale
      (((5170 + 5175 - (2057 + 2060) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7ba_09bba_hδI.Mem s35_scale
      (((5175 - 5170 + (2060 - 2057) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7ba_09bba_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7ba_09bba_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7ba_09bba_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7ba_09bba_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7ba_09bba_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7ba_09bba_psi_ok
    m7ba_09bba_pPosCol_ok m7ba_09bba_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7ba_09bba_ev4_g0_0 :
    m7ba_09bba_evBoxOk 4
      ⟨5461, 5473, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_ev4_g0_1 :
    m7ba_09bba_evBoxOk 4
      ⟨5473, 5485, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_ev4_g0_2 :
    m7ba_09bba_evBoxOk 4
      ⟨5485, 5497, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_ev4_g0_3 :
    m7ba_09bba_evBoxOk 4
      ⟨5497, 5509, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_ev4_g0_4 :
    m7ba_09bba_evBoxOk 4
      ⟨5509, 5521, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_ev4_g0_5 :
    m7ba_09bba_evBoxOk 4
      ⟨5521, 5533, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_ev4_g0_6 :
    m7ba_09bba_evBoxOk 4
      ⟨5533, 5545, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_ev4_g0_7 :
    m7ba_09bba_evBoxOk 4
      ⟨5545, 5557, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private def m7ba_09bba_ev4_g0_boxes : List EvenFastBox :=
  [⟨5461, 5473, 1024, 22, 7, 1⟩, ⟨5473, 5485, 1024, 22, 7, 1⟩, ⟨5485, 5497, 1024, 22, 7, 1⟩,
   ⟨5497, 5509, 1024, 22, 7, 1⟩, ⟨5509, 5521, 1024, 22, 7, 1⟩, ⟨5521, 5533, 1024, 22, 7, 1⟩,
   ⟨5533, 5545, 1024, 22, 6, 1⟩, ⟨5545, 5557, 1024, 22, 6, 1⟩]
private theorem m7ba_09bba_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m7ba_09bba_m11 m7ba_09bba_m12 m7ba_09bba_m22
      m7ba_09bba_m11Col m7ba_09bba_m12Col m7ba_09bba_m22Col
      m7ba_09bba_hsI m7ba_09bba_hσI m7ba_09bba_heI
      4 48 1 5557 1024 5461 1024 m7ba_09bba_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m7ba_09bba_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m7ba_09bba_ev4_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m7ba_09bba_ev4_g0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m7ba_09bba_ev4_g0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) m7ba_09bba_ev4_g0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) m7ba_09bba_ev4_g0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) m7ba_09bba_ev4_g0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) m7ba_09bba_ev4_g0_7 <|
  checkEvenSegFast_nil (by decide)

private theorem m7ba_09bba_ev4_g0 :
    OnRect 2057 2060 5170 5175 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7ba_09bba_alpha 48 1 4
        5461 1024 5557 1024) :=
  m7ba_09bba_gEvenSeg 4 5461 1024 (by decide) 5557 1024 (by decide)
    m7ba_09bba_ev4_g0_boxes rfl m7ba_09bba_ev4_g0_ok

private theorem m7ba_09bba_od2_g0_0 :
    m7ba_09bba_odBoxOk 2
      ⟨209, 213, 64, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_1 :
    m7ba_09bba_odBoxOk 2
      ⟨213, 217, 64, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_2 :
    m7ba_09bba_odBoxOk 2
      ⟨217, 221, 64, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_3 :
    m7ba_09bba_odBoxOk 2
      ⟨221, 225, 64, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_4 :
    m7ba_09bba_odBoxOk 2
      ⟨225, 227, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_5 :
    m7ba_09bba_odBoxOk 2
      ⟨227, 229, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_6 :
    m7ba_09bba_odBoxOk 2
      ⟨229, 231, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_7 :
    m7ba_09bba_odBoxOk 2
      ⟨231, 235, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_8 :
    m7ba_09bba_odBoxOk 2
      ⟨235, 239, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_9 :
    m7ba_09bba_odBoxOk 2
      ⟨239, 243, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_10 :
    m7ba_09bba_odBoxOk 2
      ⟨243, 247, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_11 :
    m7ba_09bba_odBoxOk 2
      ⟨247, 251, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_12 :
    m7ba_09bba_odBoxOk 2
      ⟨251, 255, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_13 :
    m7ba_09bba_odBoxOk 2
      ⟨255, 259, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_14 :
    m7ba_09bba_odBoxOk 2
      ⟨259, 261, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_15 :
    m7ba_09bba_odBoxOk 2
      ⟨261, 263, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_16 :
    m7ba_09bba_odBoxOk 2
      ⟨263, 265, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_17 :
    m7ba_09bba_odBoxOk 2
      ⟨265, 267, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_18 :
    m7ba_09bba_odBoxOk 2
      ⟨267, 269, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_19 :
    m7ba_09bba_odBoxOk 2
      ⟨269, 271, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_20 :
    m7ba_09bba_odBoxOk 2
      ⟨271, 273, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_21 :
    m7ba_09bba_odBoxOk 2
      ⟨273, 275, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_22 :
    m7ba_09bba_odBoxOk 2
      ⟨275, 277, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_23 :
    m7ba_09bba_odBoxOk 2
      ⟨277, 279, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_24 :
    m7ba_09bba_odBoxOk 2
      ⟨279, 281, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_25 :
    m7ba_09bba_odBoxOk 2
      ⟨281, 283, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_26 :
    m7ba_09bba_odBoxOk 2
      ⟨283, 285, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_27 :
    m7ba_09bba_odBoxOk 2
      ⟨285, 287, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_28 :
    m7ba_09bba_odBoxOk 2
      ⟨287, 289, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_29 :
    m7ba_09bba_odBoxOk 2
      ⟨289, 291, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_30 :
    m7ba_09bba_odBoxOk 2
      ⟨291, 293, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_31 :
    m7ba_09bba_odBoxOk 2
      ⟨293, 295, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_32 :
    m7ba_09bba_odBoxOk 2
      ⟨295, 297, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_33 :
    m7ba_09bba_odBoxOk 2
      ⟨297, 299, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_34 :
    m7ba_09bba_odBoxOk 2
      ⟨299, 301, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_35 :
    m7ba_09bba_odBoxOk 2
      ⟨301, 303, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_36 :
    m7ba_09bba_odBoxOk 2
      ⟨303, 305, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_37 :
    m7ba_09bba_odBoxOk 2
      ⟨305, 307, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_38 :
    m7ba_09bba_odBoxOk 2
      ⟨307, 309, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_39 :
    m7ba_09bba_odBoxOk 2
      ⟨309, 311, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_40 :
    m7ba_09bba_odBoxOk 2
      ⟨311, 313, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_41 :
    m7ba_09bba_odBoxOk 2
      ⟨313, 315, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_42 :
    m7ba_09bba_odBoxOk 2
      ⟨315, 317, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_43 :
    m7ba_09bba_odBoxOk 2
      ⟨317, 321, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_44 :
    m7ba_09bba_odBoxOk 2
      ⟨642, 647, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od2_g0_45 :
    m7ba_09bba_odBoxOk 2
      ⟨647, 652, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private def m7ba_09bba_od2_g0_boxes : List OddFastBox :=
  [⟨209, 213, 64, 45, 11, 1, true⟩, ⟨213, 217, 64, 45, 11, 1, true⟩,
   ⟨217, 221, 64, 45, 11, 1, true⟩, ⟨221, 225, 64, 45, 11, 1, true⟩,
   ⟨225, 227, 64, 45, 10, 1, false⟩, ⟨227, 229, 64, 45, 10, 1, false⟩,
   ⟨229, 231, 64, 45, 10, 1, false⟩, ⟨231, 235, 64, 45, 14, 1, false⟩,
   ⟨235, 239, 64, 45, 12, 1, false⟩, ⟨239, 243, 64, 45, 12, 1, false⟩,
   ⟨243, 247, 64, 45, 12, 1, false⟩, ⟨247, 251, 64, 45, 12, 1, false⟩,
   ⟨251, 255, 64, 45, 12, 1, false⟩, ⟨255, 259, 64, 45, 13, 1, false⟩,
   ⟨259, 261, 64, 44, 10, 1, false⟩, ⟨261, 263, 64, 44, 10, 1, false⟩,
   ⟨263, 265, 64, 44, 10, 1, false⟩, ⟨265, 267, 64, 44, 10, 1, false⟩,
   ⟨267, 269, 64, 44, 10, 1, false⟩, ⟨269, 271, 64, 44, 10, 1, false⟩,
   ⟨271, 273, 64, 44, 10, 1, false⟩, ⟨273, 275, 64, 44, 10, 1, false⟩,
   ⟨275, 277, 64, 44, 10, 1, false⟩, ⟨277, 279, 64, 44, 11, 1, false⟩,
   ⟨279, 281, 64, 44, 11, 1, false⟩, ⟨281, 283, 64, 44, 11, 1, false⟩,
   ⟨283, 285, 64, 44, 11, 1, false⟩, ⟨285, 287, 64, 44, 11, 1, false⟩,
   ⟨287, 289, 64, 44, 11, 1, false⟩, ⟨289, 291, 64, 44, 11, 1, false⟩,
   ⟨291, 293, 64, 44, 11, 1, false⟩, ⟨293, 295, 64, 44, 11, 1, false⟩,
   ⟨295, 297, 64, 44, 11, 1, false⟩, ⟨297, 299, 64, 44, 10, 1, false⟩,
   ⟨299, 301, 64, 44, 10, 1, false⟩, ⟨301, 303, 64, 44, 10, 1, false⟩,
   ⟨303, 305, 64, 44, 10, 1, false⟩, ⟨305, 307, 64, 44, 10, 1, false⟩,
   ⟨307, 309, 64, 44, 10, 1, false⟩, ⟨309, 311, 64, 44, 10, 1, false⟩,
   ⟨311, 313, 64, 44, 9, 1, false⟩, ⟨313, 315, 64, 44, 9, 1, false⟩,
   ⟨315, 317, 64, 44, 9, 1, false⟩, ⟨317, 321, 64, 44, 13, 1, false⟩,
   ⟨642, 647, 128, 43, 9, 1, false⟩, ⟨647, 652, 128, 43, 9, 1, false⟩]
private theorem m7ba_09bba_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7ba_09bba_pPos m7ba_09bba_pNeg m7ba_09bba_pPosCol m7ba_09bba_pNegCol
      2057 2060 5170 5175 4000 2 48 1 652 128 209 64 m7ba_09bba_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od2_g0_45 <|
  checkOddSegFast_nil (by decide)

private theorem m7ba_09bba_od2_g0 :
    OnRect 2057 2060 5170 5175 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7ba_09bba_alpha 48 1 2
        209 64 652 128) :=
  m7ba_09bba_gOddSeg 2 209 64 (by decide) 652 128 (by decide)
    m7ba_09bba_od2_g0_boxes rfl m7ba_09bba_od2_g0_ok

private theorem m7ba_09bba_od3_g0_0 :
    m7ba_09bba_odBoxOk 3
      ⟨128, 129, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_1 :
    m7ba_09bba_odBoxOk 3
      ⟨129, 130, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_2 :
    m7ba_09bba_odBoxOk 3
      ⟨130, 131, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_3 :
    m7ba_09bba_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_4 :
    m7ba_09bba_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_5 :
    m7ba_09bba_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_6 :
    m7ba_09bba_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_7 :
    m7ba_09bba_odBoxOk 3
      ⟨135, 136, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_8 :
    m7ba_09bba_odBoxOk 3
      ⟨272, 273, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_9 :
    m7ba_09bba_odBoxOk 3
      ⟨273, 274, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_10 :
    m7ba_09bba_odBoxOk 3
      ⟨274, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_11 :
    m7ba_09bba_odBoxOk 3
      ⟨275, 276, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_12 :
    m7ba_09bba_odBoxOk 3
      ⟨276, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_13 :
    m7ba_09bba_odBoxOk 3
      ⟨277, 278, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_14 :
    m7ba_09bba_odBoxOk 3
      ⟨278, 279, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_15 :
    m7ba_09bba_odBoxOk 3
      ⟨279, 280, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_16 :
    m7ba_09bba_odBoxOk 3
      ⟨280, 281, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_17 :
    m7ba_09bba_odBoxOk 3
      ⟨281, 282, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_18 :
    m7ba_09bba_odBoxOk 3
      ⟨282, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_19 :
    m7ba_09bba_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_20 :
    m7ba_09bba_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_21 :
    m7ba_09bba_odBoxOk 3
      ⟨285, 286, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_22 :
    m7ba_09bba_odBoxOk 3
      ⟨286, 287, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_23 :
    m7ba_09bba_odBoxOk 3
      ⟨287, 288, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_24 :
    m7ba_09bba_odBoxOk 3
      ⟨288, 289, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_25 :
    m7ba_09bba_odBoxOk 3
      ⟨289, 290, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_26 :
    m7ba_09bba_odBoxOk 3
      ⟨290, 291, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_27 :
    m7ba_09bba_odBoxOk 3
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_28 :
    m7ba_09bba_odBoxOk 3
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_29 :
    m7ba_09bba_odBoxOk 3
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_30 :
    m7ba_09bba_odBoxOk 3
      ⟨294, 295, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_31 :
    m7ba_09bba_odBoxOk 3
      ⟨295, 297, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_32 :
    m7ba_09bba_odBoxOk 3
      ⟨297, 299, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_33 :
    m7ba_09bba_odBoxOk 3
      ⟨299, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_34 :
    m7ba_09bba_odBoxOk 3
      ⟨301, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_35 :
    m7ba_09bba_odBoxOk 3
      ⟨303, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_36 :
    m7ba_09bba_odBoxOk 3
      ⟨305, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_37 :
    m7ba_09bba_odBoxOk 3
      ⟨307, 309, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_38 :
    m7ba_09bba_odBoxOk 3
      ⟨309, 311, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_39 :
    m7ba_09bba_odBoxOk 3
      ⟨311, 313, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_40 :
    m7ba_09bba_odBoxOk 3
      ⟨313, 315, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_41 :
    m7ba_09bba_odBoxOk 3
      ⟨315, 317, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_42 :
    m7ba_09bba_odBoxOk 3
      ⟨317, 319, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_43 :
    m7ba_09bba_odBoxOk 3
      ⟨319, 321, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_44 :
    m7ba_09bba_odBoxOk 3
      ⟨321, 323, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_45 :
    m7ba_09bba_odBoxOk 3
      ⟨323, 325, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_46 :
    m7ba_09bba_odBoxOk 3
      ⟨325, 327, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_47 :
    m7ba_09bba_odBoxOk 3
      ⟨327, 331, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_48 :
    m7ba_09bba_odBoxOk 3
      ⟨662, 667, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od3_g0_49 :
    m7ba_09bba_odBoxOk 3
      ⟨667, 672, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private def m7ba_09bba_od3_g0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 11, 1, true⟩, ⟨129, 130, 32, 44, 11, 1, true⟩,
   ⟨130, 131, 32, 44, 11, 1, true⟩, ⟨131, 132, 32, 44, 12, 1, true⟩,
   ⟨132, 133, 32, 44, 12, 1, true⟩, ⟨133, 134, 32, 44, 12, 1, true⟩,
   ⟨134, 135, 32, 44, 13, 1, true⟩, ⟨135, 136, 32, 44, 14, 1, true⟩,
   ⟨272, 273, 64, 44, 12, 1, true⟩, ⟨273, 274, 64, 44, 12, 1, true⟩,
   ⟨274, 275, 64, 44, 13, 1, true⟩, ⟨275, 276, 64, 44, 13, 1, true⟩,
   ⟨276, 277, 64, 44, 13, 1, true⟩, ⟨277, 278, 64, 44, 13, 1, true⟩,
   ⟨278, 279, 64, 44, 13, 1, true⟩, ⟨279, 280, 64, 44, 13, 1, true⟩,
   ⟨280, 281, 64, 44, 13, 1, true⟩, ⟨281, 282, 64, 44, 13, 1, true⟩,
   ⟨282, 283, 64, 44, 13, 1, true⟩, ⟨283, 284, 64, 44, 13, 1, true⟩,
   ⟨284, 285, 64, 44, 13, 1, true⟩, ⟨285, 286, 64, 44, 12, 1, true⟩,
   ⟨286, 287, 64, 44, 12, 1, true⟩, ⟨287, 288, 64, 44, 12, 1, true⟩,
   ⟨288, 289, 64, 44, 12, 1, false⟩, ⟨289, 290, 64, 44, 12, 1, false⟩,
   ⟨290, 291, 64, 44, 12, 1, false⟩, ⟨291, 292, 64, 44, 12, 1, false⟩,
   ⟨292, 293, 64, 44, 12, 1, false⟩, ⟨293, 294, 64, 44, 12, 1, false⟩,
   ⟨294, 295, 64, 44, 11, 1, false⟩, ⟨295, 297, 64, 44, 15, 1, false⟩,
   ⟨297, 299, 64, 44, 13, 1, false⟩, ⟨299, 301, 64, 44, 12, 1, false⟩,
   ⟨301, 303, 64, 44, 12, 1, false⟩, ⟨303, 305, 64, 44, 12, 1, false⟩,
   ⟨305, 307, 64, 44, 12, 1, false⟩, ⟨307, 309, 64, 44, 11, 1, false⟩,
   ⟨309, 311, 64, 44, 11, 1, false⟩, ⟨311, 313, 64, 44, 11, 1, false⟩,
   ⟨313, 315, 64, 44, 11, 1, false⟩, ⟨315, 317, 64, 44, 10, 1, false⟩,
   ⟨317, 319, 64, 44, 10, 1, false⟩, ⟨319, 321, 64, 44, 10, 1, false⟩,
   ⟨321, 323, 64, 43, 10, 1, false⟩, ⟨323, 325, 64, 43, 10, 1, false⟩,
   ⟨325, 327, 64, 43, 10, 1, false⟩, ⟨327, 331, 64, 43, 12, 1, false⟩,
   ⟨662, 667, 128, 43, 10, 1, false⟩, ⟨667, 672, 128, 43, 9, 1, false⟩]
private theorem m7ba_09bba_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7ba_09bba_pPos m7ba_09bba_pNeg m7ba_09bba_pPosCol m7ba_09bba_pNegCol
      2057 2060 5170 5175 4000 3 48 1 672 128 128 32 m7ba_09bba_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od3_g0_49 <|
  checkOddSegFast_nil (by decide)

private theorem m7ba_09bba_od3_g0 :
    OnRect 2057 2060 5170 5175 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7ba_09bba_alpha 48 1 3
        128 32 672 128) :=
  m7ba_09bba_gOddSeg 3 128 32 (by decide) 672 128 (by decide)
    m7ba_09bba_od3_g0_boxes rfl m7ba_09bba_od3_g0_ok

private theorem m7ba_09bba_od4_g0_0 :
    m7ba_09bba_odBoxOk 4
      ⟨6043, 6085, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od4_g0_1 :
    m7ba_09bba_odBoxOk 4
      ⟨6085, 6106, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od4_g0_2 :
    m7ba_09bba_odBoxOk 4
      ⟨6106, 6127, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od4_g0_3 :
    m7ba_09bba_odBoxOk 4
      ⟨6127, 6148, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od4_g0_4 :
    m7ba_09bba_odBoxOk 4
      ⟨6148, 6169, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od4_g0_5 :
    m7ba_09bba_odBoxOk 4
      ⟨12338, 12359, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od4_g0_6 :
    m7ba_09bba_odBoxOk 4
      ⟨12359, 12380, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od4_g0_7 :
    m7ba_09bba_odBoxOk 4
      ⟨12380, 12401, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od4_g0_8 :
    m7ba_09bba_odBoxOk 4
      ⟨12401, 12422, 2048, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od4_g0_9 :
    m7ba_09bba_odBoxOk 4
      ⟨12422, 12443, 2048, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od4_g0_10 :
    m7ba_09bba_odBoxOk 4
      ⟨12443, 12464, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od4_g0_11 :
    m7ba_09bba_odBoxOk 4
      ⟨12464, 12485, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od4_g0_12 :
    m7ba_09bba_odBoxOk 4
      ⟨12485, 12506, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od4_g0_13 :
    m7ba_09bba_odBoxOk 4
      ⟨6253, 6274, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od4_g0_14 :
    m7ba_09bba_odBoxOk 4
      ⟨6274, 6295, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od4_g0_15 :
    m7ba_09bba_odBoxOk 4
      ⟨6295, 6316, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od4_g0_16 :
    m7ba_09bba_odBoxOk 4
      ⟨6316, 6337, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od4_g0_17 :
    m7ba_09bba_odBoxOk 4
      ⟨6337, 6379, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m7ba_09bba_od4_g0_boxes : List OddFastBox :=
  [⟨6043, 6085, 1024, 43, 12, 1, false⟩, ⟨6085, 6106, 1024, 43, 10, 1, false⟩,
   ⟨6106, 6127, 1024, 43, 11, 1, false⟩, ⟨6127, 6148, 1024, 43, 11, 1, false⟩,
   ⟨6148, 6169, 1024, 42, 13, 1, false⟩, ⟨12338, 12359, 2048, 42, 12, 1, false⟩,
   ⟨12359, 12380, 2048, 42, 13, 1, false⟩, ⟨12380, 12401, 2048, 42, 13, 1, false⟩,
   ⟨12401, 12422, 2048, 42, 14, 1, false⟩, ⟨12422, 12443, 2048, 42, 14, 1, false⟩,
   ⟨12443, 12464, 2048, 42, 13, 1, false⟩, ⟨12464, 12485, 2048, 42, 12, 1, false⟩,
   ⟨12485, 12506, 2048, 42, 12, 1, false⟩, ⟨6253, 6274, 1024, 42, 13, 1, false⟩,
   ⟨6274, 6295, 1024, 42, 11, 1, false⟩, ⟨6295, 6316, 1024, 42, 11, 1, false⟩,
   ⟨6316, 6337, 1024, 42, 10, 1, false⟩, ⟨6337, 6379, 1024, 42, 12, 1, false⟩]
private theorem m7ba_09bba_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7ba_09bba_pPos m7ba_09bba_pNeg m7ba_09bba_pPosCol m7ba_09bba_pNegCol
      2057 2060 5170 5175 4000 4 48 1 6379 1024 6043 1024 m7ba_09bba_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od4_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od4_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od4_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od4_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od4_g0_17 <|
  checkOddSegFast_nil (by decide)

private theorem m7ba_09bba_od4_g0 :
    OnRect 2057 2060 5170 5175 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7ba_09bba_alpha 48 1 4
        6043 1024 6379 1024) :=
  m7ba_09bba_gOddSeg 4 6043 1024 (by decide) 6379 1024 (by decide)
    m7ba_09bba_od4_g0_boxes rfl m7ba_09bba_od4_g0_ok

private theorem m7ba_09bba_od5_g0_0 :
    m7ba_09bba_odBoxOk 5
      ⟨3227, 3243, 512, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od5_g0_1 :
    m7ba_09bba_odBoxOk 5
      ⟨3243, 3259, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od5_g0_2 :
    m7ba_09bba_odBoxOk 5
      ⟨3259, 3275, 512, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od5_g0_3 :
    m7ba_09bba_odBoxOk 5
      ⟨3275, 3283, 512, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od5_g0_4 :
    m7ba_09bba_odBoxOk 5
      ⟨3283, 3291, 512, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od5_g0_5 :
    m7ba_09bba_odBoxOk 5
      ⟨3291, 3299, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od5_g0_6 :
    m7ba_09bba_odBoxOk 5
      ⟨3299, 3307, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od5_g0_7 :
    m7ba_09bba_odBoxOk 5
      ⟨3307, 3315, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od5_g0_8 :
    m7ba_09bba_odBoxOk 5
      ⟨3315, 3323, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od5_g0_9 :
    m7ba_09bba_odBoxOk 5
      ⟨3323, 3331, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od5_g0_10 :
    m7ba_09bba_odBoxOk 5
      ⟨3331, 3339, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od5_g0_11 :
    m7ba_09bba_odBoxOk 5
      ⟨3339, 3347, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od5_g0_12 :
    m7ba_09bba_odBoxOk 5
      ⟨3347, 3355, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od5_g0_13 :
    m7ba_09bba_odBoxOk 5
      ⟨3355, 3363, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od5_g0_14 :
    m7ba_09bba_odBoxOk 5
      ⟨3363, 3371, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od5_g0_15 :
    m7ba_09bba_odBoxOk 5
      ⟨3371, 3379, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od5_g0_16 :
    m7ba_09bba_odBoxOk 5
      ⟨3379, 3387, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od5_g0_17 :
    m7ba_09bba_odBoxOk 5
      ⟨3387, 3395, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od5_g0_18 :
    m7ba_09bba_odBoxOk 5
      ⟨3395, 3403, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od5_g0_19 :
    m7ba_09bba_odBoxOk 5
      ⟨3403, 3411, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od5_g0_20 :
    m7ba_09bba_odBoxOk 5
      ⟨3411, 3419, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od5_g0_21 :
    m7ba_09bba_odBoxOk 5
      ⟨3419, 3427, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od5_g0_22 :
    m7ba_09bba_odBoxOk 5
      ⟨3427, 3435, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od5_g0_23 :
    m7ba_09bba_odBoxOk 5
      ⟨3435, 3451, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od5_g0_24 :
    m7ba_09bba_odBoxOk 5
      ⟨3451, 3467, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od5_g0_25 :
    m7ba_09bba_odBoxOk 5
      ⟨3467, 3483, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od5_g0_26 :
    m7ba_09bba_odBoxOk 5
      ⟨3483, 3499, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od5_g0_27 :
    m7ba_09bba_odBoxOk 5
      ⟨3499, 3515, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od5_g0_28 :
    m7ba_09bba_odBoxOk 5
      ⟨3515, 3531, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od5_g0_29 :
    m7ba_09bba_odBoxOk 5
      ⟨3531, 3547, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od5_g0_30 :
    m7ba_09bba_odBoxOk 5
      ⟨3547, 3563, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od5_g0_31 :
    m7ba_09bba_odBoxOk 5
      ⟨3563, 3579, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od5_g0_32 :
    m7ba_09bba_odBoxOk 5
      ⟨3579, 3595, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od5_g0_33 :
    m7ba_09bba_odBoxOk 5
      ⟨3595, 3611, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od5_g0_34 :
    m7ba_09bba_odBoxOk 5
      ⟨3611, 3627, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od5_g0_35 :
    m7ba_09bba_odBoxOk 5
      ⟨3627, 3643, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od5_g0_36 :
    m7ba_09bba_odBoxOk 5
      ⟨3643, 3659, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od5_g0_37 :
    m7ba_09bba_odBoxOk 5
      ⟨3659, 3675, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od5_g0_38 :
    m7ba_09bba_odBoxOk 5
      ⟨3675, 3691, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od5_g0_39 :
    m7ba_09bba_odBoxOk 5
      ⟨3691, 3715, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private def m7ba_09bba_od5_g0_boxes : List OddFastBox :=
  [⟨3227, 3243, 512, 42, 11, 1, true⟩, ⟨3243, 3259, 512, 42, 12, 1, true⟩,
   ⟨3259, 3275, 512, 42, 13, 1, true⟩, ⟨3275, 3283, 512, 42, 11, 1, true⟩,
   ⟨3283, 3291, 512, 42, 11, 1, true⟩, ⟨3291, 3299, 512, 42, 12, 1, true⟩,
   ⟨3299, 3307, 512, 42, 12, 1, true⟩, ⟨3307, 3315, 512, 42, 12, 1, true⟩,
   ⟨3315, 3323, 512, 42, 12, 1, true⟩, ⟨3323, 3331, 512, 42, 12, 1, true⟩,
   ⟨3331, 3339, 512, 42, 12, 1, false⟩, ⟨3339, 3347, 512, 42, 12, 1, false⟩,
   ⟨3347, 3355, 512, 42, 12, 1, false⟩, ⟨3355, 3363, 512, 42, 12, 1, false⟩,
   ⟨3363, 3371, 512, 42, 12, 1, false⟩, ⟨3371, 3379, 512, 42, 11, 1, false⟩,
   ⟨3379, 3387, 512, 42, 11, 1, false⟩, ⟨3387, 3395, 512, 42, 11, 1, false⟩,
   ⟨3395, 3403, 512, 42, 11, 1, false⟩, ⟨3403, 3411, 512, 42, 11, 1, false⟩,
   ⟨3411, 3419, 512, 42, 11, 1, false⟩, ⟨3419, 3427, 512, 42, 11, 1, false⟩,
   ⟨3427, 3435, 512, 42, 11, 1, false⟩, ⟨3435, 3451, 512, 42, 14, 1, false⟩,
   ⟨3451, 3467, 512, 42, 13, 1, false⟩, ⟨3467, 3483, 512, 42, 12, 1, false⟩,
   ⟨3483, 3499, 512, 42, 12, 1, false⟩, ⟨3499, 3515, 512, 42, 12, 1, false⟩,
   ⟨3515, 3531, 512, 42, 12, 1, false⟩, ⟨3531, 3547, 512, 42, 12, 1, false⟩,
   ⟨3547, 3563, 512, 42, 12, 1, false⟩, ⟨3563, 3579, 512, 42, 11, 1, false⟩,
   ⟨3579, 3595, 512, 42, 11, 1, false⟩, ⟨3595, 3611, 512, 41, 11, 1, false⟩,
   ⟨3611, 3627, 512, 41, 11, 1, false⟩, ⟨3627, 3643, 512, 41, 11, 1, false⟩,
   ⟨3643, 3659, 512, 41, 10, 1, false⟩, ⟨3659, 3675, 512, 41, 10, 1, false⟩,
   ⟨3675, 3691, 512, 41, 10, 1, false⟩, ⟨3691, 3715, 512, 41, 12, 1, false⟩]
private theorem m7ba_09bba_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7ba_09bba_pPos m7ba_09bba_pNeg m7ba_09bba_pPosCol m7ba_09bba_pNegCol
      2057 2060 5170 5175 4000 5 48 1 3715 512 3227 512 m7ba_09bba_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od5_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od5_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od5_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od5_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od5_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od5_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od5_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od5_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od5_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od5_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od5_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od5_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od5_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od5_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od5_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od5_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od5_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od5_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od5_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od5_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od5_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od5_g0_39 <|
  checkOddSegFast_nil (by decide)

private theorem m7ba_09bba_od5_g0 :
    OnRect 2057 2060 5170 5175 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7ba_09bba_alpha 48 1 5
        3227 512 3715 512) :=
  m7ba_09bba_gOddSeg 5 3227 512 (by decide) 3715 512 (by decide)
    m7ba_09bba_od5_g0_boxes rfl m7ba_09bba_od5_g0_ok

private theorem m7ba_09bba_od7_g0_0 :
    m7ba_09bba_odBoxOk 7
      ⟨8607, 8625, 1024, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od7_g0_1 :
    m7ba_09bba_odBoxOk 7
      ⟨8625, 8643, 1024, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od7_g0_2 :
    m7ba_09bba_odBoxOk 7
      ⟨8643, 8661, 1024, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od7_g0_3 :
    m7ba_09bba_odBoxOk 7
      ⟨8661, 8679, 1024, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od7_g0_4 :
    m7ba_09bba_odBoxOk 7
      ⟨8679, 8697, 1024, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od7_g0_5 :
    m7ba_09bba_odBoxOk 7
      ⟨8697, 8715, 1024, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od7_g0_6 :
    m7ba_09bba_odBoxOk 7
      ⟨8715, 8733, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od7_g0_7 :
    m7ba_09bba_odBoxOk 7
      ⟨8733, 8751, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private def m7ba_09bba_od7_g0_boxes : List OddFastBox :=
  [⟨8607, 8625, 1024, 40, 10, 1, true⟩, ⟨8625, 8643, 1024, 40, 11, 1, true⟩,
   ⟨8643, 8661, 1024, 40, 11, 1, true⟩, ⟨8661, 8679, 1024, 40, 11, 1, true⟩,
   ⟨8679, 8697, 1024, 40, 11, 1, true⟩, ⟨8697, 8715, 1024, 40, 10, 1, true⟩,
   ⟨8715, 8733, 1024, 40, 10, 1, false⟩, ⟨8733, 8751, 1024, 40, 10, 1, false⟩]
private theorem m7ba_09bba_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7ba_09bba_pPos m7ba_09bba_pNeg m7ba_09bba_pPosCol m7ba_09bba_pNegCol
      2057 2060 5170 5175 4000 7 48 1 8751 1024 8607 1024 m7ba_09bba_od7_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od7_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od7_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od7_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od7_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od7_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od7_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od7_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_09bba_od7_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m7ba_09bba_od7_g0 :
    OnRect 2057 2060 5170 5175 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7ba_09bba_alpha 48 1 7
        8607 1024 8751 1024) :=
  m7ba_09bba_gOddSeg 7 8607 1024 (by decide) 8751 1024 (by decide)
    m7ba_09bba_od7_g0_boxes rfl m7ba_09bba_od7_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
