/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0204bbbCore

/-!
# Tile-level gap boxes for `m9t02_04bbb` (windows the parent `pcp015` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m9t02_04bbb_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m9t02_04bbb_m11 m9t02_04bbb_m12 m9t02_04bbb_m22
      m9t02_04bbb_m11Col m9t02_04bbb_m12Col m9t02_04bbb_m22Col
      m9t02_04bbb_hsI m9t02_04bbb_hσI m9t02_04bbb_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2067 2068 5545 5546 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t02_04bbb_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t02_04bbb_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m9t02_04bbb_m11 m9t02_04bbb_m12 m9t02_04bbb_m22
    m9t02_04bbb_m11Col m9t02_04bbb_m12Col m9t02_04bbb_m22Col
    (by decide) (by decide) (by decide) m9t02_04bbb_mat_ok
    m9t02_04bbb_m11Col_ok m9t02_04bbb_m12Col_ok m9t02_04bbb_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m9t02_04bbb_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m9t02_04bbb_pPos m9t02_04bbb_pNeg
      m9t02_04bbb_pPosCol m9t02_04bbb_pNegCol
      2067 2068 5545 5546 4000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2067 2068 5545 5546 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_04bbb_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m9t02_04bbb_δ0I.Mem s35_scale
      (((5545 + 5546 - (2067 + 2068) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m9t02_04bbb_hδI.Mem s35_scale
      (((5546 - 5545 + (2068 - 2067) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t02_04bbb_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t02_04bbb_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m9t02_04bbb_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m9t02_04bbb_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t02_04bbb_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m9t02_04bbb_psi_ok
    m9t02_04bbb_pPosCol_ok m9t02_04bbb_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m9t02_04bbb_od0_g0_0 :
    m9t02_04bbb_odBoxOk 0
      ⟨1749, 1753, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od0_g0_1 :
    m9t02_04bbb_odBoxOk 0
      ⟨1753, 1757, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private def m9t02_04bbb_od0_g0_boxes : List OddFastBox :=
  [⟨1749, 1753, 256, 42, 14, 1, false⟩, ⟨1753, 1757, 256, 42, 14, 1, false⟩]
private theorem m9t02_04bbb_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_04bbb_pPos m9t02_04bbb_pNeg m9t02_04bbb_pPosCol m9t02_04bbb_pNegCol
      2067 2068 5545 5546 4000 0 48 1 1757 256 1749 256 m9t02_04bbb_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od0_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_04bbb_od0_g0 :
    OnRect 2067 2068 5545 5546 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_04bbb_alpha 48 1 0
        1749 256 1757 256) :=
  m9t02_04bbb_gOddSeg 0 1749 256 (by decide) 1757 256 (by decide)
    m9t02_04bbb_od0_g0_boxes rfl m9t02_04bbb_od0_g0_ok

private theorem m9t02_04bbb_od2_g0_0 :
    m9t02_04bbb_odBoxOk 2
      ⟨7984, 8013, 2048, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_1 :
    m9t02_04bbb_odBoxOk 2
      ⟨8013, 8042, 2048, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_2 :
    m9t02_04bbb_odBoxOk 2
      ⟨8042, 8071, 2048, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_3 :
    m9t02_04bbb_odBoxOk 2
      ⟨16142, 16171, 4096, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_4 :
    m9t02_04bbb_odBoxOk 2
      ⟨16171, 16200, 4096, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_5 :
    m9t02_04bbb_odBoxOk 2
      ⟨16200, 16229, 4096, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_6 :
    m9t02_04bbb_odBoxOk 2
      ⟨16229, 16258, 4096, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_7 :
    m9t02_04bbb_odBoxOk 2
      ⟨16258, 16287, 4096, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_8 :
    m9t02_04bbb_odBoxOk 2
      ⟨16287, 16316, 4096, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_9 :
    m9t02_04bbb_odBoxOk 2
      ⟨16316, 16345, 4096, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_10 :
    m9t02_04bbb_odBoxOk 2
      ⟨16345, 16374, 4096, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_11 :
    m9t02_04bbb_odBoxOk 2
      ⟨16374, 16403, 4096, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_12 :
    m9t02_04bbb_odBoxOk 2
      ⟨16403, 16432, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_13 :
    m9t02_04bbb_odBoxOk 2
      ⟨16432, 16461, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_14 :
    m9t02_04bbb_odBoxOk 2
      ⟨16461, 16490, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_15 :
    m9t02_04bbb_odBoxOk 2
      ⟨16490, 16519, 4096, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_16 :
    m9t02_04bbb_odBoxOk 2
      ⟨16519, 16548, 4096, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_17 :
    m9t02_04bbb_odBoxOk 2
      ⟨16548, 16577, 4096, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_18 :
    m9t02_04bbb_odBoxOk 2
      ⟨16577, 16606, 4096, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_19 :
    m9t02_04bbb_odBoxOk 2
      ⟨16606, 16635, 4096, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_20 :
    m9t02_04bbb_odBoxOk 2
      ⟨16635, 16664, 4096, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_21 :
    m9t02_04bbb_odBoxOk 2
      ⟨16664, 16693, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_22 :
    m9t02_04bbb_odBoxOk 2
      ⟨16693, 16722, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_23 :
    m9t02_04bbb_odBoxOk 2
      ⟨16722, 16751, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_24 :
    m9t02_04bbb_odBoxOk 2
      ⟨16751, 16780, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_25 :
    m9t02_04bbb_odBoxOk 2
      ⟨16780, 16809, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_26 :
    m9t02_04bbb_odBoxOk 2
      ⟨16809, 16838, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_27 :
    m9t02_04bbb_odBoxOk 2
      ⟨16838, 16867, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_28 :
    m9t02_04bbb_odBoxOk 2
      ⟨16867, 16896, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_29 :
    m9t02_04bbb_odBoxOk 2
      ⟨16896, 16925, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_30 :
    m9t02_04bbb_odBoxOk 2
      ⟨16925, 16954, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_31 :
    m9t02_04bbb_odBoxOk 2
      ⟨16954, 16983, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_32 :
    m9t02_04bbb_odBoxOk 2
      ⟨16983, 17012, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_33 :
    m9t02_04bbb_odBoxOk 2
      ⟨17012, 17041, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_34 :
    m9t02_04bbb_odBoxOk 2
      ⟨17041, 17070, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_35 :
    m9t02_04bbb_odBoxOk 2
      ⟨17070, 17099, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_36 :
    m9t02_04bbb_odBoxOk 2
      ⟨17099, 17128, 4096, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_37 :
    m9t02_04bbb_odBoxOk 2
      ⟨8564, 8593, 2048, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_38 :
    m9t02_04bbb_odBoxOk 2
      ⟨8593, 8622, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_39 :
    m9t02_04bbb_odBoxOk 2
      ⟨8622, 8651, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_40 :
    m9t02_04bbb_odBoxOk 2
      ⟨8651, 8680, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_41 :
    m9t02_04bbb_odBoxOk 2
      ⟨8680, 8709, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_42 :
    m9t02_04bbb_odBoxOk 2
      ⟨8709, 8738, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_43 :
    m9t02_04bbb_odBoxOk 2
      ⟨8738, 8767, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_44 :
    m9t02_04bbb_odBoxOk 2
      ⟨8767, 8796, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_45 :
    m9t02_04bbb_odBoxOk 2
      ⟨8796, 8825, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_46 :
    m9t02_04bbb_odBoxOk 2
      ⟨8825, 8854, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_47 :
    m9t02_04bbb_odBoxOk 2
      ⟨8854, 8883, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g0_48 :
    m9t02_04bbb_odBoxOk 2
      ⟨8883, 8912, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t02_04bbb_od2_g0_boxes : List OddFastBox :=
  [⟨7984, 8013, 2048, 45, 14, 1, false⟩, ⟨8013, 8042, 2048, 45, 15, 1, false⟩,
   ⟨8042, 8071, 2048, 45, 15, 1, false⟩, ⟨16142, 16171, 4096, 51, 13, 1, false⟩,
   ⟨16171, 16200, 4096, 51, 14, 1, false⟩, ⟨16200, 16229, 4096, 51, 14, 1, false⟩,
   ⟨16229, 16258, 4096, 51, 14, 1, false⟩, ⟨16258, 16287, 4096, 51, 14, 1, false⟩,
   ⟨16287, 16316, 4096, 51, 15, 1, false⟩, ⟨16316, 16345, 4096, 51, 15, 1, false⟩,
   ⟨16345, 16374, 4096, 51, 15, 1, false⟩, ⟨16374, 16403, 4096, 51, 15, 1, false⟩,
   ⟨16403, 16432, 4096, 50, 15, 1, false⟩, ⟨16432, 16461, 4096, 50, 15, 1, false⟩,
   ⟨16461, 16490, 4096, 50, 16, 1, false⟩, ⟨16490, 16519, 4096, 50, 17, 1, false⟩,
   ⟨16519, 16548, 4096, 50, 17, 1, false⟩, ⟨16548, 16577, 4096, 50, 17, 1, false⟩,
   ⟨16577, 16606, 4096, 50, 17, 1, false⟩, ⟨16606, 16635, 4096, 50, 17, 1, false⟩,
   ⟨16635, 16664, 4096, 50, 17, 1, false⟩, ⟨16664, 16693, 4096, 50, 16, 1, false⟩,
   ⟨16693, 16722, 4096, 50, 16, 1, false⟩, ⟨16722, 16751, 4096, 50, 15, 1, false⟩,
   ⟨16751, 16780, 4096, 50, 15, 1, false⟩, ⟨16780, 16809, 4096, 50, 15, 1, false⟩,
   ⟨16809, 16838, 4096, 50, 15, 1, false⟩, ⟨16838, 16867, 4096, 50, 15, 1, false⟩,
   ⟨16867, 16896, 4096, 50, 15, 1, false⟩, ⟨16896, 16925, 4096, 50, 14, 1, false⟩,
   ⟨16925, 16954, 4096, 50, 14, 1, false⟩, ⟨16954, 16983, 4096, 50, 14, 1, false⟩,
   ⟨16983, 17012, 4096, 50, 14, 1, false⟩, ⟨17012, 17041, 4096, 50, 14, 1, false⟩,
   ⟨17041, 17070, 4096, 50, 14, 1, false⟩, ⟨17070, 17099, 4096, 50, 14, 1, false⟩,
   ⟨17099, 17128, 4096, 50, 13, 1, false⟩, ⟨8564, 8593, 2048, 44, 16, 1, false⟩,
   ⟨8593, 8622, 2048, 44, 15, 1, false⟩, ⟨8622, 8651, 2048, 44, 15, 1, false⟩,
   ⟨8651, 8680, 2048, 44, 14, 1, false⟩, ⟨8680, 8709, 2048, 44, 14, 1, false⟩,
   ⟨8709, 8738, 2048, 44, 14, 1, false⟩, ⟨8738, 8767, 2048, 44, 14, 1, false⟩,
   ⟨8767, 8796, 2048, 44, 14, 1, false⟩, ⟨8796, 8825, 2048, 44, 13, 1, false⟩,
   ⟨8825, 8854, 2048, 44, 13, 1, false⟩, ⟨8854, 8883, 2048, 44, 13, 1, false⟩,
   ⟨8883, 8912, 2048, 44, 13, 1, false⟩]
private theorem m9t02_04bbb_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_04bbb_pPos m9t02_04bbb_pNeg m9t02_04bbb_pPosCol m9t02_04bbb_pNegCol
      2067 2068 5545 5546 4000 2 48 1 8912 2048 7984 2048 m9t02_04bbb_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g0_48 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_04bbb_od2_g0 :
    OnRect 2067 2068 5545 5546 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_04bbb_alpha 48 1 2
        7984 2048 8912 2048) :=
  m9t02_04bbb_gOddSeg 2 7984 2048 (by decide) 8912 2048 (by decide)
    m9t02_04bbb_od2_g0_boxes rfl m9t02_04bbb_od2_g0_ok

private theorem m9t02_04bbb_od2_g1_0 :
    m9t02_04bbb_odBoxOk 2
      ⟨4934, 4951, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g1_1 :
    m9t02_04bbb_odBoxOk 2
      ⟨4951, 4968, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g1_2 :
    m9t02_04bbb_odBoxOk 2
      ⟨4968, 4985, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g1_3 :
    m9t02_04bbb_odBoxOk 2
      ⟨4985, 5002, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g1_4 :
    m9t02_04bbb_odBoxOk 2
      ⟨5002, 5019, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g1_5 :
    m9t02_04bbb_odBoxOk 2
      ⟨5019, 5036, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g1_6 :
    m9t02_04bbb_odBoxOk 2
      ⟨5036, 5053, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g1_7 :
    m9t02_04bbb_odBoxOk 2
      ⟨5053, 5070, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g1_8 :
    m9t02_04bbb_odBoxOk 2
      ⟨5070, 5087, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g1_9 :
    m9t02_04bbb_odBoxOk 2
      ⟨5087, 5104, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g1_10 :
    m9t02_04bbb_odBoxOk 2
      ⟨5104, 5121, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g1_11 :
    m9t02_04bbb_odBoxOk 2
      ⟨5121, 5138, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g1_12 :
    m9t02_04bbb_odBoxOk 2
      ⟨5138, 5155, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g1_13 :
    m9t02_04bbb_odBoxOk 2
      ⟨5155, 5172, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g1_14 :
    m9t02_04bbb_odBoxOk 2
      ⟨5172, 5189, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g1_15 :
    m9t02_04bbb_odBoxOk 2
      ⟨5189, 5206, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g1_16 :
    m9t02_04bbb_odBoxOk 2
      ⟨5206, 5223, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g1_17 :
    m9t02_04bbb_odBoxOk 2
      ⟨5223, 5240, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g1_18 :
    m9t02_04bbb_odBoxOk 2
      ⟨5240, 5257, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g1_19 :
    m9t02_04bbb_odBoxOk 2
      ⟨5257, 5274, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g1_20 :
    m9t02_04bbb_odBoxOk 2
      ⟨5274, 5291, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g1_21 :
    m9t02_04bbb_odBoxOk 2
      ⟨5291, 5308, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g1_22 :
    m9t02_04bbb_odBoxOk 2
      ⟨5308, 5325, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g1_23 :
    m9t02_04bbb_odBoxOk 2
      ⟨5325, 5342, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g1_24 :
    m9t02_04bbb_odBoxOk 2
      ⟨5342, 5359, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g1_25 :
    m9t02_04bbb_odBoxOk 2
      ⟨5359, 5376, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g1_26 :
    m9t02_04bbb_odBoxOk 2
      ⟨5376, 5393, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g1_27 :
    m9t02_04bbb_odBoxOk 2
      ⟨5393, 5410, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g1_28 :
    m9t02_04bbb_odBoxOk 2
      ⟨5410, 5427, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g1_29 :
    m9t02_04bbb_odBoxOk 2
      ⟨5427, 5444, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g1_30 :
    m9t02_04bbb_odBoxOk 2
      ⟨5444, 5461, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od2_g1_31 :
    m9t02_04bbb_odBoxOk 2
      ⟨5461, 5478, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t02_04bbb_od2_g1_boxes : List OddFastBox :=
  [⟨4934, 4951, 1024, 44, 13, 1, false⟩, ⟨4951, 4968, 1024, 44, 13, 1, false⟩,
   ⟨4968, 4985, 1024, 44, 13, 1, false⟩, ⟨4985, 5002, 1024, 44, 14, 1, false⟩,
   ⟨5002, 5019, 1024, 44, 14, 1, false⟩, ⟨5019, 5036, 1024, 44, 14, 1, false⟩,
   ⟨5036, 5053, 1024, 44, 14, 1, false⟩, ⟨5053, 5070, 1024, 44, 14, 1, false⟩,
   ⟨5070, 5087, 1024, 44, 14, 1, false⟩, ⟨5087, 5104, 1024, 44, 14, 1, false⟩,
   ⟨5104, 5121, 1024, 44, 15, 1, false⟩, ⟨5121, 5138, 1024, 43, 15, 1, false⟩,
   ⟨5138, 5155, 1024, 43, 15, 1, false⟩, ⟨5155, 5172, 1024, 43, 15, 1, false⟩,
   ⟨5172, 5189, 1024, 43, 15, 1, false⟩, ⟨5189, 5206, 1024, 43, 15, 1, false⟩,
   ⟨5206, 5223, 1024, 43, 15, 1, false⟩, ⟨5223, 5240, 1024, 43, 15, 1, false⟩,
   ⟨5240, 5257, 1024, 43, 15, 1, false⟩, ⟨5257, 5274, 1024, 43, 15, 1, false⟩,
   ⟨5274, 5291, 1024, 43, 15, 1, false⟩, ⟨5291, 5308, 1024, 43, 15, 1, false⟩,
   ⟨5308, 5325, 1024, 43, 15, 1, false⟩, ⟨5325, 5342, 1024, 43, 15, 1, false⟩,
   ⟨5342, 5359, 1024, 43, 15, 1, false⟩, ⟨5359, 5376, 1024, 43, 15, 1, false⟩,
   ⟨5376, 5393, 1024, 43, 14, 1, false⟩, ⟨5393, 5410, 1024, 43, 14, 1, false⟩,
   ⟨5410, 5427, 1024, 43, 14, 1, false⟩, ⟨5427, 5444, 1024, 43, 14, 1, false⟩,
   ⟨5444, 5461, 1024, 43, 14, 1, false⟩, ⟨5461, 5478, 1024, 43, 13, 1, false⟩]
private theorem m9t02_04bbb_od2_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_04bbb_pPos m9t02_04bbb_pNeg m9t02_04bbb_pPosCol m9t02_04bbb_pNegCol
      2067 2068 5545 5546 4000 2 48 1 5478 1024 4934 1024 m9t02_04bbb_od2_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g1_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g1_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g1_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g1_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od2_g1_31 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_04bbb_od2_g1 :
    OnRect 2067 2068 5545 5546 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_04bbb_alpha 48 1 2
        4934 1024 5478 1024) :=
  m9t02_04bbb_gOddSeg 2 4934 1024 (by decide) 5478 1024 (by decide)
    m9t02_04bbb_od2_g1_boxes rfl m9t02_04bbb_od2_g1_ok

private theorem m9t02_04bbb_od3_g0_0 :
    m9t02_04bbb_odBoxOk 3
      ⟨256, 257, 64, 44, 16, 4, true⟩ = true := by
  decide +kernel
private def m9t02_04bbb_od3_g0_boxes : List OddFastBox :=
  [⟨256, 257, 64, 44, 16, 4, true⟩]
private theorem m9t02_04bbb_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_04bbb_pPos m9t02_04bbb_pNeg m9t02_04bbb_pPosCol m9t02_04bbb_pNegCol
      2067 2068 5545 5546 4000 3 48 1 257 64 256 64 m9t02_04bbb_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_04bbb_od3_g0 :
    OnRect 2067 2068 5545 5546 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_04bbb_alpha 48 1 3
        256 64 257 64) :=
  m9t02_04bbb_gOddSeg 3 256 64 (by decide) 257 64 (by decide)
    m9t02_04bbb_od3_g0_boxes rfl m9t02_04bbb_od3_g0_ok

private theorem m9t02_04bbb_od3_g1_0 :
    m9t02_04bbb_odBoxOk 3
      ⟨9216, 9233, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_1 :
    m9t02_04bbb_odBoxOk 3
      ⟨9233, 9250, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_2 :
    m9t02_04bbb_odBoxOk 3
      ⟨9250, 9267, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_3 :
    m9t02_04bbb_odBoxOk 3
      ⟨9267, 9284, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_4 :
    m9t02_04bbb_odBoxOk 3
      ⟨9284, 9301, 2048, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_5 :
    m9t02_04bbb_odBoxOk 3
      ⟨18602, 18619, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_6 :
    m9t02_04bbb_odBoxOk 3
      ⟨18619, 18636, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_7 :
    m9t02_04bbb_odBoxOk 3
      ⟨18636, 18653, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_8 :
    m9t02_04bbb_odBoxOk 3
      ⟨18653, 18670, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_9 :
    m9t02_04bbb_odBoxOk 3
      ⟨18670, 18687, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_10 :
    m9t02_04bbb_odBoxOk 3
      ⟨18687, 18704, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_11 :
    m9t02_04bbb_odBoxOk 3
      ⟨18704, 18721, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_12 :
    m9t02_04bbb_odBoxOk 3
      ⟨18721, 18738, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_13 :
    m9t02_04bbb_odBoxOk 3
      ⟨18738, 18755, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_14 :
    m9t02_04bbb_odBoxOk 3
      ⟨18755, 18772, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_15 :
    m9t02_04bbb_odBoxOk 3
      ⟨18772, 18789, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_16 :
    m9t02_04bbb_odBoxOk 3
      ⟨18789, 18806, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_17 :
    m9t02_04bbb_odBoxOk 3
      ⟨18806, 18823, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_18 :
    m9t02_04bbb_odBoxOk 3
      ⟨18823, 18840, 4096, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_19 :
    m9t02_04bbb_odBoxOk 3
      ⟨18840, 18857, 4096, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_20 :
    m9t02_04bbb_odBoxOk 3
      ⟨18857, 18874, 4096, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_21 :
    m9t02_04bbb_odBoxOk 3
      ⟨18874, 18891, 4096, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_22 :
    m9t02_04bbb_odBoxOk 3
      ⟨18891, 18908, 4096, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_23 :
    m9t02_04bbb_odBoxOk 3
      ⟨18908, 18925, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_24 :
    m9t02_04bbb_odBoxOk 3
      ⟨18925, 18942, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_25 :
    m9t02_04bbb_odBoxOk 3
      ⟨18942, 18959, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_26 :
    m9t02_04bbb_odBoxOk 3
      ⟨18959, 18976, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_27 :
    m9t02_04bbb_odBoxOk 3
      ⟨18976, 18993, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_28 :
    m9t02_04bbb_odBoxOk 3
      ⟨18993, 19010, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_29 :
    m9t02_04bbb_odBoxOk 3
      ⟨19010, 19027, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_30 :
    m9t02_04bbb_odBoxOk 3
      ⟨19027, 19044, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_31 :
    m9t02_04bbb_odBoxOk 3
      ⟨19044, 19061, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_32 :
    m9t02_04bbb_odBoxOk 3
      ⟨19061, 19078, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_33 :
    m9t02_04bbb_odBoxOk 3
      ⟨19078, 19095, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_34 :
    m9t02_04bbb_odBoxOk 3
      ⟨19095, 19129, 4096, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_35 :
    m9t02_04bbb_odBoxOk 3
      ⟨19129, 19163, 4096, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_36 :
    m9t02_04bbb_odBoxOk 3
      ⟨19163, 19197, 4096, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_37 :
    m9t02_04bbb_odBoxOk 3
      ⟨19197, 19231, 4096, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_38 :
    m9t02_04bbb_odBoxOk 3
      ⟨19231, 19265, 4096, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_39 :
    m9t02_04bbb_odBoxOk 3
      ⟨19265, 19299, 4096, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_40 :
    m9t02_04bbb_odBoxOk 3
      ⟨19299, 19333, 4096, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_41 :
    m9t02_04bbb_odBoxOk 3
      ⟨19333, 19367, 4096, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_42 :
    m9t02_04bbb_odBoxOk 3
      ⟨19367, 19401, 4096, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_43 :
    m9t02_04bbb_odBoxOk 3
      ⟨19401, 19435, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_44 :
    m9t02_04bbb_odBoxOk 3
      ⟨19435, 19469, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g1_45 :
    m9t02_04bbb_odBoxOk 3
      ⟨19469, 19520, 4096, 44, 14, 1, false⟩ = true := by
  decide +kernel
private def m9t02_04bbb_od3_g1_boxes : List OddFastBox :=
  [⟨9216, 9233, 2048, 44, 14, 1, false⟩, ⟨9233, 9250, 2048, 44, 14, 1, false⟩,
   ⟨9250, 9267, 2048, 44, 15, 1, false⟩, ⟨9267, 9284, 2048, 44, 15, 1, false⟩,
   ⟨9284, 9301, 2048, 44, 16, 1, false⟩, ⟨18602, 18619, 4096, 50, 14, 1, false⟩,
   ⟨18619, 18636, 4096, 50, 14, 1, false⟩, ⟨18636, 18653, 4096, 50, 14, 1, false⟩,
   ⟨18653, 18670, 4096, 50, 14, 1, false⟩, ⟨18670, 18687, 4096, 50, 14, 1, false⟩,
   ⟨18687, 18704, 4096, 50, 15, 1, false⟩, ⟨18704, 18721, 4096, 50, 15, 1, false⟩,
   ⟨18721, 18738, 4096, 50, 15, 1, false⟩, ⟨18738, 18755, 4096, 50, 15, 1, false⟩,
   ⟨18755, 18772, 4096, 50, 16, 1, false⟩, ⟨18772, 18789, 4096, 50, 16, 1, false⟩,
   ⟨18789, 18806, 4096, 50, 16, 1, false⟩, ⟨18806, 18823, 4096, 50, 16, 1, false⟩,
   ⟨18823, 18840, 4096, 50, 17, 1, false⟩, ⟨18840, 18857, 4096, 50, 17, 1, false⟩,
   ⟨18857, 18874, 4096, 50, 17, 1, false⟩, ⟨18874, 18891, 4096, 50, 17, 1, false⟩,
   ⟨18891, 18908, 4096, 50, 17, 1, false⟩, ⟨18908, 18925, 4096, 50, 16, 1, false⟩,
   ⟨18925, 18942, 4096, 50, 16, 1, false⟩, ⟨18942, 18959, 4096, 50, 16, 1, false⟩,
   ⟨18959, 18976, 4096, 50, 16, 1, false⟩, ⟨18976, 18993, 4096, 50, 15, 1, false⟩,
   ⟨18993, 19010, 4096, 50, 15, 1, false⟩, ⟨19010, 19027, 4096, 50, 15, 1, false⟩,
   ⟨19027, 19044, 4096, 50, 15, 1, false⟩, ⟨19044, 19061, 4096, 50, 14, 1, false⟩,
   ⟨19061, 19078, 4096, 50, 14, 1, false⟩, ⟨19078, 19095, 4096, 50, 14, 1, false⟩,
   ⟨19095, 19129, 4096, 44, 16, 1, false⟩, ⟨19129, 19163, 4096, 44, 15, 1, false⟩,
   ⟨19163, 19197, 4096, 44, 15, 1, false⟩, ⟨19197, 19231, 4096, 44, 14, 1, false⟩,
   ⟨19231, 19265, 4096, 44, 14, 1, false⟩, ⟨19265, 19299, 4096, 44, 14, 1, false⟩,
   ⟨19299, 19333, 4096, 44, 14, 1, false⟩, ⟨19333, 19367, 4096, 44, 14, 1, false⟩,
   ⟨19367, 19401, 4096, 44, 14, 1, false⟩, ⟨19401, 19435, 4096, 44, 13, 1, false⟩,
   ⟨19435, 19469, 4096, 44, 13, 1, false⟩, ⟨19469, 19520, 4096, 44, 14, 1, false⟩]
private theorem m9t02_04bbb_od3_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_04bbb_pPos m9t02_04bbb_pNeg m9t02_04bbb_pPosCol m9t02_04bbb_pNegCol
      2067 2068 5545 5546 4000 3 48 1 19520 4096 9216 2048 m9t02_04bbb_od3_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g1_45 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_04bbb_od3_g1 :
    OnRect 2067 2068 5545 5546 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_04bbb_alpha 48 1 3
        9216 2048 19520 4096) :=
  m9t02_04bbb_gOddSeg 3 9216 2048 (by decide) 19520 4096 (by decide)
    m9t02_04bbb_od3_g1_boxes rfl m9t02_04bbb_od3_g1_ok

private theorem m9t02_04bbb_od3_g2_0 :
    m9t02_04bbb_odBoxOk 3
      ⟨2787, 2794, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g2_1 :
    m9t02_04bbb_odBoxOk 3
      ⟨2794, 2801, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g2_2 :
    m9t02_04bbb_odBoxOk 3
      ⟨2801, 2808, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g2_3 :
    m9t02_04bbb_odBoxOk 3
      ⟨2808, 2815, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g2_4 :
    m9t02_04bbb_odBoxOk 3
      ⟨2815, 2822, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g2_5 :
    m9t02_04bbb_odBoxOk 3
      ⟨2822, 2829, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g2_6 :
    m9t02_04bbb_odBoxOk 3
      ⟨2829, 2836, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od3_g2_7 :
    m9t02_04bbb_odBoxOk 3
      ⟨2836, 2843, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t02_04bbb_od3_g2_boxes : List OddFastBox :=
  [⟨2787, 2794, 512, 43, 13, 1, false⟩, ⟨2794, 2801, 512, 43, 13, 1, false⟩,
   ⟨2801, 2808, 512, 43, 13, 1, false⟩, ⟨2808, 2815, 512, 43, 13, 1, false⟩,
   ⟨2815, 2822, 512, 43, 13, 1, false⟩, ⟨2822, 2829, 512, 43, 13, 1, false⟩,
   ⟨2829, 2836, 512, 43, 13, 1, false⟩, ⟨2836, 2843, 512, 43, 13, 1, false⟩]
private theorem m9t02_04bbb_od3_g2_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_04bbb_pPos m9t02_04bbb_pNeg m9t02_04bbb_pPosCol m9t02_04bbb_pNegCol
      2067 2068 5545 5546 4000 3 48 1 2843 512 2787 512 m9t02_04bbb_od3_g2_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g2_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g2_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g2_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g2_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g2_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g2_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g2_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od3_g2_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_04bbb_od3_g2 :
    OnRect 2067 2068 5545 5546 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_04bbb_alpha 48 1 3
        2787 512 2843 512) :=
  m9t02_04bbb_gOddSeg 3 2787 512 (by decide) 2843 512 (by decide)
    m9t02_04bbb_od3_g2_boxes rfl m9t02_04bbb_od3_g2_ok

private theorem m9t02_04bbb_od4_g0_0 :
    m9t02_04bbb_odBoxOk 4
      ⟨6241, 6249, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od4_g0_1 :
    m9t02_04bbb_odBoxOk 4
      ⟨6249, 6257, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od4_g0_2 :
    m9t02_04bbb_odBoxOk 4
      ⟨6257, 6265, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od4_g0_3 :
    m9t02_04bbb_odBoxOk 4
      ⟨6265, 6273, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od4_g0_4 :
    m9t02_04bbb_odBoxOk 4
      ⟨6273, 6281, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od4_g0_5 :
    m9t02_04bbb_odBoxOk 4
      ⟨6281, 6289, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od4_g0_6 :
    m9t02_04bbb_odBoxOk 4
      ⟨6289, 6305, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private def m9t02_04bbb_od4_g0_boxes : List OddFastBox :=
  [⟨6241, 6249, 1024, 42, 13, 1, false⟩, ⟨6249, 6257, 1024, 42, 13, 1, false⟩,
   ⟨6257, 6265, 1024, 42, 13, 1, false⟩, ⟨6265, 6273, 1024, 42, 13, 1, false⟩,
   ⟨6273, 6281, 1024, 42, 13, 1, false⟩, ⟨6281, 6289, 1024, 42, 13, 1, false⟩,
   ⟨6289, 6305, 1024, 42, 15, 1, false⟩]
private theorem m9t02_04bbb_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_04bbb_pPos m9t02_04bbb_pNeg m9t02_04bbb_pPosCol m9t02_04bbb_pNegCol
      2067 2068 5545 5546 4000 4 48 1 6305 1024 6241 1024 m9t02_04bbb_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od4_g0_6 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_04bbb_od4_g0 :
    OnRect 2067 2068 5545 5546 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_04bbb_alpha 48 1 4
        6241 1024 6305 1024) :=
  m9t02_04bbb_gOddSeg 4 6241 1024 (by decide) 6305 1024 (by decide)
    m9t02_04bbb_od4_g0_boxes rfl m9t02_04bbb_od4_g0_ok

private theorem m9t02_04bbb_od5_g0_0 :
    m9t02_04bbb_odBoxOk 5
      ⟨6560, 6567, 1024, 48, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od5_g0_1 :
    m9t02_04bbb_odBoxOk 5
      ⟨6567, 6574, 1024, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od5_g0_2 :
    m9t02_04bbb_odBoxOk 5
      ⟨6574, 6581, 1024, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od5_g0_3 :
    m9t02_04bbb_odBoxOk 5
      ⟨6581, 6588, 1024, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od5_g0_4 :
    m9t02_04bbb_odBoxOk 5
      ⟨6588, 6595, 1024, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od5_g0_5 :
    m9t02_04bbb_odBoxOk 5
      ⟨6595, 6602, 1024, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od5_g0_6 :
    m9t02_04bbb_odBoxOk 5
      ⟨6602, 6609, 1024, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od5_g0_7 :
    m9t02_04bbb_odBoxOk 5
      ⟨6609, 6616, 1024, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od5_g0_8 :
    m9t02_04bbb_odBoxOk 5
      ⟨6616, 6623, 1024, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od5_g0_9 :
    m9t02_04bbb_odBoxOk 5
      ⟨6623, 6630, 1024, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od5_g0_10 :
    m9t02_04bbb_odBoxOk 5
      ⟨6630, 6637, 1024, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od5_g0_11 :
    m9t02_04bbb_odBoxOk 5
      ⟨6637, 6644, 1024, 48, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od5_g0_12 :
    m9t02_04bbb_odBoxOk 5
      ⟨3322, 3329, 512, 42, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od5_g0_13 :
    m9t02_04bbb_odBoxOk 5
      ⟨6658, 6665, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od5_g0_14 :
    m9t02_04bbb_odBoxOk 5
      ⟨6665, 6672, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t02_04bbb_od5_g0_boxes : List OddFastBox :=
  [⟨6560, 6567, 1024, 48, 13, 1, true⟩, ⟨6567, 6574, 1024, 48, 14, 1, true⟩,
   ⟨6574, 6581, 1024, 48, 14, 1, true⟩, ⟨6581, 6588, 1024, 48, 14, 1, true⟩,
   ⟨6588, 6595, 1024, 48, 14, 1, true⟩, ⟨6595, 6602, 1024, 48, 14, 1, true⟩,
   ⟨6602, 6609, 1024, 48, 14, 1, true⟩, ⟨6609, 6616, 1024, 48, 14, 1, true⟩,
   ⟨6616, 6623, 1024, 48, 14, 1, true⟩, ⟨6623, 6630, 1024, 48, 14, 1, true⟩,
   ⟨6630, 6637, 1024, 48, 14, 1, true⟩, ⟨6637, 6644, 1024, 48, 13, 1, true⟩,
   ⟨3322, 3329, 512, 42, 17, 4, true⟩, ⟨6658, 6665, 1024, 48, 13, 1, false⟩,
   ⟨6665, 6672, 1024, 48, 13, 1, false⟩]
private theorem m9t02_04bbb_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_04bbb_pPos m9t02_04bbb_pNeg m9t02_04bbb_pPosCol m9t02_04bbb_pNegCol
      2067 2068 5545 5546 4000 5 48 1 6672 1024 6560 1024 m9t02_04bbb_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od5_g0_14 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_04bbb_od5_g0 :
    OnRect 2067 2068 5545 5546 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_04bbb_alpha 48 1 5
        6560 1024 6672 1024) :=
  m9t02_04bbb_gOddSeg 5 6560 1024 (by decide) 6672 1024 (by decide)
    m9t02_04bbb_od5_g0_boxes rfl m9t02_04bbb_od5_g0_ok

private theorem m9t02_04bbb_od5_g1_0 :
    m9t02_04bbb_odBoxOk 5
      ⟨7018, 7027, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od5_g1_1 :
    m9t02_04bbb_odBoxOk 5
      ⟨7027, 7036, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od5_g1_2 :
    m9t02_04bbb_odBoxOk 5
      ⟨7036, 7045, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od5_g1_3 :
    m9t02_04bbb_odBoxOk 5
      ⟨7045, 7054, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od5_g1_4 :
    m9t02_04bbb_odBoxOk 5
      ⟨7054, 7063, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od5_g1_5 :
    m9t02_04bbb_odBoxOk 5
      ⟨14126, 14135, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od5_g1_6 :
    m9t02_04bbb_odBoxOk 5
      ⟨14135, 14144, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od5_g1_7 :
    m9t02_04bbb_odBoxOk 5
      ⟨14144, 14153, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od5_g1_8 :
    m9t02_04bbb_odBoxOk 5
      ⟨14153, 14162, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od5_g1_9 :
    m9t02_04bbb_odBoxOk 5
      ⟨14162, 14171, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od5_g1_10 :
    m9t02_04bbb_odBoxOk 5
      ⟨14171, 14180, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od5_g1_11 :
    m9t02_04bbb_odBoxOk 5
      ⟨14180, 14189, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od5_g1_12 :
    m9t02_04bbb_odBoxOk 5
      ⟨14189, 14198, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od5_g1_13 :
    m9t02_04bbb_odBoxOk 5
      ⟨14198, 14207, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od5_g1_14 :
    m9t02_04bbb_odBoxOk 5
      ⟨14207, 14216, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od5_g1_15 :
    m9t02_04bbb_odBoxOk 5
      ⟨14216, 14225, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od5_g1_16 :
    m9t02_04bbb_odBoxOk 5
      ⟨14225, 14234, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od5_g1_17 :
    m9t02_04bbb_odBoxOk 5
      ⟨14234, 14243, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od5_g1_18 :
    m9t02_04bbb_odBoxOk 5
      ⟨14243, 14252, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od5_g1_19 :
    m9t02_04bbb_odBoxOk 5
      ⟨7126, 7135, 1024, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od5_g1_20 :
    m9t02_04bbb_odBoxOk 5
      ⟨7135, 7144, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od5_g1_21 :
    m9t02_04bbb_odBoxOk 5
      ⟨7144, 7153, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od5_g1_22 :
    m9t02_04bbb_odBoxOk 5
      ⟨7153, 7162, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t02_04bbb_od5_g1_boxes : List OddFastBox :=
  [⟨7018, 7027, 1024, 42, 13, 1, false⟩, ⟨7027, 7036, 1024, 42, 13, 1, false⟩,
   ⟨7036, 7045, 1024, 42, 14, 1, false⟩, ⟨7045, 7054, 1024, 42, 14, 1, false⟩,
   ⟨7054, 7063, 1024, 42, 15, 1, false⟩, ⟨14126, 14135, 2048, 48, 14, 1, false⟩,
   ⟨14135, 14144, 2048, 48, 14, 1, false⟩, ⟨14144, 14153, 2048, 48, 14, 1, false⟩,
   ⟨14153, 14162, 2048, 48, 14, 1, false⟩, ⟨14162, 14171, 2048, 48, 14, 1, false⟩,
   ⟨14171, 14180, 2048, 48, 14, 1, false⟩, ⟨14180, 14189, 2048, 48, 14, 1, false⟩,
   ⟨14189, 14198, 2048, 48, 14, 1, false⟩, ⟨14198, 14207, 2048, 48, 14, 1, false⟩,
   ⟨14207, 14216, 2048, 48, 14, 1, false⟩, ⟨14216, 14225, 2048, 48, 14, 1, false⟩,
   ⟨14225, 14234, 2048, 48, 14, 1, false⟩, ⟨14234, 14243, 2048, 48, 14, 1, false⟩,
   ⟨14243, 14252, 2048, 48, 14, 1, false⟩, ⟨7126, 7135, 1024, 42, 16, 1, false⟩,
   ⟨7135, 7144, 1024, 42, 14, 1, false⟩, ⟨7144, 7153, 1024, 42, 14, 1, false⟩,
   ⟨7153, 7162, 1024, 42, 13, 1, false⟩]
private theorem m9t02_04bbb_od5_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_04bbb_pPos m9t02_04bbb_pNeg m9t02_04bbb_pPosCol m9t02_04bbb_pNegCol
      2067 2068 5545 5546 4000 5 48 1 7162 1024 7018 1024 m9t02_04bbb_od5_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od5_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od5_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od5_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od5_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od5_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od5_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od5_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od5_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od5_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od5_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od5_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od5_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od5_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od5_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od5_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od5_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od5_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od5_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od5_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od5_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od5_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od5_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od5_g1_22 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_04bbb_od5_g1 :
    OnRect 2067 2068 5545 5546 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_04bbb_alpha 48 1 5
        7018 1024 7162 1024) :=
  m9t02_04bbb_gOddSeg 5 7018 1024 (by decide) 7162 1024 (by decide)
    m9t02_04bbb_od5_g1_boxes rfl m9t02_04bbb_od5_g1_ok

private theorem m9t02_04bbb_od6_g0_0 :
    m9t02_04bbb_odBoxOk 6
      ⟨8025, 8033, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od6_g0_1 :
    m9t02_04bbb_odBoxOk 6
      ⟨8033, 8041, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t02_04bbb_od6_g0_boxes : List OddFastBox :=
  [⟨8025, 8033, 1024, 41, 13, 1, false⟩, ⟨8033, 8041, 1024, 41, 13, 1, false⟩]
private theorem m9t02_04bbb_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_04bbb_pPos m9t02_04bbb_pNeg m9t02_04bbb_pPosCol m9t02_04bbb_pNegCol
      2067 2068 5545 5546 4000 6 48 1 8041 1024 8025 1024 m9t02_04bbb_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od6_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_04bbb_od6_g0 :
    OnRect 2067 2068 5545 5546 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_04bbb_alpha 48 1 6
        8025 1024 8041 1024) :=
  m9t02_04bbb_gOddSeg 6 8025 1024 (by decide) 8041 1024 (by decide)
    m9t02_04bbb_od6_g0_boxes rfl m9t02_04bbb_od6_g0_ok

private theorem m9t02_04bbb_od8_g0_0 :
    m9t02_04bbb_odBoxOk 8
      ⟨650, 651, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbb_od8_g0_1 :
    m9t02_04bbb_odBoxOk 8
      ⟨651, 652, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t02_04bbb_od8_g0_boxes : List OddFastBox :=
  [⟨650, 651, 64, 38, 13, 1, false⟩, ⟨651, 652, 64, 38, 13, 1, false⟩]
private theorem m9t02_04bbb_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_04bbb_pPos m9t02_04bbb_pNeg m9t02_04bbb_pPosCol m9t02_04bbb_pNegCol
      2067 2068 5545 5546 4000 8 48 1 652 64 650 64 m9t02_04bbb_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_04bbb_od8_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_04bbb_od8_g0 :
    OnRect 2067 2068 5545 5546 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_04bbb_alpha 48 1 8
        650 64 652 64) :=
  m9t02_04bbb_gOddSeg 8 650 64 (by decide) 652 64 (by decide)
    m9t02_04bbb_od8_g0_boxes rfl m9t02_04bbb_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
