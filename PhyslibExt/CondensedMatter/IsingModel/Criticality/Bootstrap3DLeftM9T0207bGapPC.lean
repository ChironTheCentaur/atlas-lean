/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0207bCore

/-!
# Tile-level gap boxes for `m9t02_07b` (windows the parent `pcp015` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m9t02_07b_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m9t02_07b_m11 m9t02_07b_m12 m9t02_07b_m22
      m9t02_07b_m11Col m9t02_07b_m12Col m9t02_07b_m22Col
      m9t02_07b_hsI m9t02_07b_hσI m9t02_07b_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1033 1034 2775 2776 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t02_07b_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t02_07b_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m9t02_07b_m11 m9t02_07b_m12 m9t02_07b_m22
    m9t02_07b_m11Col m9t02_07b_m12Col m9t02_07b_m22Col
    (by decide) (by decide) (by decide) m9t02_07b_mat_ok
    m9t02_07b_m11Col_ok m9t02_07b_m12Col_ok m9t02_07b_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m9t02_07b_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m9t02_07b_pPos m9t02_07b_pNeg
      m9t02_07b_pPosCol m9t02_07b_pNegCol
      1033 1034 2775 2776 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1033 1034 2775 2776 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_07b_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m9t02_07b_δ0I.Mem s35_scale
      (((2775 + 2776 - (1033 + 1034) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m9t02_07b_hδI.Mem s35_scale
      (((2776 - 2775 + (1034 - 1033) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t02_07b_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t02_07b_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m9t02_07b_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m9t02_07b_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t02_07b_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m9t02_07b_psi_ok
    m9t02_07b_pPosCol_ok m9t02_07b_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m9t02_07b_od0_g0_0 :
    m9t02_07b_odBoxOk 0
      ⟨1749, 1753, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od0_g0_1 :
    m9t02_07b_odBoxOk 0
      ⟨1753, 1757, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t02_07b_od0_g0_boxes : List OddFastBox :=
  [⟨1749, 1753, 256, 42, 13, 1, false⟩, ⟨1753, 1757, 256, 42, 13, 1, false⟩]
private theorem m9t02_07b_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_07b_pPos m9t02_07b_pNeg m9t02_07b_pPosCol m9t02_07b_pNegCol
      1033 1034 2775 2776 2000 0 48 1 1757 256 1749 256 m9t02_07b_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od0_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_07b_od0_g0 :
    OnRect 1033 1034 2775 2776 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_07b_alpha 48 1 0
        1749 256 1757 256) :=
  m9t02_07b_gOddSeg 0 1749 256 (by decide) 1757 256 (by decide)
    m9t02_07b_od0_g0_boxes rfl m9t02_07b_od0_g0_ok

private theorem m9t02_07b_od2_g0_0 :
    m9t02_07b_odBoxOk 2
      ⟨7984, 8013, 2048, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_1 :
    m9t02_07b_odBoxOk 2
      ⟨8013, 8042, 2048, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_2 :
    m9t02_07b_odBoxOk 2
      ⟨8042, 8071, 2048, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_3 :
    m9t02_07b_odBoxOk 2
      ⟨8071, 8100, 2048, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_4 :
    m9t02_07b_odBoxOk 2
      ⟨8100, 8129, 2048, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_5 :
    m9t02_07b_odBoxOk 2
      ⟨16258, 16287, 4096, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_6 :
    m9t02_07b_odBoxOk 2
      ⟨16287, 16316, 4096, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_7 :
    m9t02_07b_odBoxOk 2
      ⟨16316, 16345, 4096, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_8 :
    m9t02_07b_odBoxOk 2
      ⟨16345, 16374, 4096, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_9 :
    m9t02_07b_odBoxOk 2
      ⟨16374, 16403, 4096, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_10 :
    m9t02_07b_odBoxOk 2
      ⟨16403, 16432, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_11 :
    m9t02_07b_odBoxOk 2
      ⟨16432, 16461, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_12 :
    m9t02_07b_odBoxOk 2
      ⟨16461, 16490, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_13 :
    m9t02_07b_odBoxOk 2
      ⟨16490, 16519, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_14 :
    m9t02_07b_odBoxOk 2
      ⟨16519, 16548, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_15 :
    m9t02_07b_odBoxOk 2
      ⟨16548, 16577, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_16 :
    m9t02_07b_odBoxOk 2
      ⟨16577, 16606, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_17 :
    m9t02_07b_odBoxOk 2
      ⟨16606, 16635, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_18 :
    m9t02_07b_odBoxOk 2
      ⟨16635, 16664, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_19 :
    m9t02_07b_odBoxOk 2
      ⟨16664, 16693, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_20 :
    m9t02_07b_odBoxOk 2
      ⟨16693, 16722, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_21 :
    m9t02_07b_odBoxOk 2
      ⟨16722, 16751, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_22 :
    m9t02_07b_odBoxOk 2
      ⟨16751, 16780, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_23 :
    m9t02_07b_odBoxOk 2
      ⟨16780, 16809, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_24 :
    m9t02_07b_odBoxOk 2
      ⟨16809, 16838, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_25 :
    m9t02_07b_odBoxOk 2
      ⟨16838, 16867, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_26 :
    m9t02_07b_odBoxOk 2
      ⟨16867, 16896, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_27 :
    m9t02_07b_odBoxOk 2
      ⟨8448, 8477, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_28 :
    m9t02_07b_odBoxOk 2
      ⟨8477, 8506, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_29 :
    m9t02_07b_odBoxOk 2
      ⟨8506, 8535, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_30 :
    m9t02_07b_odBoxOk 2
      ⟨8535, 8564, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_31 :
    m9t02_07b_odBoxOk 2
      ⟨8564, 8593, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_32 :
    m9t02_07b_odBoxOk 2
      ⟨8593, 8622, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_33 :
    m9t02_07b_odBoxOk 2
      ⟨8622, 8651, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_34 :
    m9t02_07b_odBoxOk 2
      ⟨8651, 8680, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_35 :
    m9t02_07b_odBoxOk 2
      ⟨8680, 8709, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_36 :
    m9t02_07b_odBoxOk 2
      ⟨8709, 8738, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_37 :
    m9t02_07b_odBoxOk 2
      ⟨8738, 8767, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_38 :
    m9t02_07b_odBoxOk 2
      ⟨8767, 8796, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_39 :
    m9t02_07b_odBoxOk 2
      ⟨8796, 8825, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_40 :
    m9t02_07b_odBoxOk 2
      ⟨8825, 8854, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_41 :
    m9t02_07b_odBoxOk 2
      ⟨8854, 8883, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g0_42 :
    m9t02_07b_odBoxOk 2
      ⟨8883, 8912, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t02_07b_od2_g0_boxes : List OddFastBox :=
  [⟨7984, 8013, 2048, 45, 14, 1, false⟩, ⟨8013, 8042, 2048, 45, 14, 1, false⟩,
   ⟨8042, 8071, 2048, 45, 15, 1, false⟩, ⟨8071, 8100, 2048, 45, 15, 1, false⟩,
   ⟨8100, 8129, 2048, 45, 16, 1, false⟩, ⟨16258, 16287, 4096, 51, 14, 1, false⟩,
   ⟨16287, 16316, 4096, 51, 14, 1, false⟩, ⟨16316, 16345, 4096, 51, 14, 1, false⟩,
   ⟨16345, 16374, 4096, 51, 14, 1, false⟩, ⟨16374, 16403, 4096, 51, 14, 1, false⟩,
   ⟨16403, 16432, 4096, 50, 14, 1, false⟩, ⟨16432, 16461, 4096, 50, 14, 1, false⟩,
   ⟨16461, 16490, 4096, 50, 14, 1, false⟩, ⟨16490, 16519, 4096, 50, 14, 1, false⟩,
   ⟨16519, 16548, 4096, 50, 14, 1, false⟩, ⟨16548, 16577, 4096, 50, 14, 1, false⟩,
   ⟨16577, 16606, 4096, 50, 14, 1, false⟩, ⟨16606, 16635, 4096, 50, 14, 1, false⟩,
   ⟨16635, 16664, 4096, 50, 14, 1, false⟩, ⟨16664, 16693, 4096, 50, 14, 1, false⟩,
   ⟨16693, 16722, 4096, 50, 14, 1, false⟩, ⟨16722, 16751, 4096, 50, 14, 1, false⟩,
   ⟨16751, 16780, 4096, 50, 14, 1, false⟩, ⟨16780, 16809, 4096, 50, 14, 1, false⟩,
   ⟨16809, 16838, 4096, 50, 14, 1, false⟩, ⟨16838, 16867, 4096, 50, 14, 1, false⟩,
   ⟨16867, 16896, 4096, 50, 14, 1, false⟩, ⟨8448, 8477, 2048, 44, 15, 1, false⟩,
   ⟨8477, 8506, 2048, 44, 15, 1, false⟩, ⟨8506, 8535, 2048, 44, 15, 1, false⟩,
   ⟨8535, 8564, 2048, 44, 15, 1, false⟩, ⟨8564, 8593, 2048, 44, 14, 1, false⟩,
   ⟨8593, 8622, 2048, 44, 14, 1, false⟩, ⟨8622, 8651, 2048, 44, 14, 1, false⟩,
   ⟨8651, 8680, 2048, 44, 14, 1, false⟩, ⟨8680, 8709, 2048, 44, 13, 1, false⟩,
   ⟨8709, 8738, 2048, 44, 13, 1, false⟩, ⟨8738, 8767, 2048, 44, 13, 1, false⟩,
   ⟨8767, 8796, 2048, 44, 13, 1, false⟩, ⟨8796, 8825, 2048, 44, 13, 1, false⟩,
   ⟨8825, 8854, 2048, 44, 13, 1, false⟩, ⟨8854, 8883, 2048, 44, 13, 1, false⟩,
   ⟨8883, 8912, 2048, 44, 13, 1, false⟩]
private theorem m9t02_07b_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_07b_pPos m9t02_07b_pNeg m9t02_07b_pPosCol m9t02_07b_pNegCol
      1033 1034 2775 2776 2000 2 48 1 8912 2048 7984 2048 m9t02_07b_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g0_42 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_07b_od2_g0 :
    OnRect 1033 1034 2775 2776 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_07b_alpha 48 1 2
        7984 2048 8912 2048) :=
  m9t02_07b_gOddSeg 2 7984 2048 (by decide) 8912 2048 (by decide)
    m9t02_07b_od2_g0_boxes rfl m9t02_07b_od2_g0_ok

private theorem m9t02_07b_od2_g1_0 :
    m9t02_07b_odBoxOk 2
      ⟨4934, 4951, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g1_1 :
    m9t02_07b_odBoxOk 2
      ⟨4951, 4968, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g1_2 :
    m9t02_07b_odBoxOk 2
      ⟨4968, 4985, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g1_3 :
    m9t02_07b_odBoxOk 2
      ⟨4985, 5002, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g1_4 :
    m9t02_07b_odBoxOk 2
      ⟨5002, 5019, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g1_5 :
    m9t02_07b_odBoxOk 2
      ⟨5019, 5036, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g1_6 :
    m9t02_07b_odBoxOk 2
      ⟨5036, 5053, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g1_7 :
    m9t02_07b_odBoxOk 2
      ⟨5053, 5070, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g1_8 :
    m9t02_07b_odBoxOk 2
      ⟨5070, 5087, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g1_9 :
    m9t02_07b_odBoxOk 2
      ⟨5087, 5104, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g1_10 :
    m9t02_07b_odBoxOk 2
      ⟨5104, 5121, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g1_11 :
    m9t02_07b_odBoxOk 2
      ⟨5121, 5138, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g1_12 :
    m9t02_07b_odBoxOk 2
      ⟨5138, 5155, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g1_13 :
    m9t02_07b_odBoxOk 2
      ⟨5155, 5172, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g1_14 :
    m9t02_07b_odBoxOk 2
      ⟨5172, 5189, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g1_15 :
    m9t02_07b_odBoxOk 2
      ⟨5189, 5206, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g1_16 :
    m9t02_07b_odBoxOk 2
      ⟨5206, 5223, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g1_17 :
    m9t02_07b_odBoxOk 2
      ⟨5223, 5240, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g1_18 :
    m9t02_07b_odBoxOk 2
      ⟨5240, 5257, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g1_19 :
    m9t02_07b_odBoxOk 2
      ⟨5257, 5274, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g1_20 :
    m9t02_07b_odBoxOk 2
      ⟨5274, 5291, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g1_21 :
    m9t02_07b_odBoxOk 2
      ⟨5291, 5308, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g1_22 :
    m9t02_07b_odBoxOk 2
      ⟨5308, 5325, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g1_23 :
    m9t02_07b_odBoxOk 2
      ⟨5325, 5342, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g1_24 :
    m9t02_07b_odBoxOk 2
      ⟨5342, 5359, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g1_25 :
    m9t02_07b_odBoxOk 2
      ⟨5359, 5376, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g1_26 :
    m9t02_07b_odBoxOk 2
      ⟨5376, 5393, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g1_27 :
    m9t02_07b_odBoxOk 2
      ⟨5393, 5410, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g1_28 :
    m9t02_07b_odBoxOk 2
      ⟨5410, 5427, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g1_29 :
    m9t02_07b_odBoxOk 2
      ⟨5427, 5444, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g1_30 :
    m9t02_07b_odBoxOk 2
      ⟨5444, 5461, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od2_g1_31 :
    m9t02_07b_odBoxOk 2
      ⟨5461, 5478, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t02_07b_od2_g1_boxes : List OddFastBox :=
  [⟨4934, 4951, 1024, 44, 13, 1, false⟩, ⟨4951, 4968, 1024, 44, 13, 1, false⟩,
   ⟨4968, 4985, 1024, 44, 13, 1, false⟩, ⟨4985, 5002, 1024, 44, 13, 1, false⟩,
   ⟨5002, 5019, 1024, 44, 13, 1, false⟩, ⟨5019, 5036, 1024, 44, 13, 1, false⟩,
   ⟨5036, 5053, 1024, 44, 13, 1, false⟩, ⟨5053, 5070, 1024, 44, 13, 1, false⟩,
   ⟨5070, 5087, 1024, 44, 13, 1, false⟩, ⟨5087, 5104, 1024, 44, 13, 1, false⟩,
   ⟨5104, 5121, 1024, 44, 13, 1, false⟩, ⟨5121, 5138, 1024, 43, 13, 1, false⟩,
   ⟨5138, 5155, 1024, 43, 13, 1, false⟩, ⟨5155, 5172, 1024, 43, 13, 1, false⟩,
   ⟨5172, 5189, 1024, 43, 13, 1, false⟩, ⟨5189, 5206, 1024, 43, 13, 1, false⟩,
   ⟨5206, 5223, 1024, 43, 13, 1, false⟩, ⟨5223, 5240, 1024, 43, 13, 1, false⟩,
   ⟨5240, 5257, 1024, 43, 13, 1, false⟩, ⟨5257, 5274, 1024, 43, 13, 1, false⟩,
   ⟨5274, 5291, 1024, 43, 13, 1, false⟩, ⟨5291, 5308, 1024, 43, 13, 1, false⟩,
   ⟨5308, 5325, 1024, 43, 13, 1, false⟩, ⟨5325, 5342, 1024, 43, 13, 1, false⟩,
   ⟨5342, 5359, 1024, 43, 13, 1, false⟩, ⟨5359, 5376, 1024, 43, 13, 1, false⟩,
   ⟨5376, 5393, 1024, 43, 13, 1, false⟩, ⟨5393, 5410, 1024, 43, 13, 1, false⟩,
   ⟨5410, 5427, 1024, 43, 13, 1, false⟩, ⟨5427, 5444, 1024, 43, 13, 1, false⟩,
   ⟨5444, 5461, 1024, 43, 13, 1, false⟩, ⟨5461, 5478, 1024, 43, 13, 1, false⟩]
private theorem m9t02_07b_od2_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_07b_pPos m9t02_07b_pNeg m9t02_07b_pPosCol m9t02_07b_pNegCol
      1033 1034 2775 2776 2000 2 48 1 5478 1024 4934 1024 m9t02_07b_od2_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g1_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g1_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g1_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g1_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od2_g1_31 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_07b_od2_g1 :
    OnRect 1033 1034 2775 2776 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_07b_alpha 48 1 2
        4934 1024 5478 1024) :=
  m9t02_07b_gOddSeg 2 4934 1024 (by decide) 5478 1024 (by decide)
    m9t02_07b_od2_g1_boxes rfl m9t02_07b_od2_g1_ok

private theorem m9t02_07b_od3_g0_0 :
    m9t02_07b_odBoxOk 3
      ⟨256, 257, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private def m9t02_07b_od3_g0_boxes : List OddFastBox :=
  [⟨256, 257, 64, 44, 16, 1, true⟩]
private theorem m9t02_07b_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_07b_pPos m9t02_07b_pNeg m9t02_07b_pPosCol m9t02_07b_pNegCol
      1033 1034 2775 2776 2000 3 48 1 257 64 256 64 m9t02_07b_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_07b_od3_g0 :
    OnRect 1033 1034 2775 2776 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_07b_alpha 48 1 3
        256 64 257 64) :=
  m9t02_07b_gOddSeg 3 256 64 (by decide) 257 64 (by decide)
    m9t02_07b_od3_g0_boxes rfl m9t02_07b_od3_g0_ok

private theorem m9t02_07b_od3_g1_0 :
    m9t02_07b_odBoxOk 3
      ⟨9216, 9233, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g1_1 :
    m9t02_07b_odBoxOk 3
      ⟨9233, 9250, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g1_2 :
    m9t02_07b_odBoxOk 3
      ⟨9250, 9267, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g1_3 :
    m9t02_07b_odBoxOk 3
      ⟨9267, 9284, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g1_4 :
    m9t02_07b_odBoxOk 3
      ⟨9284, 9301, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g1_5 :
    m9t02_07b_odBoxOk 3
      ⟨9301, 9318, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g1_6 :
    m9t02_07b_odBoxOk 3
      ⟨9318, 9335, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g1_7 :
    m9t02_07b_odBoxOk 3
      ⟨9335, 9352, 2048, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g1_8 :
    m9t02_07b_odBoxOk 3
      ⟨9352, 9369, 2048, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g1_9 :
    m9t02_07b_odBoxOk 3
      ⟨18738, 18755, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g1_10 :
    m9t02_07b_odBoxOk 3
      ⟨18755, 18772, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g1_11 :
    m9t02_07b_odBoxOk 3
      ⟨18772, 18789, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g1_12 :
    m9t02_07b_odBoxOk 3
      ⟨18789, 18806, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g1_13 :
    m9t02_07b_odBoxOk 3
      ⟨18806, 18823, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g1_14 :
    m9t02_07b_odBoxOk 3
      ⟨18823, 18840, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g1_15 :
    m9t02_07b_odBoxOk 3
      ⟨18840, 18857, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g1_16 :
    m9t02_07b_odBoxOk 3
      ⟨18857, 18874, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g1_17 :
    m9t02_07b_odBoxOk 3
      ⟨18874, 18891, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g1_18 :
    m9t02_07b_odBoxOk 3
      ⟨18891, 18908, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g1_19 :
    m9t02_07b_odBoxOk 3
      ⟨18908, 18925, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g1_20 :
    m9t02_07b_odBoxOk 3
      ⟨18925, 18942, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g1_21 :
    m9t02_07b_odBoxOk 3
      ⟨18942, 18959, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g1_22 :
    m9t02_07b_odBoxOk 3
      ⟨18959, 18976, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g1_23 :
    m9t02_07b_odBoxOk 3
      ⟨9488, 9505, 2048, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g1_24 :
    m9t02_07b_odBoxOk 3
      ⟨9505, 9522, 2048, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g1_25 :
    m9t02_07b_odBoxOk 3
      ⟨9522, 9539, 2048, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g1_26 :
    m9t02_07b_odBoxOk 3
      ⟨9539, 9556, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g1_27 :
    m9t02_07b_odBoxOk 3
      ⟨9556, 9573, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g1_28 :
    m9t02_07b_odBoxOk 3
      ⟨9573, 9590, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g1_29 :
    m9t02_07b_odBoxOk 3
      ⟨9590, 9607, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g1_30 :
    m9t02_07b_odBoxOk 3
      ⟨9607, 9624, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g1_31 :
    m9t02_07b_odBoxOk 3
      ⟨9624, 9641, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g1_32 :
    m9t02_07b_odBoxOk 3
      ⟨9641, 9658, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g1_33 :
    m9t02_07b_odBoxOk 3
      ⟨9658, 9675, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g1_34 :
    m9t02_07b_odBoxOk 3
      ⟨9675, 9692, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g1_35 :
    m9t02_07b_odBoxOk 3
      ⟨9692, 9709, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g1_36 :
    m9t02_07b_odBoxOk 3
      ⟨9709, 9726, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g1_37 :
    m9t02_07b_odBoxOk 3
      ⟨9726, 9743, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g1_38 :
    m9t02_07b_odBoxOk 3
      ⟨9743, 9760, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t02_07b_od3_g1_boxes : List OddFastBox :=
  [⟨9216, 9233, 2048, 44, 14, 1, false⟩, ⟨9233, 9250, 2048, 44, 14, 1, false⟩,
   ⟨9250, 9267, 2048, 44, 14, 1, false⟩, ⟨9267, 9284, 2048, 44, 14, 1, false⟩,
   ⟨9284, 9301, 2048, 44, 15, 1, false⟩, ⟨9301, 9318, 2048, 44, 15, 1, false⟩,
   ⟨9318, 9335, 2048, 44, 15, 1, false⟩, ⟨9335, 9352, 2048, 44, 16, 1, false⟩,
   ⟨9352, 9369, 2048, 44, 16, 1, false⟩, ⟨18738, 18755, 4096, 50, 14, 1, false⟩,
   ⟨18755, 18772, 4096, 50, 14, 1, false⟩, ⟨18772, 18789, 4096, 50, 14, 1, false⟩,
   ⟨18789, 18806, 4096, 50, 14, 1, false⟩, ⟨18806, 18823, 4096, 50, 14, 1, false⟩,
   ⟨18823, 18840, 4096, 50, 14, 1, false⟩, ⟨18840, 18857, 4096, 50, 14, 1, false⟩,
   ⟨18857, 18874, 4096, 50, 14, 1, false⟩, ⟨18874, 18891, 4096, 50, 14, 1, false⟩,
   ⟨18891, 18908, 4096, 50, 14, 1, false⟩, ⟨18908, 18925, 4096, 50, 14, 1, false⟩,
   ⟨18925, 18942, 4096, 50, 14, 1, false⟩, ⟨18942, 18959, 4096, 50, 14, 1, false⟩,
   ⟨18959, 18976, 4096, 50, 14, 1, false⟩, ⟨9488, 9505, 2048, 44, 17, 1, false⟩,
   ⟨9505, 9522, 2048, 44, 16, 1, false⟩, ⟨9522, 9539, 2048, 44, 16, 1, false⟩,
   ⟨9539, 9556, 2048, 44, 15, 1, false⟩, ⟨9556, 9573, 2048, 44, 15, 1, false⟩,
   ⟨9573, 9590, 2048, 44, 14, 1, false⟩, ⟨9590, 9607, 2048, 44, 14, 1, false⟩,
   ⟨9607, 9624, 2048, 44, 14, 1, false⟩, ⟨9624, 9641, 2048, 44, 14, 1, false⟩,
   ⟨9641, 9658, 2048, 44, 14, 1, false⟩, ⟨9658, 9675, 2048, 44, 14, 1, false⟩,
   ⟨9675, 9692, 2048, 44, 14, 1, false⟩, ⟨9692, 9709, 2048, 44, 14, 1, false⟩,
   ⟨9709, 9726, 2048, 44, 13, 1, false⟩, ⟨9726, 9743, 2048, 44, 13, 1, false⟩,
   ⟨9743, 9760, 2048, 44, 13, 1, false⟩]
private theorem m9t02_07b_od3_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_07b_pPos m9t02_07b_pNeg m9t02_07b_pPosCol m9t02_07b_pNegCol
      1033 1034 2775 2776 2000 3 48 1 9760 2048 9216 2048 m9t02_07b_od3_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g1_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g1_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g1_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g1_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g1_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g1_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g1_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g1_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g1_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g1_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g1_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g1_38 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_07b_od3_g1 :
    OnRect 1033 1034 2775 2776 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_07b_alpha 48 1 3
        9216 2048 9760 2048) :=
  m9t02_07b_gOddSeg 3 9216 2048 (by decide) 9760 2048 (by decide)
    m9t02_07b_od3_g1_boxes rfl m9t02_07b_od3_g1_ok

private theorem m9t02_07b_od3_g2_0 :
    m9t02_07b_odBoxOk 3
      ⟨2787, 2794, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g2_1 :
    m9t02_07b_odBoxOk 3
      ⟨2794, 2801, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g2_2 :
    m9t02_07b_odBoxOk 3
      ⟨2801, 2808, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g2_3 :
    m9t02_07b_odBoxOk 3
      ⟨2808, 2815, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g2_4 :
    m9t02_07b_odBoxOk 3
      ⟨2815, 2822, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g2_5 :
    m9t02_07b_odBoxOk 3
      ⟨2822, 2829, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g2_6 :
    m9t02_07b_odBoxOk 3
      ⟨2829, 2836, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od3_g2_7 :
    m9t02_07b_odBoxOk 3
      ⟨2836, 2843, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private def m9t02_07b_od3_g2_boxes : List OddFastBox :=
  [⟨2787, 2794, 512, 43, 14, 1, false⟩, ⟨2794, 2801, 512, 43, 14, 1, false⟩,
   ⟨2801, 2808, 512, 43, 14, 1, false⟩, ⟨2808, 2815, 512, 43, 14, 1, false⟩,
   ⟨2815, 2822, 512, 43, 14, 1, false⟩, ⟨2822, 2829, 512, 43, 14, 1, false⟩,
   ⟨2829, 2836, 512, 43, 14, 1, false⟩, ⟨2836, 2843, 512, 43, 14, 1, false⟩]
private theorem m9t02_07b_od3_g2_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_07b_pPos m9t02_07b_pNeg m9t02_07b_pPosCol m9t02_07b_pNegCol
      1033 1034 2775 2776 2000 3 48 1 2843 512 2787 512 m9t02_07b_od3_g2_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g2_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g2_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g2_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g2_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g2_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g2_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g2_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od3_g2_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_07b_od3_g2 :
    OnRect 1033 1034 2775 2776 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_07b_alpha 48 1 3
        2787 512 2843 512) :=
  m9t02_07b_gOddSeg 3 2787 512 (by decide) 2843 512 (by decide)
    m9t02_07b_od3_g2_boxes rfl m9t02_07b_od3_g2_ok

private theorem m9t02_07b_od4_g0_0 :
    m9t02_07b_odBoxOk 4
      ⟨6241, 6249, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_g0_1 :
    m9t02_07b_odBoxOk 4
      ⟨6249, 6257, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_g0_2 :
    m9t02_07b_odBoxOk 4
      ⟨6257, 6265, 1024, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_g0_3 :
    m9t02_07b_odBoxOk 4
      ⟨6265, 6269, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_g0_4 :
    m9t02_07b_odBoxOk 4
      ⟨6269, 6277, 1024, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_g0_5 :
    m9t02_07b_odBoxOk 4
      ⟨6277, 6285, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_g0_6 :
    m9t02_07b_odBoxOk 4
      ⟨6285, 6293, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od4_g0_7 :
    m9t02_07b_odBoxOk 4
      ⟨6293, 6305, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t02_07b_od4_g0_boxes : List OddFastBox :=
  [⟨6241, 6249, 1024, 42, 13, 1, false⟩, ⟨6249, 6257, 1024, 42, 14, 1, false⟩,
   ⟨6257, 6265, 1024, 42, 16, 1, false⟩, ⟨6265, 6269, 1024, 48, 14, 1, false⟩,
   ⟨6269, 6277, 1024, 42, 16, 1, false⟩, ⟨6277, 6285, 1024, 42, 15, 1, false⟩,
   ⟨6285, 6293, 1024, 42, 13, 1, false⟩, ⟨6293, 6305, 1024, 42, 13, 1, false⟩]
private theorem m9t02_07b_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_07b_pPos m9t02_07b_pNeg m9t02_07b_pPosCol m9t02_07b_pNegCol
      1033 1034 2775 2776 2000 4 48 1 6305 1024 6241 1024 m9t02_07b_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od4_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_07b_od4_g0 :
    OnRect 1033 1034 2775 2776 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_07b_alpha 48 1 4
        6241 1024 6305 1024) :=
  m9t02_07b_gOddSeg 4 6241 1024 (by decide) 6305 1024 (by decide)
    m9t02_07b_od4_g0_boxes rfl m9t02_07b_od4_g0_ok

private theorem m9t02_07b_od5_g0_0 :
    m9t02_07b_odBoxOk 5
      ⟨3280, 3287, 512, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od5_g0_1 :
    m9t02_07b_odBoxOk 5
      ⟨3287, 3294, 512, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od5_g0_2 :
    m9t02_07b_odBoxOk 5
      ⟨3294, 3301, 512, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od5_g0_3 :
    m9t02_07b_odBoxOk 5
      ⟨3301, 3308, 512, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od5_g0_4 :
    m9t02_07b_odBoxOk 5
      ⟨3308, 3315, 512, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od5_g0_5 :
    m9t02_07b_odBoxOk 5
      ⟨3315, 3322, 512, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od5_g0_6 :
    m9t02_07b_odBoxOk 5
      ⟨3322, 3329, 512, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od5_g0_7 :
    m9t02_07b_odBoxOk 5
      ⟨6658, 6665, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od5_g0_8 :
    m9t02_07b_odBoxOk 5
      ⟨6665, 6672, 1024, 48, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t02_07b_od5_g0_boxes : List OddFastBox :=
  [⟨3280, 3287, 512, 42, 14, 1, true⟩, ⟨3287, 3294, 512, 42, 14, 1, true⟩,
   ⟨3294, 3301, 512, 42, 14, 1, true⟩, ⟨3301, 3308, 512, 42, 14, 1, true⟩,
   ⟨3308, 3315, 512, 42, 14, 1, true⟩, ⟨3315, 3322, 512, 42, 14, 1, true⟩,
   ⟨3322, 3329, 512, 42, 14, 1, true⟩, ⟨6658, 6665, 1024, 48, 13, 1, false⟩,
   ⟨6665, 6672, 1024, 48, 12, 1, false⟩]
private theorem m9t02_07b_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_07b_pPos m9t02_07b_pNeg m9t02_07b_pPosCol m9t02_07b_pNegCol
      1033 1034 2775 2776 2000 5 48 1 6672 1024 3280 512 m9t02_07b_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od5_g0_8 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_07b_od5_g0 :
    OnRect 1033 1034 2775 2776 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_07b_alpha 48 1 5
        3280 512 6672 1024) :=
  m9t02_07b_gOddSeg 5 3280 512 (by decide) 6672 1024 (by decide)
    m9t02_07b_od5_g0_boxes rfl m9t02_07b_od5_g0_ok

private theorem m9t02_07b_od5_g1_0 :
    m9t02_07b_odBoxOk 5
      ⟨7018, 7027, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od5_g1_1 :
    m9t02_07b_odBoxOk 5
      ⟨7027, 7036, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od5_g1_2 :
    m9t02_07b_odBoxOk 5
      ⟨7036, 7045, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od5_g1_3 :
    m9t02_07b_odBoxOk 5
      ⟨7045, 7054, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od5_g1_4 :
    m9t02_07b_odBoxOk 5
      ⟨7054, 7063, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od5_g1_5 :
    m9t02_07b_odBoxOk 5
      ⟨7063, 7072, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od5_g1_6 :
    m9t02_07b_odBoxOk 5
      ⟨7072, 7081, 1024, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od5_g1_7 :
    m9t02_07b_odBoxOk 5
      ⟨14162, 14171, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od5_g1_8 :
    m9t02_07b_odBoxOk 5
      ⟨14171, 14180, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od5_g1_9 :
    m9t02_07b_odBoxOk 5
      ⟨14180, 14189, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od5_g1_10 :
    m9t02_07b_odBoxOk 5
      ⟨14189, 14198, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od5_g1_11 :
    m9t02_07b_odBoxOk 5
      ⟨14198, 14207, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od5_g1_12 :
    m9t02_07b_odBoxOk 5
      ⟨14207, 14216, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od5_g1_13 :
    m9t02_07b_odBoxOk 5
      ⟨14216, 14225, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od5_g1_14 :
    m9t02_07b_odBoxOk 5
      ⟨14225, 14234, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od5_g1_15 :
    m9t02_07b_odBoxOk 5
      ⟨14234, 14243, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od5_g1_16 :
    m9t02_07b_odBoxOk 5
      ⟨14243, 14261, 2048, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od5_g1_17 :
    m9t02_07b_odBoxOk 5
      ⟨14261, 14279, 2048, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od5_g1_18 :
    m9t02_07b_odBoxOk 5
      ⟨14279, 14297, 2048, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od5_g1_19 :
    m9t02_07b_odBoxOk 5
      ⟨28594, 28621, 4096, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od5_g1_20 :
    m9t02_07b_odBoxOk 5
      ⟨28621, 28648, 4096, 48, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t02_07b_od5_g1_boxes : List OddFastBox :=
  [⟨7018, 7027, 1024, 42, 13, 1, false⟩, ⟨7027, 7036, 1024, 42, 13, 1, false⟩,
   ⟨7036, 7045, 1024, 42, 13, 1, false⟩, ⟨7045, 7054, 1024, 42, 14, 1, false⟩,
   ⟨7054, 7063, 1024, 42, 14, 1, false⟩, ⟨7063, 7072, 1024, 42, 14, 1, false⟩,
   ⟨7072, 7081, 1024, 42, 16, 1, false⟩, ⟨14162, 14171, 2048, 48, 14, 1, false⟩,
   ⟨14171, 14180, 2048, 48, 14, 1, false⟩, ⟨14180, 14189, 2048, 48, 14, 1, false⟩,
   ⟨14189, 14198, 2048, 48, 14, 1, false⟩, ⟨14198, 14207, 2048, 48, 14, 1, false⟩,
   ⟨14207, 14216, 2048, 48, 14, 1, false⟩, ⟨14216, 14225, 2048, 48, 14, 1, false⟩,
   ⟨14225, 14234, 2048, 48, 14, 1, false⟩, ⟨14234, 14243, 2048, 48, 14, 1, false⟩,
   ⟨14243, 14261, 2048, 42, 16, 1, false⟩, ⟨14261, 14279, 2048, 42, 14, 1, false⟩,
   ⟨14279, 14297, 2048, 42, 14, 1, false⟩, ⟨28594, 28621, 4096, 48, 13, 1, false⟩,
   ⟨28621, 28648, 4096, 48, 13, 1, false⟩]
private theorem m9t02_07b_od5_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_07b_pPos m9t02_07b_pNeg m9t02_07b_pPosCol m9t02_07b_pNegCol
      1033 1034 2775 2776 2000 5 48 1 28648 4096 7018 1024 m9t02_07b_od5_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od5_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od5_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od5_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od5_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od5_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od5_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od5_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od5_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od5_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od5_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od5_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od5_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od5_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od5_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od5_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od5_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od5_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od5_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od5_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od5_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od5_g1_20 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_07b_od5_g1 :
    OnRect 1033 1034 2775 2776 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_07b_alpha 48 1 5
        7018 1024 28648 4096) :=
  m9t02_07b_gOddSeg 5 7018 1024 (by decide) 28648 4096 (by decide)
    m9t02_07b_od5_g1_boxes rfl m9t02_07b_od5_g1_ok

private theorem m9t02_07b_od6_g0_0 :
    m9t02_07b_odBoxOk 6
      ⟨8025, 8033, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od6_g0_1 :
    m9t02_07b_odBoxOk 6
      ⟨8033, 8041, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t02_07b_od6_g0_boxes : List OddFastBox :=
  [⟨8025, 8033, 1024, 41, 12, 1, false⟩, ⟨8033, 8041, 1024, 41, 12, 1, false⟩]
private theorem m9t02_07b_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_07b_pPos m9t02_07b_pNeg m9t02_07b_pPosCol m9t02_07b_pNegCol
      1033 1034 2775 2776 2000 6 48 1 8041 1024 8025 1024 m9t02_07b_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od6_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_07b_od6_g0 :
    OnRect 1033 1034 2775 2776 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_07b_alpha 48 1 6
        8025 1024 8041 1024) :=
  m9t02_07b_gOddSeg 6 8025 1024 (by decide) 8041 1024 (by decide)
    m9t02_07b_od6_g0_boxes rfl m9t02_07b_od6_g0_ok

private theorem m9t02_07b_od8_g0_0 :
    m9t02_07b_odBoxOk 8
      ⟨650, 651, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07b_od8_g0_1 :
    m9t02_07b_odBoxOk 8
      ⟨651, 652, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private def m9t02_07b_od8_g0_boxes : List OddFastBox :=
  [⟨650, 651, 64, 38, 10, 1, false⟩, ⟨651, 652, 64, 38, 10, 1, false⟩]
private theorem m9t02_07b_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_07b_pPos m9t02_07b_pNeg m9t02_07b_pPosCol m9t02_07b_pNegCol
      1033 1034 2775 2776 2000 8 48 1 652 64 650 64 m9t02_07b_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07b_od8_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_07b_od8_g0 :
    OnRect 1033 1034 2775 2776 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_07b_alpha 48 1 8
        650 64 652 64) :=
  m9t02_07b_gOddSeg 8 650 64 (by decide) 652 64 (by decide)
    m9t02_07b_od8_g0_boxes rfl m9t02_07b_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
