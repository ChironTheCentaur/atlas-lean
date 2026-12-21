/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0207aCore

/-!
# Tile-level gap boxes for `m9t02_07a` (windows the parent `pcp015` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m9t02_07a_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m9t02_07a_m11 m9t02_07a_m12 m9t02_07a_m22
      m9t02_07a_m11Col m9t02_07a_m12Col m9t02_07a_m22Col
      m9t02_07a_hsI m9t02_07a_hσI m9t02_07a_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1032 1033 2775 2776 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t02_07a_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t02_07a_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m9t02_07a_m11 m9t02_07a_m12 m9t02_07a_m22
    m9t02_07a_m11Col m9t02_07a_m12Col m9t02_07a_m22Col
    (by decide) (by decide) (by decide) m9t02_07a_mat_ok
    m9t02_07a_m11Col_ok m9t02_07a_m12Col_ok m9t02_07a_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m9t02_07a_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m9t02_07a_pPos m9t02_07a_pNeg
      m9t02_07a_pPosCol m9t02_07a_pNegCol
      1032 1033 2775 2776 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1032 1033 2775 2776 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_07a_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m9t02_07a_δ0I.Mem s35_scale
      (((2775 + 2776 - (1032 + 1033) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m9t02_07a_hδI.Mem s35_scale
      (((2776 - 2775 + (1033 - 1032) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t02_07a_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t02_07a_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m9t02_07a_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m9t02_07a_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t02_07a_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m9t02_07a_psi_ok
    m9t02_07a_pPosCol_ok m9t02_07a_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m9t02_07a_od0_g0_0 :
    m9t02_07a_odBoxOk 0
      ⟨1749, 1753, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od0_g0_1 :
    m9t02_07a_odBoxOk 0
      ⟨1753, 1757, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t02_07a_od0_g0_boxes : List OddFastBox :=
  [⟨1749, 1753, 256, 42, 12, 1, false⟩, ⟨1753, 1757, 256, 42, 12, 1, false⟩]
private theorem m9t02_07a_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_07a_pPos m9t02_07a_pNeg m9t02_07a_pPosCol m9t02_07a_pNegCol
      1032 1033 2775 2776 2000 0 48 1 1757 256 1749 256 m9t02_07a_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od0_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_07a_od0_g0 :
    OnRect 1032 1033 2775 2776 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_07a_alpha 48 1 0
        1749 256 1757 256) :=
  m9t02_07a_gOddSeg 0 1749 256 (by decide) 1757 256 (by decide)
    m9t02_07a_od0_g0_boxes rfl m9t02_07a_od0_g0_ok

private theorem m9t02_07a_od2_g0_0 :
    m9t02_07a_odBoxOk 2
      ⟨7984, 8013, 2048, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g0_1 :
    m9t02_07a_odBoxOk 2
      ⟨8013, 8042, 2048, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g0_2 :
    m9t02_07a_odBoxOk 2
      ⟨8042, 8071, 2048, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g0_3 :
    m9t02_07a_odBoxOk 2
      ⟨8071, 8100, 2048, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g0_4 :
    m9t02_07a_odBoxOk 2
      ⟨8100, 8129, 2048, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g0_5 :
    m9t02_07a_odBoxOk 2
      ⟨8129, 8158, 2048, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g0_6 :
    m9t02_07a_odBoxOk 2
      ⟨8158, 8187, 2048, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g0_7 :
    m9t02_07a_odBoxOk 2
      ⟨8187, 8216, 2048, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g0_8 :
    m9t02_07a_odBoxOk 2
      ⟨8216, 8245, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g0_9 :
    m9t02_07a_odBoxOk 2
      ⟨8245, 8274, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g0_10 :
    m9t02_07a_odBoxOk 2
      ⟨8274, 8303, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g0_11 :
    m9t02_07a_odBoxOk 2
      ⟨8303, 8332, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g0_12 :
    m9t02_07a_odBoxOk 2
      ⟨8332, 8361, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g0_13 :
    m9t02_07a_odBoxOk 2
      ⟨8361, 8390, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g0_14 :
    m9t02_07a_odBoxOk 2
      ⟨8390, 8419, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g0_15 :
    m9t02_07a_odBoxOk 2
      ⟨8419, 8448, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g0_16 :
    m9t02_07a_odBoxOk 2
      ⟨8448, 8477, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g0_17 :
    m9t02_07a_odBoxOk 2
      ⟨8477, 8506, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g0_18 :
    m9t02_07a_odBoxOk 2
      ⟨8506, 8535, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g0_19 :
    m9t02_07a_odBoxOk 2
      ⟨8535, 8564, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g0_20 :
    m9t02_07a_odBoxOk 2
      ⟨8564, 8593, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g0_21 :
    m9t02_07a_odBoxOk 2
      ⟨8593, 8622, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g0_22 :
    m9t02_07a_odBoxOk 2
      ⟨8622, 8651, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g0_23 :
    m9t02_07a_odBoxOk 2
      ⟨8651, 8680, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g0_24 :
    m9t02_07a_odBoxOk 2
      ⟨8680, 8709, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g0_25 :
    m9t02_07a_odBoxOk 2
      ⟨8709, 8738, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g0_26 :
    m9t02_07a_odBoxOk 2
      ⟨8738, 8767, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g0_27 :
    m9t02_07a_odBoxOk 2
      ⟨8767, 8796, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g0_28 :
    m9t02_07a_odBoxOk 2
      ⟨8796, 8825, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g0_29 :
    m9t02_07a_odBoxOk 2
      ⟨8825, 8854, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g0_30 :
    m9t02_07a_odBoxOk 2
      ⟨8854, 8883, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g0_31 :
    m9t02_07a_odBoxOk 2
      ⟨8883, 8912, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t02_07a_od2_g0_boxes : List OddFastBox :=
  [⟨7984, 8013, 2048, 45, 13, 1, false⟩, ⟨8013, 8042, 2048, 45, 13, 1, false⟩,
   ⟨8042, 8071, 2048, 45, 14, 1, false⟩, ⟨8071, 8100, 2048, 45, 14, 1, false⟩,
   ⟨8100, 8129, 2048, 45, 14, 1, false⟩, ⟨8129, 8158, 2048, 45, 14, 1, false⟩,
   ⟨8158, 8187, 2048, 45, 14, 1, false⟩, ⟨8187, 8216, 2048, 45, 14, 1, false⟩,
   ⟨8216, 8245, 2048, 44, 14, 1, false⟩, ⟨8245, 8274, 2048, 44, 15, 1, false⟩,
   ⟨8274, 8303, 2048, 44, 14, 1, false⟩, ⟨8303, 8332, 2048, 44, 14, 1, false⟩,
   ⟨8332, 8361, 2048, 44, 14, 1, false⟩, ⟨8361, 8390, 2048, 44, 14, 1, false⟩,
   ⟨8390, 8419, 2048, 44, 14, 1, false⟩, ⟨8419, 8448, 2048, 44, 14, 1, false⟩,
   ⟨8448, 8477, 2048, 44, 14, 1, false⟩, ⟨8477, 8506, 2048, 44, 14, 1, false⟩,
   ⟨8506, 8535, 2048, 44, 14, 1, false⟩, ⟨8535, 8564, 2048, 44, 13, 1, false⟩,
   ⟨8564, 8593, 2048, 44, 13, 1, false⟩, ⟨8593, 8622, 2048, 44, 13, 1, false⟩,
   ⟨8622, 8651, 2048, 44, 13, 1, false⟩, ⟨8651, 8680, 2048, 44, 13, 1, false⟩,
   ⟨8680, 8709, 2048, 44, 13, 1, false⟩, ⟨8709, 8738, 2048, 44, 13, 1, false⟩,
   ⟨8738, 8767, 2048, 44, 13, 1, false⟩, ⟨8767, 8796, 2048, 44, 13, 1, false⟩,
   ⟨8796, 8825, 2048, 44, 13, 1, false⟩, ⟨8825, 8854, 2048, 44, 13, 1, false⟩,
   ⟨8854, 8883, 2048, 44, 13, 1, false⟩, ⟨8883, 8912, 2048, 44, 13, 1, false⟩]
private theorem m9t02_07a_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_07a_pPos m9t02_07a_pNeg m9t02_07a_pPosCol m9t02_07a_pNegCol
      1032 1033 2775 2776 2000 2 48 1 8912 2048 7984 2048 m9t02_07a_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g0_31 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_07a_od2_g0 :
    OnRect 1032 1033 2775 2776 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_07a_alpha 48 1 2
        7984 2048 8912 2048) :=
  m9t02_07a_gOddSeg 2 7984 2048 (by decide) 8912 2048 (by decide)
    m9t02_07a_od2_g0_boxes rfl m9t02_07a_od2_g0_ok

private theorem m9t02_07a_od2_g1_0 :
    m9t02_07a_odBoxOk 2
      ⟨4934, 4951, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g1_1 :
    m9t02_07a_odBoxOk 2
      ⟨4951, 4968, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g1_2 :
    m9t02_07a_odBoxOk 2
      ⟨4968, 4985, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g1_3 :
    m9t02_07a_odBoxOk 2
      ⟨4985, 5002, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g1_4 :
    m9t02_07a_odBoxOk 2
      ⟨5002, 5019, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g1_5 :
    m9t02_07a_odBoxOk 2
      ⟨5019, 5036, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g1_6 :
    m9t02_07a_odBoxOk 2
      ⟨5036, 5053, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g1_7 :
    m9t02_07a_odBoxOk 2
      ⟨5053, 5070, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g1_8 :
    m9t02_07a_odBoxOk 2
      ⟨5070, 5087, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g1_9 :
    m9t02_07a_odBoxOk 2
      ⟨5087, 5104, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g1_10 :
    m9t02_07a_odBoxOk 2
      ⟨5104, 5121, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g1_11 :
    m9t02_07a_odBoxOk 2
      ⟨5121, 5138, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g1_12 :
    m9t02_07a_odBoxOk 2
      ⟨5138, 5155, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g1_13 :
    m9t02_07a_odBoxOk 2
      ⟨5155, 5172, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g1_14 :
    m9t02_07a_odBoxOk 2
      ⟨5172, 5189, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g1_15 :
    m9t02_07a_odBoxOk 2
      ⟨5189, 5206, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g1_16 :
    m9t02_07a_odBoxOk 2
      ⟨5206, 5223, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g1_17 :
    m9t02_07a_odBoxOk 2
      ⟨5223, 5240, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g1_18 :
    m9t02_07a_odBoxOk 2
      ⟨5240, 5257, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g1_19 :
    m9t02_07a_odBoxOk 2
      ⟨5257, 5274, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g1_20 :
    m9t02_07a_odBoxOk 2
      ⟨5274, 5291, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g1_21 :
    m9t02_07a_odBoxOk 2
      ⟨5291, 5308, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g1_22 :
    m9t02_07a_odBoxOk 2
      ⟨5308, 5325, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g1_23 :
    m9t02_07a_odBoxOk 2
      ⟨5325, 5342, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g1_24 :
    m9t02_07a_odBoxOk 2
      ⟨5342, 5359, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g1_25 :
    m9t02_07a_odBoxOk 2
      ⟨5359, 5376, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g1_26 :
    m9t02_07a_odBoxOk 2
      ⟨5376, 5393, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g1_27 :
    m9t02_07a_odBoxOk 2
      ⟨5393, 5410, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g1_28 :
    m9t02_07a_odBoxOk 2
      ⟨5410, 5427, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g1_29 :
    m9t02_07a_odBoxOk 2
      ⟨5427, 5444, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g1_30 :
    m9t02_07a_odBoxOk 2
      ⟨5444, 5461, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od2_g1_31 :
    m9t02_07a_odBoxOk 2
      ⟨5461, 5478, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t02_07a_od2_g1_boxes : List OddFastBox :=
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
private theorem m9t02_07a_od2_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_07a_pPos m9t02_07a_pNeg m9t02_07a_pPosCol m9t02_07a_pNegCol
      1032 1033 2775 2776 2000 2 48 1 5478 1024 4934 1024 m9t02_07a_od2_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g1_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g1_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g1_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g1_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od2_g1_31 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_07a_od2_g1 :
    OnRect 1032 1033 2775 2776 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_07a_alpha 48 1 2
        4934 1024 5478 1024) :=
  m9t02_07a_gOddSeg 2 4934 1024 (by decide) 5478 1024 (by decide)
    m9t02_07a_od2_g1_boxes rfl m9t02_07a_od2_g1_ok

private theorem m9t02_07a_od3_g0_0 :
    m9t02_07a_odBoxOk 3
      ⟨256, 257, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private def m9t02_07a_od3_g0_boxes : List OddFastBox :=
  [⟨256, 257, 64, 44, 15, 1, true⟩]
private theorem m9t02_07a_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_07a_pPos m9t02_07a_pNeg m9t02_07a_pPosCol m9t02_07a_pNegCol
      1032 1033 2775 2776 2000 3 48 1 257 64 256 64 m9t02_07a_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_07a_od3_g0 :
    OnRect 1032 1033 2775 2776 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_07a_alpha 48 1 3
        256 64 257 64) :=
  m9t02_07a_gOddSeg 3 256 64 (by decide) 257 64 (by decide)
    m9t02_07a_od3_g0_boxes rfl m9t02_07a_od3_g0_ok

private theorem m9t02_07a_od3_g1_0 :
    m9t02_07a_odBoxOk 3
      ⟨9216, 9233, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od3_g1_1 :
    m9t02_07a_odBoxOk 3
      ⟨9233, 9250, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od3_g1_2 :
    m9t02_07a_odBoxOk 3
      ⟨9250, 9267, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od3_g1_3 :
    m9t02_07a_odBoxOk 3
      ⟨9267, 9284, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od3_g1_4 :
    m9t02_07a_odBoxOk 3
      ⟨9284, 9301, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od3_g1_5 :
    m9t02_07a_odBoxOk 3
      ⟨9301, 9318, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od3_g1_6 :
    m9t02_07a_odBoxOk 3
      ⟨9318, 9335, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od3_g1_7 :
    m9t02_07a_odBoxOk 3
      ⟨9335, 9352, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od3_g1_8 :
    m9t02_07a_odBoxOk 3
      ⟨9352, 9369, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od3_g1_9 :
    m9t02_07a_odBoxOk 3
      ⟨9369, 9386, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od3_g1_10 :
    m9t02_07a_odBoxOk 3
      ⟨9386, 9403, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od3_g1_11 :
    m9t02_07a_odBoxOk 3
      ⟨9403, 9420, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od3_g1_12 :
    m9t02_07a_odBoxOk 3
      ⟨9420, 9437, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od3_g1_13 :
    m9t02_07a_odBoxOk 3
      ⟨9437, 9454, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od3_g1_14 :
    m9t02_07a_odBoxOk 3
      ⟨9454, 9471, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od3_g1_15 :
    m9t02_07a_odBoxOk 3
      ⟨9471, 9488, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od3_g1_16 :
    m9t02_07a_odBoxOk 3
      ⟨9488, 9505, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od3_g1_17 :
    m9t02_07a_odBoxOk 3
      ⟨9505, 9522, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od3_g1_18 :
    m9t02_07a_odBoxOk 3
      ⟨9522, 9539, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od3_g1_19 :
    m9t02_07a_odBoxOk 3
      ⟨9539, 9556, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od3_g1_20 :
    m9t02_07a_odBoxOk 3
      ⟨9556, 9573, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od3_g1_21 :
    m9t02_07a_odBoxOk 3
      ⟨9573, 9590, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od3_g1_22 :
    m9t02_07a_odBoxOk 3
      ⟨9590, 9607, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od3_g1_23 :
    m9t02_07a_odBoxOk 3
      ⟨9607, 9624, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od3_g1_24 :
    m9t02_07a_odBoxOk 3
      ⟨9624, 9641, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od3_g1_25 :
    m9t02_07a_odBoxOk 3
      ⟨9641, 9658, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od3_g1_26 :
    m9t02_07a_odBoxOk 3
      ⟨9658, 9675, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od3_g1_27 :
    m9t02_07a_odBoxOk 3
      ⟨9675, 9692, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od3_g1_28 :
    m9t02_07a_odBoxOk 3
      ⟨9692, 9709, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od3_g1_29 :
    m9t02_07a_odBoxOk 3
      ⟨9709, 9726, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od3_g1_30 :
    m9t02_07a_odBoxOk 3
      ⟨9726, 9743, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od3_g1_31 :
    m9t02_07a_odBoxOk 3
      ⟨9743, 9760, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t02_07a_od3_g1_boxes : List OddFastBox :=
  [⟨9216, 9233, 2048, 44, 14, 1, false⟩, ⟨9233, 9250, 2048, 44, 14, 1, false⟩,
   ⟨9250, 9267, 2048, 44, 14, 1, false⟩, ⟨9267, 9284, 2048, 44, 14, 1, false⟩,
   ⟨9284, 9301, 2048, 44, 14, 1, false⟩, ⟨9301, 9318, 2048, 44, 14, 1, false⟩,
   ⟨9318, 9335, 2048, 44, 14, 1, false⟩, ⟨9335, 9352, 2048, 44, 14, 1, false⟩,
   ⟨9352, 9369, 2048, 44, 15, 1, false⟩, ⟨9369, 9386, 2048, 44, 15, 1, false⟩,
   ⟨9386, 9403, 2048, 44, 15, 1, false⟩, ⟨9403, 9420, 2048, 44, 15, 1, false⟩,
   ⟨9420, 9437, 2048, 44, 15, 1, false⟩, ⟨9437, 9454, 2048, 44, 15, 1, false⟩,
   ⟨9454, 9471, 2048, 44, 15, 1, false⟩, ⟨9471, 9488, 2048, 44, 15, 1, false⟩,
   ⟨9488, 9505, 2048, 44, 14, 1, false⟩, ⟨9505, 9522, 2048, 44, 14, 1, false⟩,
   ⟨9522, 9539, 2048, 44, 14, 1, false⟩, ⟨9539, 9556, 2048, 44, 14, 1, false⟩,
   ⟨9556, 9573, 2048, 44, 14, 1, false⟩, ⟨9573, 9590, 2048, 44, 14, 1, false⟩,
   ⟨9590, 9607, 2048, 44, 14, 1, false⟩, ⟨9607, 9624, 2048, 44, 14, 1, false⟩,
   ⟨9624, 9641, 2048, 44, 14, 1, false⟩, ⟨9641, 9658, 2048, 44, 14, 1, false⟩,
   ⟨9658, 9675, 2048, 44, 13, 1, false⟩, ⟨9675, 9692, 2048, 44, 13, 1, false⟩,
   ⟨9692, 9709, 2048, 44, 13, 1, false⟩, ⟨9709, 9726, 2048, 44, 13, 1, false⟩,
   ⟨9726, 9743, 2048, 44, 13, 1, false⟩, ⟨9743, 9760, 2048, 44, 13, 1, false⟩]
private theorem m9t02_07a_od3_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_07a_pPos m9t02_07a_pNeg m9t02_07a_pPosCol m9t02_07a_pNegCol
      1032 1033 2775 2776 2000 3 48 1 9760 2048 9216 2048 m9t02_07a_od3_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g1_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g1_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g1_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g1_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g1_31 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_07a_od3_g1 :
    OnRect 1032 1033 2775 2776 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_07a_alpha 48 1 3
        9216 2048 9760 2048) :=
  m9t02_07a_gOddSeg 3 9216 2048 (by decide) 9760 2048 (by decide)
    m9t02_07a_od3_g1_boxes rfl m9t02_07a_od3_g1_ok

private theorem m9t02_07a_od3_g2_0 :
    m9t02_07a_odBoxOk 3
      ⟨2787, 2794, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od3_g2_1 :
    m9t02_07a_odBoxOk 3
      ⟨2794, 2801, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od3_g2_2 :
    m9t02_07a_odBoxOk 3
      ⟨2801, 2808, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od3_g2_3 :
    m9t02_07a_odBoxOk 3
      ⟨2808, 2815, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od3_g2_4 :
    m9t02_07a_odBoxOk 3
      ⟨2815, 2822, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od3_g2_5 :
    m9t02_07a_odBoxOk 3
      ⟨2822, 2829, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od3_g2_6 :
    m9t02_07a_odBoxOk 3
      ⟨2829, 2836, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od3_g2_7 :
    m9t02_07a_odBoxOk 3
      ⟨2836, 2843, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t02_07a_od3_g2_boxes : List OddFastBox :=
  [⟨2787, 2794, 512, 43, 13, 1, false⟩, ⟨2794, 2801, 512, 43, 13, 1, false⟩,
   ⟨2801, 2808, 512, 43, 13, 1, false⟩, ⟨2808, 2815, 512, 43, 13, 1, false⟩,
   ⟨2815, 2822, 512, 43, 13, 1, false⟩, ⟨2822, 2829, 512, 43, 13, 1, false⟩,
   ⟨2829, 2836, 512, 43, 13, 1, false⟩, ⟨2836, 2843, 512, 43, 13, 1, false⟩]
private theorem m9t02_07a_od3_g2_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_07a_pPos m9t02_07a_pNeg m9t02_07a_pPosCol m9t02_07a_pNegCol
      1032 1033 2775 2776 2000 3 48 1 2843 512 2787 512 m9t02_07a_od3_g2_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g2_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g2_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g2_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g2_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g2_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g2_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g2_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od3_g2_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_07a_od3_g2 :
    OnRect 1032 1033 2775 2776 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_07a_alpha 48 1 3
        2787 512 2843 512) :=
  m9t02_07a_gOddSeg 3 2787 512 (by decide) 2843 512 (by decide)
    m9t02_07a_od3_g2_boxes rfl m9t02_07a_od3_g2_ok

private theorem m9t02_07a_od4_g0_0 :
    m9t02_07a_odBoxOk 4
      ⟨6241, 6249, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od4_g0_1 :
    m9t02_07a_odBoxOk 4
      ⟨6249, 6257, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od4_g0_2 :
    m9t02_07a_odBoxOk 4
      ⟨6257, 6265, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od4_g0_3 :
    m9t02_07a_odBoxOk 4
      ⟨6265, 6273, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od4_g0_4 :
    m9t02_07a_odBoxOk 4
      ⟨6273, 6281, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od4_g0_5 :
    m9t02_07a_odBoxOk 4
      ⟨6281, 6297, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od4_g0_6 :
    m9t02_07a_odBoxOk 4
      ⟨6297, 6305, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t02_07a_od4_g0_boxes : List OddFastBox :=
  [⟨6241, 6249, 1024, 42, 13, 1, false⟩, ⟨6249, 6257, 1024, 42, 13, 1, false⟩,
   ⟨6257, 6265, 1024, 42, 13, 1, false⟩, ⟨6265, 6273, 1024, 42, 13, 1, false⟩,
   ⟨6273, 6281, 1024, 42, 13, 1, false⟩, ⟨6281, 6297, 1024, 42, 15, 1, false⟩,
   ⟨6297, 6305, 1024, 42, 12, 1, false⟩]
private theorem m9t02_07a_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_07a_pPos m9t02_07a_pNeg m9t02_07a_pPosCol m9t02_07a_pNegCol
      1032 1033 2775 2776 2000 4 48 1 6305 1024 6241 1024 m9t02_07a_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od4_g0_6 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_07a_od4_g0 :
    OnRect 1032 1033 2775 2776 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_07a_alpha 48 1 4
        6241 1024 6305 1024) :=
  m9t02_07a_gOddSeg 4 6241 1024 (by decide) 6305 1024 (by decide)
    m9t02_07a_od4_g0_boxes rfl m9t02_07a_od4_g0_ok

private theorem m9t02_07a_od5_g0_0 :
    m9t02_07a_odBoxOk 5
      ⟨3280, 3287, 512, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od5_g0_1 :
    m9t02_07a_odBoxOk 5
      ⟨3287, 3294, 512, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od5_g0_2 :
    m9t02_07a_odBoxOk 5
      ⟨3294, 3301, 512, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od5_g0_3 :
    m9t02_07a_odBoxOk 5
      ⟨3301, 3308, 512, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od5_g0_4 :
    m9t02_07a_odBoxOk 5
      ⟨3308, 3315, 512, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od5_g0_5 :
    m9t02_07a_odBoxOk 5
      ⟨3315, 3322, 512, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od5_g0_6 :
    m9t02_07a_odBoxOk 5
      ⟨3322, 3329, 512, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od5_g0_7 :
    m9t02_07a_odBoxOk 5
      ⟨3329, 3336, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private def m9t02_07a_od5_g0_boxes : List OddFastBox :=
  [⟨3280, 3287, 512, 42, 13, 1, true⟩, ⟨3287, 3294, 512, 42, 13, 1, true⟩,
   ⟨3294, 3301, 512, 42, 13, 1, true⟩, ⟨3301, 3308, 512, 42, 13, 1, true⟩,
   ⟨3308, 3315, 512, 42, 13, 1, true⟩, ⟨3315, 3322, 512, 42, 13, 1, true⟩,
   ⟨3322, 3329, 512, 42, 13, 1, true⟩, ⟨3329, 3336, 512, 42, 14, 1, false⟩]
private theorem m9t02_07a_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_07a_pPos m9t02_07a_pNeg m9t02_07a_pPosCol m9t02_07a_pNegCol
      1032 1033 2775 2776 2000 5 48 1 3336 512 3280 512 m9t02_07a_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od5_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_07a_od5_g0 :
    OnRect 1032 1033 2775 2776 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_07a_alpha 48 1 5
        3280 512 3336 512) :=
  m9t02_07a_gOddSeg 5 3280 512 (by decide) 3336 512 (by decide)
    m9t02_07a_od5_g0_boxes rfl m9t02_07a_od5_g0_ok

private theorem m9t02_07a_od5_g1_0 :
    m9t02_07a_odBoxOk 5
      ⟨3509, 3518, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od5_g1_1 :
    m9t02_07a_odBoxOk 5
      ⟨7036, 7045, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od5_g1_2 :
    m9t02_07a_odBoxOk 5
      ⟨7045, 7054, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od5_g1_3 :
    m9t02_07a_odBoxOk 5
      ⟨7054, 7063, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od5_g1_4 :
    m9t02_07a_odBoxOk 5
      ⟨7063, 7072, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od5_g1_5 :
    m9t02_07a_odBoxOk 5
      ⟨7072, 7081, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od5_g1_6 :
    m9t02_07a_odBoxOk 5
      ⟨7081, 7090, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od5_g1_7 :
    m9t02_07a_odBoxOk 5
      ⟨7090, 7099, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od5_g1_8 :
    m9t02_07a_odBoxOk 5
      ⟨7099, 7108, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od5_g1_9 :
    m9t02_07a_odBoxOk 5
      ⟨7108, 7117, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od5_g1_10 :
    m9t02_07a_odBoxOk 5
      ⟨7117, 7126, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od5_g1_11 :
    m9t02_07a_odBoxOk 5
      ⟨7126, 7135, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od5_g1_12 :
    m9t02_07a_odBoxOk 5
      ⟨7135, 7144, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_07a_od5_g1_13 :
    m9t02_07a_odBoxOk 5
      ⟨3572, 3581, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
private def m9t02_07a_od5_g1_boxes : List OddFastBox :=
  [⟨3509, 3518, 512, 42, 14, 1, false⟩, ⟨7036, 7045, 1024, 42, 12, 1, false⟩,
   ⟨7045, 7054, 1024, 42, 12, 1, false⟩, ⟨7054, 7063, 1024, 42, 12, 1, false⟩,
   ⟨7063, 7072, 1024, 42, 12, 1, false⟩, ⟨7072, 7081, 1024, 42, 12, 1, false⟩,
   ⟨7081, 7090, 1024, 42, 12, 1, false⟩, ⟨7090, 7099, 1024, 42, 12, 1, false⟩,
   ⟨7099, 7108, 1024, 42, 12, 1, false⟩, ⟨7108, 7117, 1024, 42, 12, 1, false⟩,
   ⟨7117, 7126, 1024, 42, 12, 1, false⟩, ⟨7126, 7135, 1024, 42, 12, 1, false⟩,
   ⟨7135, 7144, 1024, 42, 12, 1, false⟩, ⟨3572, 3581, 512, 42, 15, 1, false⟩]
private theorem m9t02_07a_od5_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_07a_pPos m9t02_07a_pNeg m9t02_07a_pPosCol m9t02_07a_pNegCol
      1032 1033 2775 2776 2000 5 48 1 3581 512 3509 512 m9t02_07a_od5_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od5_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od5_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od5_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od5_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od5_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od5_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od5_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od5_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od5_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od5_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od5_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od5_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od5_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od5_g1_13 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_07a_od5_g1 :
    OnRect 1032 1033 2775 2776 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_07a_alpha 48 1 5
        3509 512 3581 512) :=
  m9t02_07a_gOddSeg 5 3509 512 (by decide) 3581 512 (by decide)
    m9t02_07a_od5_g1_boxes rfl m9t02_07a_od5_g1_ok

private theorem m9t02_07a_od6_g0_0 :
    m9t02_07a_odBoxOk 6
      ⟨8025, 8041, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t02_07a_od6_g0_boxes : List OddFastBox :=
  [⟨8025, 8041, 1024, 41, 12, 1, false⟩]
private theorem m9t02_07a_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_07a_pPos m9t02_07a_pNeg m9t02_07a_pPosCol m9t02_07a_pNegCol
      1032 1033 2775 2776 2000 6 48 1 8041 1024 8025 1024 m9t02_07a_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od6_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_07a_od6_g0 :
    OnRect 1032 1033 2775 2776 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_07a_alpha 48 1 6
        8025 1024 8041 1024) :=
  m9t02_07a_gOddSeg 6 8025 1024 (by decide) 8041 1024 (by decide)
    m9t02_07a_od6_g0_boxes rfl m9t02_07a_od6_g0_ok

private theorem m9t02_07a_od8_g0_0 :
    m9t02_07a_odBoxOk 8
      ⟨325, 326, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private def m9t02_07a_od8_g0_boxes : List OddFastBox :=
  [⟨325, 326, 32, 38, 11, 1, false⟩]
private theorem m9t02_07a_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t02_07a_pPos m9t02_07a_pNeg m9t02_07a_pPosCol m9t02_07a_pNegCol
      1032 1033 2775 2776 2000 8 48 1 326 32 325 32 m9t02_07a_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t02_07a_od8_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m9t02_07a_od8_g0 :
    OnRect 1032 1033 2775 2776 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t02_07a_alpha 48 1 8
        325 32 326 32) :=
  m9t02_07a_gOddSeg 8 325 32 (by decide) 326 32 (by decide)
    m9t02_07a_od8_g0_boxes rfl m9t02_07a_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
