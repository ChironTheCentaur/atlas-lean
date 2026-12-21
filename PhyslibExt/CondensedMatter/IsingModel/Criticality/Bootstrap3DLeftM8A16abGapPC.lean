/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A16abCore

/-!
# Tile-level gap boxes for `m8a_16ab` (windows the parent `pcp055` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m8a_16ab_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m8a_16ab_m11 m8a_16ab_m12 m8a_16ab_m22
      m8a_16ab_m11Col m8a_16ab_m12Col m8a_16ab_m22Col
      m8a_16ab_hsI m8a_16ab_hσI m8a_16ab_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2064 2068 4805 4810 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8a_16ab_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m8a_16ab_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m8a_16ab_m11 m8a_16ab_m12 m8a_16ab_m22
    m8a_16ab_m11Col m8a_16ab_m12Col m8a_16ab_m22Col
    (by decide) (by decide) (by decide) m8a_16ab_mat_ok
    m8a_16ab_m11Col_ok m8a_16ab_m12Col_ok m8a_16ab_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m8a_16ab_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m8a_16ab_pPos m8a_16ab_pNeg
      m8a_16ab_pPosCol m8a_16ab_pNegCol
      2064 2068 4805 4810 4000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2064 2068 4805 4810 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_16ab_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m8a_16ab_δ0I.Mem s35_scale
      (((4805 + 4810 - (2064 + 2068) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m8a_16ab_hδI.Mem s35_scale
      (((4810 - 4805 + (2068 - 2064) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m8a_16ab_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m8a_16ab_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m8a_16ab_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m8a_16ab_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m8a_16ab_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m8a_16ab_psi_ok
    m8a_16ab_pPosCol_ok m8a_16ab_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m8a_16ab_od0_g0_0 :
    m8a_16ab_odBoxOk 0
      ⟨192, 193, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private def m8a_16ab_od0_g0_boxes : List OddFastBox :=
  [⟨192, 193, 64, 45, 9, 1, false⟩]
private theorem m8a_16ab_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_16ab_pPos m8a_16ab_pNeg m8a_16ab_pPosCol m8a_16ab_pNegCol
      2064 2068 4805 4810 4000 0 48 1 193 64 192 64 m8a_16ab_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_16ab_od0_g0 :
    OnRect 2064 2068 4805 4810 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_16ab_alpha 48 1 0
        192 64 193 64) :=
  m8a_16ab_gOddSeg 0 192 64 (by decide) 193 64 (by decide)
    m8a_16ab_od0_g0_boxes rfl m8a_16ab_od0_g0_ok

private theorem m8a_16ab_od1_g0_0 :
    m8a_16ab_odBoxOk 1
      ⟨128, 131, 64, 46, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od1_g0_1 :
    m8a_16ab_odBoxOk 1
      ⟨131, 134, 64, 46, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od1_g0_2 :
    m8a_16ab_odBoxOk 1
      ⟨134, 137, 64, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od1_g0_3 :
    m8a_16ab_odBoxOk 1
      ⟨137, 140, 64, 46, 12, 1, true⟩ = true := by
  decide +kernel
private def m8a_16ab_od1_g0_boxes : List OddFastBox :=
  [⟨128, 131, 64, 46, 12, 4, true⟩, ⟨131, 134, 64, 46, 12, 4, true⟩,
   ⟨134, 137, 64, 46, 13, 1, true⟩, ⟨137, 140, 64, 46, 12, 1, true⟩]
private theorem m8a_16ab_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_16ab_pPos m8a_16ab_pNeg m8a_16ab_pPosCol m8a_16ab_pNegCol
      2064 2068 4805 4810 4000 1 48 1 140 64 128 64 m8a_16ab_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od1_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od1_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od1_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_16ab_od1_g0 :
    OnRect 2064 2068 4805 4810 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_16ab_alpha 48 1 1
        128 64 140 64) :=
  m8a_16ab_gOddSeg 1 128 64 (by decide) 140 64 (by decide)
    m8a_16ab_od1_g0_boxes rfl m8a_16ab_od1_g0_ok

private theorem m8a_16ab_od2_g0_0 :
    m8a_16ab_odBoxOk 2
      ⟨409, 413, 128, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od2_g0_1 :
    m8a_16ab_odBoxOk 2
      ⟨413, 417, 128, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od2_g0_2 :
    m8a_16ab_odBoxOk 2
      ⟨417, 421, 128, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od2_g0_3 :
    m8a_16ab_odBoxOk 2
      ⟨421, 425, 128, 45, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od2_g0_4 :
    m8a_16ab_odBoxOk 2
      ⟨425, 427, 128, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od2_g0_5 :
    m8a_16ab_odBoxOk 2
      ⟨427, 429, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od2_g0_6 :
    m8a_16ab_odBoxOk 2
      ⟨429, 431, 128, 45, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od2_g0_7 :
    m8a_16ab_odBoxOk 2
      ⟨431, 432, 128, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od2_g0_8 :
    m8a_16ab_odBoxOk 2
      ⟨432, 433, 128, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od2_g0_9 :
    m8a_16ab_odBoxOk 2
      ⟨433, 434, 128, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od2_g0_10 :
    m8a_16ab_odBoxOk 2
      ⟨434, 435, 128, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od2_g0_11 :
    m8a_16ab_odBoxOk 2
      ⟨435, 437, 128, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od2_g0_12 :
    m8a_16ab_odBoxOk 2
      ⟨437, 439, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od2_g0_13 :
    m8a_16ab_odBoxOk 2
      ⟨439, 441, 128, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od2_g0_14 :
    m8a_16ab_odBoxOk 2
      ⟨441, 445, 128, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od2_g0_15 :
    m8a_16ab_odBoxOk 2
      ⟨445, 449, 128, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od2_g0_16 :
    m8a_16ab_odBoxOk 2
      ⟨449, 451, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od2_g0_17 :
    m8a_16ab_odBoxOk 2
      ⟨451, 453, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od2_g0_18 :
    m8a_16ab_odBoxOk 2
      ⟨453, 457, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od2_g0_19 :
    m8a_16ab_odBoxOk 2
      ⟨457, 461, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od2_g0_20 :
    m8a_16ab_odBoxOk 2
      ⟨461, 465, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od2_g0_21 :
    m8a_16ab_odBoxOk 2
      ⟨465, 469, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od2_g0_22 :
    m8a_16ab_odBoxOk 2
      ⟨469, 473, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od2_g0_23 :
    m8a_16ab_odBoxOk 2
      ⟨473, 477, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od2_g0_24 :
    m8a_16ab_odBoxOk 2
      ⟨477, 481, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od2_g0_25 :
    m8a_16ab_odBoxOk 2
      ⟨481, 485, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od2_g0_26 :
    m8a_16ab_odBoxOk 2
      ⟨485, 489, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od2_g0_27 :
    m8a_16ab_odBoxOk 2
      ⟨489, 493, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
private def m8a_16ab_od2_g0_boxes : List OddFastBox :=
  [⟨409, 413, 128, 45, 12, 1, true⟩, ⟨413, 417, 128, 45, 12, 1, true⟩,
   ⟨417, 421, 128, 45, 13, 1, true⟩, ⟨421, 425, 128, 45, 14, 4, true⟩,
   ⟨425, 427, 128, 45, 14, 1, true⟩, ⟨427, 429, 128, 45, 15, 1, true⟩,
   ⟨429, 431, 128, 45, 17, 4, true⟩, ⟨431, 432, 128, 45, 16, 1, true⟩,
   ⟨432, 433, 128, 45, 17, 1, true⟩, ⟨433, 434, 128, 45, 17, 1, true⟩,
   ⟨434, 435, 128, 45, 16, 1, true⟩, ⟨435, 437, 128, 45, 15, 4, true⟩,
   ⟨437, 439, 128, 45, 15, 1, true⟩, ⟨439, 441, 128, 45, 14, 1, true⟩,
   ⟨441, 445, 128, 45, 15, 4, true⟩, ⟨445, 449, 128, 45, 13, 1, true⟩,
   ⟨449, 451, 128, 45, 12, 1, false⟩, ⟨451, 453, 128, 45, 11, 1, false⟩,
   ⟨453, 457, 128, 45, 14, 1, false⟩, ⟨457, 461, 128, 45, 12, 1, false⟩,
   ⟨461, 465, 128, 45, 12, 1, false⟩, ⟨465, 469, 128, 45, 11, 1, false⟩,
   ⟨469, 473, 128, 45, 11, 1, false⟩, ⟨473, 477, 128, 45, 11, 1, false⟩,
   ⟨477, 481, 128, 45, 11, 1, false⟩, ⟨481, 485, 128, 45, 10, 1, false⟩,
   ⟨485, 489, 128, 45, 10, 1, false⟩, ⟨489, 493, 128, 45, 10, 1, false⟩]
private theorem m8a_16ab_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_16ab_pPos m8a_16ab_pNeg m8a_16ab_pPosCol m8a_16ab_pNegCol
      2064 2068 4805 4810 4000 2 48 1 493 128 409 128 m8a_16ab_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od2_g0_27 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_16ab_od2_g0 :
    OnRect 2064 2068 4805 4810 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_16ab_alpha 48 1 2
        409 128 493 128) :=
  m8a_16ab_gOddSeg 2 409 128 (by decide) 493 128 (by decide)
    m8a_16ab_od2_g0_boxes rfl m8a_16ab_od2_g0_ok

private theorem m8a_16ab_od2_g1_0 :
    m8a_16ab_odBoxOk 2
      ⟨2283, 2304, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od2_g1_1 :
    m8a_16ab_odBoxOk 2
      ⟨2304, 2325, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od2_g1_2 :
    m8a_16ab_odBoxOk 2
      ⟨2325, 2346, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od2_g1_3 :
    m8a_16ab_odBoxOk 2
      ⟨2346, 2367, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od2_g1_4 :
    m8a_16ab_odBoxOk 2
      ⟨2367, 2388, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od2_g1_5 :
    m8a_16ab_odBoxOk 2
      ⟨2388, 2409, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od2_g1_6 :
    m8a_16ab_odBoxOk 2
      ⟨2409, 2430, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od2_g1_7 :
    m8a_16ab_odBoxOk 2
      ⟨2430, 2451, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
private def m8a_16ab_od2_g1_boxes : List OddFastBox :=
  [⟨2283, 2304, 512, 44, 10, 1, false⟩, ⟨2304, 2325, 512, 44, 10, 1, false⟩,
   ⟨2325, 2346, 512, 44, 10, 1, false⟩, ⟨2346, 2367, 512, 44, 10, 1, false⟩,
   ⟨2367, 2388, 512, 44, 10, 1, false⟩, ⟨2388, 2409, 512, 44, 10, 1, false⟩,
   ⟨2409, 2430, 512, 44, 10, 1, false⟩, ⟨2430, 2451, 512, 44, 10, 1, false⟩]
private theorem m8a_16ab_od2_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_16ab_pPos m8a_16ab_pNeg m8a_16ab_pPosCol m8a_16ab_pNegCol
      2064 2068 4805 4810 4000 2 48 1 2451 512 2283 512 m8a_16ab_od2_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od2_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od2_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od2_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od2_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od2_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od2_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od2_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od2_g1_7 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_16ab_od2_g1 :
    OnRect 2064 2068 4805 4810 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_16ab_alpha 48 1 2
        2283 512 2451 512) :=
  m8a_16ab_gOddSeg 2 2283 512 (by decide) 2451 512 (by decide)
    m8a_16ab_od2_g1_boxes rfl m8a_16ab_od2_g1_ok

private theorem m8a_16ab_od3_g0_0 :
    m8a_16ab_odBoxOk 3
      ⟨2181, 2213, 512, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od3_g0_1 :
    m8a_16ab_odBoxOk 3
      ⟨2213, 2229, 512, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od3_g0_2 :
    m8a_16ab_odBoxOk 3
      ⟨2229, 2245, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od3_g0_3 :
    m8a_16ab_odBoxOk 3
      ⟨2245, 2261, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od3_g0_4 :
    m8a_16ab_odBoxOk 3
      ⟨2261, 2277, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od3_g0_5 :
    m8a_16ab_odBoxOk 3
      ⟨2277, 2293, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od3_g0_6 :
    m8a_16ab_odBoxOk 3
      ⟨2293, 2309, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od3_g0_7 :
    m8a_16ab_odBoxOk 3
      ⟨2309, 2317, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od3_g0_8 :
    m8a_16ab_odBoxOk 3
      ⟨2317, 2325, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od3_g0_9 :
    m8a_16ab_odBoxOk 3
      ⟨2325, 2333, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od3_g0_10 :
    m8a_16ab_odBoxOk 3
      ⟨2333, 2341, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od3_g0_11 :
    m8a_16ab_odBoxOk 3
      ⟨2341, 2349, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od3_g0_12 :
    m8a_16ab_odBoxOk 3
      ⟨2349, 2357, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od3_g0_13 :
    m8a_16ab_odBoxOk 3
      ⟨2357, 2365, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od3_g0_14 :
    m8a_16ab_odBoxOk 3
      ⟨2365, 2381, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od3_g0_15 :
    m8a_16ab_odBoxOk 3
      ⟨2381, 2397, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od3_g0_16 :
    m8a_16ab_odBoxOk 3
      ⟨2397, 2413, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od3_g0_17 :
    m8a_16ab_odBoxOk 3
      ⟨2413, 2429, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od3_g0_18 :
    m8a_16ab_odBoxOk 3
      ⟨2429, 2445, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od3_g0_19 :
    m8a_16ab_odBoxOk 3
      ⟨2445, 2461, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od3_g0_20 :
    m8a_16ab_odBoxOk 3
      ⟨2461, 2477, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od3_g0_21 :
    m8a_16ab_odBoxOk 3
      ⟨2477, 2501, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def m8a_16ab_od3_g0_boxes : List OddFastBox :=
  [⟨2181, 2213, 512, 44, 13, 4, true⟩, ⟨2213, 2229, 512, 44, 11, 1, true⟩,
   ⟨2229, 2245, 512, 44, 12, 1, true⟩, ⟨2245, 2261, 512, 44, 12, 1, true⟩,
   ⟨2261, 2277, 512, 44, 12, 1, true⟩, ⟨2277, 2293, 512, 44, 12, 1, true⟩,
   ⟨2293, 2309, 512, 44, 12, 1, true⟩, ⟨2309, 2317, 512, 44, 12, 1, false⟩,
   ⟨2317, 2325, 512, 44, 12, 1, false⟩, ⟨2325, 2333, 512, 44, 12, 1, false⟩,
   ⟨2333, 2341, 512, 44, 12, 1, false⟩, ⟨2341, 2349, 512, 44, 12, 1, false⟩,
   ⟨2349, 2357, 512, 44, 11, 1, false⟩, ⟨2357, 2365, 512, 44, 11, 1, false⟩,
   ⟨2365, 2381, 512, 44, 14, 1, false⟩, ⟨2381, 2397, 512, 44, 13, 1, false⟩,
   ⟨2397, 2413, 512, 44, 12, 1, false⟩, ⟨2413, 2429, 512, 44, 12, 1, false⟩,
   ⟨2429, 2445, 512, 44, 11, 1, false⟩, ⟨2445, 2461, 512, 44, 11, 1, false⟩,
   ⟨2461, 2477, 512, 44, 11, 1, false⟩, ⟨2477, 2501, 512, 44, 11, 1, false⟩]
private theorem m8a_16ab_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_16ab_pPos m8a_16ab_pNeg m8a_16ab_pPosCol m8a_16ab_pNegCol
      2064 2068 4805 4810 4000 3 48 1 2501 512 2181 512 m8a_16ab_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od3_g0_21 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_16ab_od3_g0 :
    OnRect 2064 2068 4805 4810 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_16ab_alpha 48 1 3
        2181 512 2501 512) :=
  m8a_16ab_gOddSeg 3 2181 512 (by decide) 2501 512 (by decide)
    m8a_16ab_od3_g0_boxes rfl m8a_16ab_od3_g0_ok

private theorem m8a_16ab_od5_g0_0 :
    m8a_16ab_odBoxOk 5
      ⟨3255, 3271, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od5_g0_1 :
    m8a_16ab_odBoxOk 5
      ⟨3271, 3279, 512, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od5_g0_2 :
    m8a_16ab_odBoxOk 5
      ⟨3279, 3287, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od5_g0_3 :
    m8a_16ab_odBoxOk 5
      ⟨3287, 3295, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od5_g0_4 :
    m8a_16ab_odBoxOk 5
      ⟨3295, 3303, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od5_g0_5 :
    m8a_16ab_odBoxOk 5
      ⟨3303, 3311, 512, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od5_g0_6 :
    m8a_16ab_odBoxOk 5
      ⟨3311, 3319, 512, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od5_g0_7 :
    m8a_16ab_odBoxOk 5
      ⟨3319, 3327, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od5_g0_8 :
    m8a_16ab_odBoxOk 5
      ⟨3327, 3335, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od5_g0_9 :
    m8a_16ab_odBoxOk 5
      ⟨3335, 3343, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od5_g0_10 :
    m8a_16ab_odBoxOk 5
      ⟨3343, 3351, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od5_g0_11 :
    m8a_16ab_odBoxOk 5
      ⟨3351, 3359, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od5_g0_12 :
    m8a_16ab_odBoxOk 5
      ⟨3359, 3375, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od5_g0_13 :
    m8a_16ab_odBoxOk 5
      ⟨3375, 3383, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private def m8a_16ab_od5_g0_boxes : List OddFastBox :=
  [⟨3255, 3271, 512, 42, 12, 1, true⟩, ⟨3271, 3279, 512, 42, 11, 1, true⟩,
   ⟨3279, 3287, 512, 42, 12, 1, true⟩, ⟨3287, 3295, 512, 42, 12, 1, true⟩,
   ⟨3295, 3303, 512, 42, 12, 1, true⟩, ⟨3303, 3311, 512, 42, 13, 1, true⟩,
   ⟨3311, 3319, 512, 42, 13, 1, true⟩, ⟨3319, 3327, 512, 42, 12, 1, true⟩,
   ⟨3327, 3335, 512, 42, 12, 1, true⟩, ⟨3335, 3343, 512, 42, 12, 1, false⟩,
   ⟨3343, 3351, 512, 42, 11, 1, false⟩, ⟨3351, 3359, 512, 42, 11, 1, false⟩,
   ⟨3359, 3375, 512, 42, 13, 1, false⟩, ⟨3375, 3383, 512, 42, 10, 1, false⟩]
private theorem m8a_16ab_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_16ab_pPos m8a_16ab_pNeg m8a_16ab_pPosCol m8a_16ab_pNegCol
      2064 2068 4805 4810 4000 5 48 1 3383 512 3255 512 m8a_16ab_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od5_g0_13 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_16ab_od5_g0 :
    OnRect 2064 2068 4805 4810 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_16ab_alpha 48 1 5
        3255 512 3383 512) :=
  m8a_16ab_gOddSeg 5 3255 512 (by decide) 3383 512 (by decide)
    m8a_16ab_od5_g0_boxes rfl m8a_16ab_od5_g0_ok

private theorem m8a_16ab_od6_g0_0 :
    m8a_16ab_odBoxOk 6
      ⟨3701, 3721, 512, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od6_g0_1 :
    m8a_16ab_odBoxOk 6
      ⟨3721, 3741, 512, 41, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od6_g0_2 :
    m8a_16ab_odBoxOk 6
      ⟨3741, 3761, 512, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_16ab_od6_g0_3 :
    m8a_16ab_odBoxOk 6
      ⟨3761, 3781, 512, 41, 12, 1, true⟩ = true := by
  decide +kernel
private def m8a_16ab_od6_g0_boxes : List OddFastBox :=
  [⟨3701, 3721, 512, 41, 13, 1, true⟩, ⟨3721, 3741, 512, 41, 14, 1, true⟩,
   ⟨3741, 3761, 512, 41, 13, 1, true⟩, ⟨3761, 3781, 512, 41, 12, 1, true⟩]
private theorem m8a_16ab_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_16ab_pPos m8a_16ab_pNeg m8a_16ab_pPosCol m8a_16ab_pNegCol
      2064 2068 4805 4810 4000 6 48 1 3781 512 3701 512 m8a_16ab_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_16ab_od6_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_16ab_od6_g0 :
    OnRect 2064 2068 4805 4810 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_16ab_alpha 48 1 6
        3701 512 3781 512) :=
  m8a_16ab_gOddSeg 6 3701 512 (by decide) 3781 512 (by decide)
    m8a_16ab_od6_g0_boxes rfl m8a_16ab_od6_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
