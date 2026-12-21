/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aaaaCore

/-!
# Tile-level gap boxes for `m8b_16aaaa` (windows the parent `pcp001` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m8b_16aaaa_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m8b_16aaaa_m11 m8b_16aaaa_m12 m8b_16aaaa_m22
      m8b_16aaaa_m11Col m8b_16aaaa_m12Col m8b_16aaaa_m22Col
      m8b_16aaaa_hsI m8b_16aaaa_hσI m8b_16aaaa_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4128 4132 10240 10245 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8b_16aaaa_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m8b_16aaaa_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m8b_16aaaa_m11 m8b_16aaaa_m12 m8b_16aaaa_m22
    m8b_16aaaa_m11Col m8b_16aaaa_m12Col m8b_16aaaa_m22Col
    (by decide) (by decide) (by decide) m8b_16aaaa_mat_ok
    m8b_16aaaa_m11Col_ok m8b_16aaaa_m12Col_ok m8b_16aaaa_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m8b_16aaaa_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m8b_16aaaa_pPos m8b_16aaaa_pNeg
      m8b_16aaaa_pPosCol m8b_16aaaa_pNegCol
      4128 4132 10240 10245 8000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4128 4132 10240 10245 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_16aaaa_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m8b_16aaaa_δ0I.Mem s35_scale
      (((10240 + 10245 - (4128 + 4132) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m8b_16aaaa_hδI.Mem s35_scale
      (((10245 - 10240 + (4132 - 4128) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m8b_16aaaa_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m8b_16aaaa_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m8b_16aaaa_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m8b_16aaaa_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m8b_16aaaa_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m8b_16aaaa_psi_ok
    m8b_16aaaa_pPosCol_ok m8b_16aaaa_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m8b_16aaaa_ev2_g0_0 :
    m8b_16aaaa_evBoxOk 2
      ⟨192, 193, 64, 23, 7, 1⟩ = true := by
  decide +kernel
private def m8b_16aaaa_ev2_g0_boxes : List EvenFastBox :=
  [⟨192, 193, 64, 23, 7, 1⟩]
private theorem m8b_16aaaa_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m8b_16aaaa_m11 m8b_16aaaa_m12 m8b_16aaaa_m22
      m8b_16aaaa_m11Col m8b_16aaaa_m12Col m8b_16aaaa_m22Col
      m8b_16aaaa_hsI m8b_16aaaa_hσI m8b_16aaaa_heI
      2 48 1 193 64 192 64 m8b_16aaaa_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m8b_16aaaa_ev2_g0_0 <|
  checkEvenSegFast_nil (by decide)

private theorem m8b_16aaaa_ev2_g0 :
    OnRect 4128 4132 10240 10245 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8b_16aaaa_alpha 48 1 2
        192 64 193 64) :=
  m8b_16aaaa_gEvenSeg 2 192 64 (by decide) 193 64 (by decide)
    m8b_16aaaa_ev2_g0_boxes rfl m8b_16aaaa_ev2_g0_ok

private theorem m8b_16aaaa_ev4_g0_0 :
    m8b_16aaaa_evBoxOk 4
      ⟨640, 641, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_ev4_g0_1 :
    m8b_16aaaa_evBoxOk 4
      ⟨641, 642, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private def m8b_16aaaa_ev4_g0_boxes : List EvenFastBox :=
  [⟨640, 641, 128, 22, 7, 1⟩, ⟨641, 642, 128, 22, 6, 1⟩]
private theorem m8b_16aaaa_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m8b_16aaaa_m11 m8b_16aaaa_m12 m8b_16aaaa_m22
      m8b_16aaaa_m11Col m8b_16aaaa_m12Col m8b_16aaaa_m22Col
      m8b_16aaaa_hsI m8b_16aaaa_hσI m8b_16aaaa_heI
      4 48 1 642 128 640 128 m8b_16aaaa_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m8b_16aaaa_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_16aaaa_ev4_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem m8b_16aaaa_ev4_g0 :
    OnRect 4128 4132 10240 10245 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8b_16aaaa_alpha 48 1 4
        640 128 642 128) :=
  m8b_16aaaa_gEvenSeg 4 640 128 (by decide) 642 128 (by decide)
    m8b_16aaaa_ev4_g0_boxes rfl m8b_16aaaa_ev4_g0_ok

private theorem m8b_16aaaa_od0_g0_0 :
    m8b_16aaaa_odBoxOk 0
      ⟨96, 97, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private def m8b_16aaaa_od0_g0_boxes : List OddFastBox :=
  [⟨96, 97, 32, 45, 9, 1, false⟩]
private theorem m8b_16aaaa_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_16aaaa_pPos m8b_16aaaa_pNeg m8b_16aaaa_pPosCol m8b_16aaaa_pNegCol
      4128 4132 10240 10245 8000 0 48 1 97 32 96 32 m8b_16aaaa_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_16aaaa_od0_g0 :
    OnRect 4128 4132 10240 10245 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_16aaaa_alpha 48 1 0
        96 32 97 32) :=
  m8b_16aaaa_gOddSeg 0 96 32 (by decide) 97 32 (by decide)
    m8b_16aaaa_od0_g0_boxes rfl m8b_16aaaa_od0_g0_ok

private theorem m8b_16aaaa_od1_g0_0 :
    m8b_16aaaa_odBoxOk 1
      ⟨128, 129, 64, 46, 10, 1, true⟩ = true := by
  decide +kernel
private def m8b_16aaaa_od1_g0_boxes : List OddFastBox :=
  [⟨128, 129, 64, 46, 10, 1, true⟩]
private theorem m8b_16aaaa_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_16aaaa_pPos m8b_16aaaa_pNeg m8b_16aaaa_pPosCol m8b_16aaaa_pNegCol
      4128 4132 10240 10245 8000 1 48 1 129 64 128 64 m8b_16aaaa_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od1_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_16aaaa_od1_g0 :
    OnRect 4128 4132 10240 10245 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_16aaaa_alpha 48 1 1
        128 64 129 64) :=
  m8b_16aaaa_gOddSeg 1 128 64 (by decide) 129 64 (by decide)
    m8b_16aaaa_od1_g0_boxes rfl m8b_16aaaa_od1_g0_ok

private theorem m8b_16aaaa_od2_g0_0 :
    m8b_16aaaa_odBoxOk 2
      ⟨413, 421, 128, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od2_g0_1 :
    m8b_16aaaa_odBoxOk 2
      ⟨421, 429, 128, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od2_g0_2 :
    m8b_16aaaa_odBoxOk 2
      ⟨429, 437, 128, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od2_g0_3 :
    m8b_16aaaa_odBoxOk 2
      ⟨437, 445, 128, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od2_g0_4 :
    m8b_16aaaa_odBoxOk 2
      ⟨445, 453, 128, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od2_g0_5 :
    m8b_16aaaa_odBoxOk 2
      ⟨453, 457, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od2_g0_6 :
    m8b_16aaaa_odBoxOk 2
      ⟨457, 461, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od2_g0_7 :
    m8b_16aaaa_odBoxOk 2
      ⟨461, 465, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od2_g0_8 :
    m8b_16aaaa_odBoxOk 2
      ⟨465, 469, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od2_g0_9 :
    m8b_16aaaa_odBoxOk 2
      ⟨469, 473, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od2_g0_10 :
    m8b_16aaaa_odBoxOk 2
      ⟨473, 477, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od2_g0_11 :
    m8b_16aaaa_odBoxOk 2
      ⟨477, 481, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od2_g0_12 :
    m8b_16aaaa_odBoxOk 2
      ⟨481, 489, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od2_g0_13 :
    m8b_16aaaa_odBoxOk 2
      ⟨489, 497, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od2_g0_14 :
    m8b_16aaaa_odBoxOk 2
      ⟨497, 505, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od2_g0_15 :
    m8b_16aaaa_odBoxOk 2
      ⟨505, 513, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od2_g0_16 :
    m8b_16aaaa_odBoxOk 2
      ⟨513, 521, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od2_g0_17 :
    m8b_16aaaa_odBoxOk 2
      ⟨521, 529, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od2_g0_18 :
    m8b_16aaaa_odBoxOk 2
      ⟨529, 537, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od2_g0_19 :
    m8b_16aaaa_odBoxOk 2
      ⟨537, 545, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od2_g0_20 :
    m8b_16aaaa_odBoxOk 2
      ⟨545, 553, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od2_g0_21 :
    m8b_16aaaa_odBoxOk 2
      ⟨553, 561, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od2_g0_22 :
    m8b_16aaaa_odBoxOk 2
      ⟨561, 569, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od2_g0_23 :
    m8b_16aaaa_odBoxOk 2
      ⟨569, 577, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od2_g0_24 :
    m8b_16aaaa_odBoxOk 2
      ⟨577, 585, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od2_g0_25 :
    m8b_16aaaa_odBoxOk 2
      ⟨585, 593, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od2_g0_26 :
    m8b_16aaaa_odBoxOk 2
      ⟨593, 601, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od2_g0_27 :
    m8b_16aaaa_odBoxOk 2
      ⟨601, 609, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od2_g0_28 :
    m8b_16aaaa_odBoxOk 2
      ⟨609, 617, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od2_g0_29 :
    m8b_16aaaa_odBoxOk 2
      ⟨617, 625, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od2_g0_30 :
    m8b_16aaaa_odBoxOk 2
      ⟨625, 633, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od2_g0_31 :
    m8b_16aaaa_odBoxOk 2
      ⟨633, 641, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od2_g0_32 :
    m8b_16aaaa_odBoxOk 2
      ⟨641, 649, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od2_g0_33 :
    m8b_16aaaa_odBoxOk 2
      ⟨649, 657, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od2_g0_34 :
    m8b_16aaaa_odBoxOk 2
      ⟨657, 665, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od2_g0_35 :
    m8b_16aaaa_odBoxOk 2
      ⟨665, 673, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od2_g0_36 :
    m8b_16aaaa_odBoxOk 2
      ⟨673, 681, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od2_g0_37 :
    m8b_16aaaa_odBoxOk 2
      ⟨681, 686, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od2_g0_38 :
    m8b_16aaaa_odBoxOk 2
      ⟨686, 691, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private def m8b_16aaaa_od2_g0_boxes : List OddFastBox :=
  [⟨413, 421, 128, 45, 11, 1, true⟩, ⟨421, 429, 128, 45, 11, 1, true⟩,
   ⟨429, 437, 128, 45, 11, 1, true⟩, ⟨437, 445, 128, 45, 12, 1, true⟩,
   ⟨445, 453, 128, 45, 12, 1, true⟩, ⟨453, 457, 128, 45, 11, 1, false⟩,
   ⟨457, 461, 128, 45, 11, 1, false⟩, ⟨461, 465, 128, 45, 11, 1, false⟩,
   ⟨465, 469, 128, 45, 11, 1, false⟩, ⟨469, 473, 128, 45, 10, 1, false⟩,
   ⟨473, 477, 128, 45, 10, 1, false⟩, ⟨477, 481, 128, 45, 10, 1, false⟩,
   ⟨481, 489, 128, 45, 13, 1, false⟩, ⟨489, 497, 128, 45, 13, 1, false⟩,
   ⟨497, 505, 128, 45, 12, 1, false⟩, ⟨505, 513, 128, 45, 12, 1, false⟩,
   ⟨513, 521, 128, 44, 11, 1, false⟩, ⟨521, 529, 128, 44, 11, 1, false⟩,
   ⟨529, 537, 128, 44, 11, 1, false⟩, ⟨537, 545, 128, 44, 11, 1, false⟩,
   ⟨545, 553, 128, 44, 11, 1, false⟩, ⟨553, 561, 128, 44, 11, 1, false⟩,
   ⟨561, 569, 128, 44, 12, 1, false⟩, ⟨569, 577, 128, 44, 12, 1, false⟩,
   ⟨577, 585, 128, 44, 12, 1, false⟩, ⟨585, 593, 128, 44, 12, 1, false⟩,
   ⟨593, 601, 128, 44, 13, 1, false⟩, ⟨601, 609, 128, 44, 13, 1, false⟩,
   ⟨609, 617, 128, 44, 13, 1, false⟩, ⟨617, 625, 128, 44, 13, 1, false⟩,
   ⟨625, 633, 128, 44, 13, 1, false⟩, ⟨633, 641, 128, 44, 12, 1, false⟩,
   ⟨641, 649, 128, 43, 12, 1, false⟩, ⟨649, 657, 128, 43, 11, 1, false⟩,
   ⟨657, 665, 128, 43, 11, 1, false⟩, ⟨665, 673, 128, 43, 11, 1, false⟩,
   ⟨673, 681, 128, 43, 11, 1, false⟩, ⟨681, 686, 128, 43, 9, 1, false⟩,
   ⟨686, 691, 128, 43, 9, 1, false⟩]
private theorem m8b_16aaaa_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_16aaaa_pPos m8b_16aaaa_pNeg m8b_16aaaa_pPosCol m8b_16aaaa_pNegCol
      4128 4132 10240 10245 8000 2 48 1 691 128 413 128 m8b_16aaaa_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od2_g0_38 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_16aaaa_od2_g0 :
    OnRect 4128 4132 10240 10245 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_16aaaa_alpha 48 1 2
        413 128 691 128) :=
  m8b_16aaaa_gOddSeg 2 413 128 (by decide) 691 128 (by decide)
    m8b_16aaaa_od2_g0_boxes rfl m8b_16aaaa_od2_g0_ok

private theorem m8b_16aaaa_od3_g0_0 :
    m8b_16aaaa_odBoxOk 3
      ⟨128, 129, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_1 :
    m8b_16aaaa_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_2 :
    m8b_16aaaa_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_3 :
    m8b_16aaaa_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_4 :
    m8b_16aaaa_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_5 :
    m8b_16aaaa_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_6 :
    m8b_16aaaa_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_7 :
    m8b_16aaaa_odBoxOk 3
      ⟨135, 136, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_8 :
    m8b_16aaaa_odBoxOk 3
      ⟨136, 137, 32, 44, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_9 :
    m8b_16aaaa_odBoxOk 3
      ⟨274, 275, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_10 :
    m8b_16aaaa_odBoxOk 3
      ⟨275, 276, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_11 :
    m8b_16aaaa_odBoxOk 3
      ⟨276, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_12 :
    m8b_16aaaa_odBoxOk 3
      ⟨277, 278, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_13 :
    m8b_16aaaa_odBoxOk 3
      ⟨278, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_14 :
    m8b_16aaaa_odBoxOk 3
      ⟨279, 280, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_15 :
    m8b_16aaaa_odBoxOk 3
      ⟨280, 281, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_16 :
    m8b_16aaaa_odBoxOk 3
      ⟨281, 282, 64, 44, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_17 :
    m8b_16aaaa_odBoxOk 3
      ⟨564, 565, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_18 :
    m8b_16aaaa_odBoxOk 3
      ⟨565, 566, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_19 :
    m8b_16aaaa_odBoxOk 3
      ⟨566, 567, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_20 :
    m8b_16aaaa_odBoxOk 3
      ⟨567, 568, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_21 :
    m8b_16aaaa_odBoxOk 3
      ⟨568, 569, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_22 :
    m8b_16aaaa_odBoxOk 3
      ⟨569, 570, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_23 :
    m8b_16aaaa_odBoxOk 3
      ⟨570, 571, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_24 :
    m8b_16aaaa_odBoxOk 3
      ⟨571, 572, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_25 :
    m8b_16aaaa_odBoxOk 3
      ⟨572, 573, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_26 :
    m8b_16aaaa_odBoxOk 3
      ⟨573, 574, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_27 :
    m8b_16aaaa_odBoxOk 3
      ⟨574, 575, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_28 :
    m8b_16aaaa_odBoxOk 3
      ⟨575, 576, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_29 :
    m8b_16aaaa_odBoxOk 3
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_30 :
    m8b_16aaaa_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_31 :
    m8b_16aaaa_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_32 :
    m8b_16aaaa_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_33 :
    m8b_16aaaa_odBoxOk 3
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_34 :
    m8b_16aaaa_odBoxOk 3
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_35 :
    m8b_16aaaa_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_36 :
    m8b_16aaaa_odBoxOk 3
      ⟨583, 585, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_37 :
    m8b_16aaaa_odBoxOk 3
      ⟨585, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_38 :
    m8b_16aaaa_odBoxOk 3
      ⟨587, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_39 :
    m8b_16aaaa_odBoxOk 3
      ⟨589, 591, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_40 :
    m8b_16aaaa_odBoxOk 3
      ⟨591, 593, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_41 :
    m8b_16aaaa_odBoxOk 3
      ⟨593, 595, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_42 :
    m8b_16aaaa_odBoxOk 3
      ⟨595, 597, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_43 :
    m8b_16aaaa_odBoxOk 3
      ⟨597, 599, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_44 :
    m8b_16aaaa_odBoxOk 3
      ⟨599, 601, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_45 :
    m8b_16aaaa_odBoxOk 3
      ⟨601, 603, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_46 :
    m8b_16aaaa_odBoxOk 3
      ⟨603, 605, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_47 :
    m8b_16aaaa_odBoxOk 3
      ⟨605, 607, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_48 :
    m8b_16aaaa_odBoxOk 3
      ⟨607, 609, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_49 :
    m8b_16aaaa_odBoxOk 3
      ⟨609, 613, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_50 :
    m8b_16aaaa_odBoxOk 3
      ⟨613, 617, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_51 :
    m8b_16aaaa_odBoxOk 3
      ⟨617, 621, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_52 :
    m8b_16aaaa_odBoxOk 3
      ⟨621, 625, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_53 :
    m8b_16aaaa_odBoxOk 3
      ⟨625, 629, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_54 :
    m8b_16aaaa_odBoxOk 3
      ⟨629, 633, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_55 :
    m8b_16aaaa_odBoxOk 3
      ⟨633, 637, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_56 :
    m8b_16aaaa_odBoxOk 3
      ⟨637, 641, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_57 :
    m8b_16aaaa_odBoxOk 3
      ⟨641, 645, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_58 :
    m8b_16aaaa_odBoxOk 3
      ⟨645, 649, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_59 :
    m8b_16aaaa_odBoxOk 3
      ⟨649, 653, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_60 :
    m8b_16aaaa_odBoxOk 3
      ⟨653, 657, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_61 :
    m8b_16aaaa_odBoxOk 3
      ⟨657, 661, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_62 :
    m8b_16aaaa_odBoxOk 3
      ⟨661, 665, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_63 :
    m8b_16aaaa_odBoxOk 3
      ⟨665, 669, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_64 :
    m8b_16aaaa_odBoxOk 3
      ⟨669, 673, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_65 :
    m8b_16aaaa_odBoxOk 3
      ⟨673, 677, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_66 :
    m8b_16aaaa_odBoxOk 3
      ⟨677, 685, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_67 :
    m8b_16aaaa_odBoxOk 3
      ⟨685, 693, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_68 :
    m8b_16aaaa_odBoxOk 3
      ⟨693, 701, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_69 :
    m8b_16aaaa_odBoxOk 3
      ⟨701, 709, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_70 :
    m8b_16aaaa_odBoxOk 3
      ⟨709, 717, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_71 :
    m8b_16aaaa_odBoxOk 3
      ⟨1434, 1449, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od3_g0_72 :
    m8b_16aaaa_odBoxOk 3
      ⟨1449, 1464, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private def m8b_16aaaa_od3_g0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 11, 1, true⟩, ⟨129, 130, 32, 44, 12, 1, true⟩,
   ⟨130, 131, 32, 44, 12, 1, true⟩, ⟨131, 132, 32, 44, 12, 1, true⟩,
   ⟨132, 133, 32, 44, 12, 1, true⟩, ⟨133, 134, 32, 44, 12, 1, true⟩,
   ⟨134, 135, 32, 44, 13, 1, true⟩, ⟨135, 136, 32, 44, 14, 1, true⟩,
   ⟨136, 137, 32, 44, 17, 1, true⟩, ⟨274, 275, 64, 44, 12, 1, true⟩,
   ⟨275, 276, 64, 44, 13, 1, true⟩, ⟨276, 277, 64, 44, 13, 1, true⟩,
   ⟨277, 278, 64, 44, 13, 1, true⟩, ⟨278, 279, 64, 44, 14, 1, true⟩,
   ⟨279, 280, 64, 44, 14, 1, true⟩, ⟨280, 281, 64, 44, 15, 1, true⟩,
   ⟨281, 282, 64, 44, 17, 4, true⟩, ⟨564, 565, 128, 44, 14, 1, true⟩,
   ⟨565, 566, 128, 44, 14, 1, true⟩, ⟨566, 567, 128, 44, 14, 1, true⟩,
   ⟨567, 568, 128, 44, 14, 1, true⟩, ⟨568, 569, 128, 44, 14, 1, true⟩,
   ⟨569, 570, 128, 44, 14, 1, true⟩, ⟨570, 571, 128, 44, 14, 1, true⟩,
   ⟨571, 572, 128, 44, 14, 1, true⟩, ⟨572, 573, 128, 44, 14, 1, true⟩,
   ⟨573, 574, 128, 44, 14, 1, true⟩, ⟨574, 575, 128, 44, 14, 1, true⟩,
   ⟨575, 576, 128, 44, 14, 1, true⟩, ⟨576, 577, 128, 44, 14, 1, false⟩,
   ⟨577, 578, 128, 44, 14, 1, false⟩, ⟨578, 579, 128, 44, 14, 1, false⟩,
   ⟨579, 580, 128, 44, 13, 1, false⟩, ⟨580, 581, 128, 44, 13, 1, false⟩,
   ⟨581, 582, 128, 44, 13, 1, false⟩, ⟨582, 583, 128, 44, 13, 1, false⟩,
   ⟨583, 585, 128, 44, 16, 1, false⟩, ⟨585, 587, 128, 44, 14, 1, false⟩,
   ⟨587, 589, 128, 44, 14, 1, false⟩, ⟨589, 591, 128, 44, 13, 1, false⟩,
   ⟨591, 593, 128, 44, 13, 1, false⟩, ⟨593, 595, 128, 44, 12, 1, false⟩,
   ⟨595, 597, 128, 44, 12, 1, false⟩, ⟨597, 599, 128, 44, 12, 1, false⟩,
   ⟨599, 601, 128, 44, 12, 1, false⟩, ⟨601, 603, 128, 44, 12, 1, false⟩,
   ⟨603, 605, 128, 44, 12, 1, false⟩, ⟨605, 607, 128, 44, 12, 1, false⟩,
   ⟨607, 609, 128, 44, 12, 1, false⟩, ⟨609, 613, 128, 44, 14, 1, false⟩,
   ⟨613, 617, 128, 44, 13, 1, false⟩, ⟨617, 621, 128, 44, 12, 1, false⟩,
   ⟨621, 625, 128, 44, 12, 1, false⟩, ⟨625, 629, 128, 44, 12, 1, false⟩,
   ⟨629, 633, 128, 44, 12, 1, false⟩, ⟨633, 637, 128, 44, 11, 1, false⟩,
   ⟨637, 641, 128, 44, 11, 1, false⟩, ⟨641, 645, 128, 43, 11, 1, false⟩,
   ⟨645, 649, 128, 43, 11, 1, false⟩, ⟨649, 653, 128, 43, 11, 1, false⟩,
   ⟨653, 657, 128, 43, 10, 1, false⟩, ⟨657, 661, 128, 43, 10, 1, false⟩,
   ⟨661, 665, 128, 43, 10, 1, false⟩, ⟨665, 669, 128, 43, 10, 1, false⟩,
   ⟨669, 673, 128, 43, 10, 1, false⟩, ⟨673, 677, 128, 43, 10, 1, false⟩,
   ⟨677, 685, 128, 43, 13, 1, false⟩, ⟨685, 693, 128, 43, 12, 1, false⟩,
   ⟨693, 701, 128, 43, 11, 1, false⟩, ⟨701, 709, 128, 43, 11, 1, false⟩,
   ⟨709, 717, 128, 43, 10, 1, false⟩, ⟨1434, 1449, 256, 43, 10, 1, false⟩,
   ⟨1449, 1464, 256, 43, 10, 1, false⟩]
private theorem m8b_16aaaa_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_16aaaa_pPos m8b_16aaaa_pNeg m8b_16aaaa_pPosCol m8b_16aaaa_pNegCol
      4128 4132 10240 10245 8000 3 48 1 1464 256 128 32 m8b_16aaaa_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od3_g0_72 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_16aaaa_od3_g0 :
    OnRect 4128 4132 10240 10245 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_16aaaa_alpha 48 1 3
        128 32 1464 256) :=
  m8b_16aaaa_gOddSeg 3 128 32 (by decide) 1464 256 (by decide)
    m8b_16aaaa_od3_g0_boxes rfl m8b_16aaaa_od3_g0_ok

private theorem m8b_16aaaa_od4_g0_0 :
    m8b_16aaaa_odBoxOk 4
      ⟨5871, 5912, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od4_g0_1 :
    m8b_16aaaa_odBoxOk 4
      ⟨5912, 5953, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od4_g0_2 :
    m8b_16aaaa_odBoxOk 4
      ⟨5953, 5994, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od4_g0_3 :
    m8b_16aaaa_odBoxOk 4
      ⟨5994, 6035, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od4_g0_4 :
    m8b_16aaaa_odBoxOk 4
      ⟨12070, 12111, 2048, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od4_g0_5 :
    m8b_16aaaa_odBoxOk 4
      ⟨12111, 12152, 2048, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od4_g0_6 :
    m8b_16aaaa_odBoxOk 4
      ⟨12152, 12193, 2048, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od4_g0_7 :
    m8b_16aaaa_odBoxOk 4
      ⟨12193, 12234, 2048, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od4_g0_8 :
    m8b_16aaaa_odBoxOk 4
      ⟨12234, 12275, 2048, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od4_g0_9 :
    m8b_16aaaa_odBoxOk 4
      ⟨12275, 12316, 2048, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od4_g0_10 :
    m8b_16aaaa_odBoxOk 4
      ⟨12316, 12357, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od4_g0_11 :
    m8b_16aaaa_odBoxOk 4
      ⟨12357, 12398, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od4_g0_12 :
    m8b_16aaaa_odBoxOk 4
      ⟨12398, 12439, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od4_g0_13 :
    m8b_16aaaa_odBoxOk 4
      ⟨12439, 12480, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od4_g0_14 :
    m8b_16aaaa_odBoxOk 4
      ⟨12480, 12521, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od4_g0_15 :
    m8b_16aaaa_odBoxOk 4
      ⟨12521, 12562, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od4_g0_16 :
    m8b_16aaaa_odBoxOk 4
      ⟨12562, 12603, 2048, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od4_g0_17 :
    m8b_16aaaa_odBoxOk 4
      ⟨12603, 12644, 2048, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od4_g0_18 :
    m8b_16aaaa_odBoxOk 4
      ⟨12644, 12685, 2048, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od4_g0_19 :
    m8b_16aaaa_odBoxOk 4
      ⟨12685, 12726, 2048, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od4_g0_20 :
    m8b_16aaaa_odBoxOk 4
      ⟨12726, 12767, 2048, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od4_g0_21 :
    m8b_16aaaa_odBoxOk 4
      ⟨12767, 12849, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od4_g0_22 :
    m8b_16aaaa_odBoxOk 4
      ⟨12849, 12931, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od4_g0_23 :
    m8b_16aaaa_odBoxOk 4
      ⟨25862, 25985, 4096, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od4_g0_24 :
    m8b_16aaaa_odBoxOk 4
      ⟨25985, 26108, 4096, 42, 9, 1, false⟩ = true := by
  decide +kernel
private def m8b_16aaaa_od4_g0_boxes : List OddFastBox :=
  [⟨5871, 5912, 1024, 43, 10, 1, false⟩, ⟨5912, 5953, 1024, 43, 10, 1, false⟩,
   ⟨5953, 5994, 1024, 43, 11, 1, false⟩, ⟨5994, 6035, 1024, 43, 12, 1, false⟩,
   ⟨12070, 12111, 2048, 43, 10, 1, false⟩, ⟨12111, 12152, 2048, 43, 10, 1, false⟩,
   ⟨12152, 12193, 2048, 43, 10, 1, false⟩, ⟨12193, 12234, 2048, 43, 10, 1, false⟩,
   ⟨12234, 12275, 2048, 43, 11, 1, false⟩, ⟨12275, 12316, 2048, 43, 11, 1, false⟩,
   ⟨12316, 12357, 2048, 42, 11, 1, false⟩, ⟨12357, 12398, 2048, 42, 11, 1, false⟩,
   ⟨12398, 12439, 2048, 42, 11, 1, false⟩, ⟨12439, 12480, 2048, 42, 11, 1, false⟩,
   ⟨12480, 12521, 2048, 42, 11, 1, false⟩, ⟨12521, 12562, 2048, 42, 11, 1, false⟩,
   ⟨12562, 12603, 2048, 42, 10, 1, false⟩, ⟨12603, 12644, 2048, 42, 10, 1, false⟩,
   ⟨12644, 12685, 2048, 42, 10, 1, false⟩, ⟨12685, 12726, 2048, 42, 9, 1, false⟩,
   ⟨12726, 12767, 2048, 42, 9, 1, false⟩, ⟨12767, 12849, 2048, 42, 11, 1, false⟩,
   ⟨12849, 12931, 2048, 42, 11, 1, false⟩, ⟨25862, 25985, 4096, 42, 9, 1, false⟩,
   ⟨25985, 26108, 4096, 42, 9, 1, false⟩]
private theorem m8b_16aaaa_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_16aaaa_pPos m8b_16aaaa_pNeg m8b_16aaaa_pPosCol m8b_16aaaa_pNegCol
      4128 4132 10240 10245 8000 4 48 1 26108 4096 5871 1024 m8b_16aaaa_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od4_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od4_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od4_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od4_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od4_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od4_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od4_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od4_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od4_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od4_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od4_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od4_g0_24 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_16aaaa_od4_g0 :
    OnRect 4128 4132 10240 10245 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_16aaaa_alpha 48 1 4
        5871 1024 26108 4096) :=
  m8b_16aaaa_gOddSeg 4 5871 1024 (by decide) 26108 4096 (by decide)
    m8b_16aaaa_od4_g0_boxes rfl m8b_16aaaa_od4_g0_ok

private theorem m8b_16aaaa_od5_g0_0 :
    m8b_16aaaa_odBoxOk 5
      ⟨3195, 3211, 512, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_1 :
    m8b_16aaaa_odBoxOk 5
      ⟨3211, 3227, 512, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_2 :
    m8b_16aaaa_odBoxOk 5
      ⟨3227, 3243, 512, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_3 :
    m8b_16aaaa_odBoxOk 5
      ⟨3243, 3259, 512, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_4 :
    m8b_16aaaa_odBoxOk 5
      ⟨3259, 3275, 512, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_5 :
    m8b_16aaaa_odBoxOk 5
      ⟨3275, 3291, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_6 :
    m8b_16aaaa_odBoxOk 5
      ⟨3291, 3307, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_7 :
    m8b_16aaaa_odBoxOk 5
      ⟨3307, 3315, 512, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_8 :
    m8b_16aaaa_odBoxOk 5
      ⟨3315, 3323, 512, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_9 :
    m8b_16aaaa_odBoxOk 5
      ⟨3323, 3331, 512, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_10 :
    m8b_16aaaa_odBoxOk 5
      ⟨3331, 3339, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_11 :
    m8b_16aaaa_odBoxOk 5
      ⟨3339, 3347, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_12 :
    m8b_16aaaa_odBoxOk 5
      ⟨3347, 3355, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_13 :
    m8b_16aaaa_odBoxOk 5
      ⟨3355, 3363, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_14 :
    m8b_16aaaa_odBoxOk 5
      ⟨3363, 3371, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_15 :
    m8b_16aaaa_odBoxOk 5
      ⟨3371, 3379, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_16 :
    m8b_16aaaa_odBoxOk 5
      ⟨3379, 3387, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_17 :
    m8b_16aaaa_odBoxOk 5
      ⟨3387, 3395, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_18 :
    m8b_16aaaa_odBoxOk 5
      ⟨3395, 3403, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_19 :
    m8b_16aaaa_odBoxOk 5
      ⟨3403, 3411, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_20 :
    m8b_16aaaa_odBoxOk 5
      ⟨3411, 3419, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_21 :
    m8b_16aaaa_odBoxOk 5
      ⟨3419, 3427, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_22 :
    m8b_16aaaa_odBoxOk 5
      ⟨3427, 3435, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_23 :
    m8b_16aaaa_odBoxOk 5
      ⟨3435, 3443, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_24 :
    m8b_16aaaa_odBoxOk 5
      ⟨3443, 3451, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_25 :
    m8b_16aaaa_odBoxOk 5
      ⟨3451, 3459, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_26 :
    m8b_16aaaa_odBoxOk 5
      ⟨3459, 3467, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_27 :
    m8b_16aaaa_odBoxOk 5
      ⟨3467, 3475, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_28 :
    m8b_16aaaa_odBoxOk 5
      ⟨3475, 3483, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_29 :
    m8b_16aaaa_odBoxOk 5
      ⟨3483, 3491, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_30 :
    m8b_16aaaa_odBoxOk 5
      ⟨3491, 3499, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_31 :
    m8b_16aaaa_odBoxOk 5
      ⟨3499, 3507, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_32 :
    m8b_16aaaa_odBoxOk 5
      ⟨3507, 3523, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_33 :
    m8b_16aaaa_odBoxOk 5
      ⟨3523, 3539, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_34 :
    m8b_16aaaa_odBoxOk 5
      ⟨3539, 3555, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_35 :
    m8b_16aaaa_odBoxOk 5
      ⟨3555, 3571, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_36 :
    m8b_16aaaa_odBoxOk 5
      ⟨3571, 3587, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_37 :
    m8b_16aaaa_odBoxOk 5
      ⟨3587, 3603, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_38 :
    m8b_16aaaa_odBoxOk 5
      ⟨3603, 3619, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_39 :
    m8b_16aaaa_odBoxOk 5
      ⟨3619, 3635, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_40 :
    m8b_16aaaa_odBoxOk 5
      ⟨3635, 3651, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_41 :
    m8b_16aaaa_odBoxOk 5
      ⟨3651, 3667, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_42 :
    m8b_16aaaa_odBoxOk 5
      ⟨3667, 3683, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_43 :
    m8b_16aaaa_odBoxOk 5
      ⟨3683, 3699, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_44 :
    m8b_16aaaa_odBoxOk 5
      ⟨3699, 3715, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_45 :
    m8b_16aaaa_odBoxOk 5
      ⟨3715, 3731, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_46 :
    m8b_16aaaa_odBoxOk 5
      ⟨3731, 3747, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_47 :
    m8b_16aaaa_odBoxOk 5
      ⟨3747, 3763, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_48 :
    m8b_16aaaa_odBoxOk 5
      ⟨3763, 3779, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od5_g0_49 :
    m8b_16aaaa_odBoxOk 5
      ⟨3779, 3795, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
private def m8b_16aaaa_od5_g0_boxes : List OddFastBox :=
  [⟨3195, 3211, 512, 42, 10, 1, true⟩, ⟨3211, 3227, 512, 42, 10, 1, true⟩,
   ⟨3227, 3243, 512, 42, 10, 1, true⟩, ⟨3243, 3259, 512, 42, 11, 1, true⟩,
   ⟨3259, 3275, 512, 42, 11, 1, true⟩, ⟨3275, 3291, 512, 42, 12, 1, true⟩,
   ⟨3291, 3307, 512, 42, 12, 1, true⟩, ⟨3307, 3315, 512, 42, 11, 1, true⟩,
   ⟨3315, 3323, 512, 42, 11, 1, true⟩, ⟨3323, 3331, 512, 42, 11, 1, true⟩,
   ⟨3331, 3339, 512, 42, 11, 1, false⟩, ⟨3339, 3347, 512, 42, 11, 1, false⟩,
   ⟨3347, 3355, 512, 42, 11, 1, false⟩, ⟨3355, 3363, 512, 42, 11, 1, false⟩,
   ⟨3363, 3371, 512, 42, 11, 1, false⟩, ⟨3371, 3379, 512, 42, 12, 1, false⟩,
   ⟨3379, 3387, 512, 42, 12, 1, false⟩, ⟨3387, 3395, 512, 42, 12, 1, false⟩,
   ⟨3395, 3403, 512, 42, 11, 1, false⟩, ⟨3403, 3411, 512, 42, 11, 1, false⟩,
   ⟨3411, 3419, 512, 42, 11, 1, false⟩, ⟨3419, 3427, 512, 42, 11, 1, false⟩,
   ⟨3427, 3435, 512, 42, 11, 1, false⟩, ⟨3435, 3443, 512, 42, 11, 1, false⟩,
   ⟨3443, 3451, 512, 42, 11, 1, false⟩, ⟨3451, 3459, 512, 42, 11, 1, false⟩,
   ⟨3459, 3467, 512, 42, 11, 1, false⟩, ⟨3467, 3475, 512, 42, 11, 1, false⟩,
   ⟨3475, 3483, 512, 42, 11, 1, false⟩, ⟨3483, 3491, 512, 42, 11, 1, false⟩,
   ⟨3491, 3499, 512, 42, 10, 1, false⟩, ⟨3499, 3507, 512, 42, 10, 1, false⟩,
   ⟨3507, 3523, 512, 42, 14, 1, false⟩, ⟨3523, 3539, 512, 42, 12, 1, false⟩,
   ⟨3539, 3555, 512, 42, 12, 1, false⟩, ⟨3555, 3571, 512, 42, 11, 1, false⟩,
   ⟨3571, 3587, 512, 42, 11, 1, false⟩, ⟨3587, 3603, 512, 41, 11, 1, false⟩,
   ⟨3603, 3619, 512, 41, 10, 1, false⟩, ⟨3619, 3635, 512, 41, 10, 1, false⟩,
   ⟨3635, 3651, 512, 41, 10, 1, false⟩, ⟨3651, 3667, 512, 41, 10, 1, false⟩,
   ⟨3667, 3683, 512, 41, 10, 1, false⟩, ⟨3683, 3699, 512, 41, 10, 1, false⟩,
   ⟨3699, 3715, 512, 41, 10, 1, false⟩, ⟨3715, 3731, 512, 41, 10, 1, false⟩,
   ⟨3731, 3747, 512, 41, 9, 1, false⟩, ⟨3747, 3763, 512, 41, 9, 1, false⟩,
   ⟨3763, 3779, 512, 41, 9, 1, false⟩, ⟨3779, 3795, 512, 41, 9, 1, false⟩]
private theorem m8b_16aaaa_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_16aaaa_pPos m8b_16aaaa_pNeg m8b_16aaaa_pPosCol m8b_16aaaa_pNegCol
      4128 4132 10240 10245 8000 5 48 1 3795 512 3195 512 m8b_16aaaa_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od5_g0_49 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_16aaaa_od5_g0 :
    OnRect 4128 4132 10240 10245 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_16aaaa_alpha 48 1 5
        3195 512 3795 512) :=
  m8b_16aaaa_gOddSeg 5 3195 512 (by decide) 3795 512 (by decide)
    m8b_16aaaa_od5_g0_boxes rfl m8b_16aaaa_od5_g0_ok

private theorem m8b_16aaaa_od7_g0_0 :
    m8b_16aaaa_odBoxOk 7
      ⟨8583, 8603, 1024, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od7_g0_1 :
    m8b_16aaaa_odBoxOk 7
      ⟨8603, 8623, 1024, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od7_g0_2 :
    m8b_16aaaa_odBoxOk 7
      ⟨8623, 8643, 1024, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od7_g0_3 :
    m8b_16aaaa_odBoxOk 7
      ⟨8643, 8663, 1024, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od7_g0_4 :
    m8b_16aaaa_odBoxOk 7
      ⟨8663, 8683, 1024, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od7_g0_5 :
    m8b_16aaaa_odBoxOk 7
      ⟨8683, 8703, 1024, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od7_g0_6 :
    m8b_16aaaa_odBoxOk 7
      ⟨8703, 8723, 1024, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od7_g0_7 :
    m8b_16aaaa_odBoxOk 7
      ⟨8723, 8743, 1024, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od7_g0_8 :
    m8b_16aaaa_odBoxOk 7
      ⟨8743, 8763, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od7_g0_9 :
    m8b_16aaaa_odBoxOk 7
      ⟨8763, 8783, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od7_g0_10 :
    m8b_16aaaa_odBoxOk 7
      ⟨8783, 8803, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od7_g0_11 :
    m8b_16aaaa_odBoxOk 7
      ⟨8803, 8823, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od7_g0_12 :
    m8b_16aaaa_odBoxOk 7
      ⟨8823, 8843, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od7_g0_13 :
    m8b_16aaaa_odBoxOk 7
      ⟨8843, 8863, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaaa_od7_g0_14 :
    m8b_16aaaa_odBoxOk 7
      ⟨8863, 8903, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private def m8b_16aaaa_od7_g0_boxes : List OddFastBox :=
  [⟨8583, 8603, 1024, 40, 10, 1, true⟩, ⟨8603, 8623, 1024, 40, 10, 1, true⟩,
   ⟨8623, 8643, 1024, 40, 10, 1, true⟩, ⟨8643, 8663, 1024, 40, 11, 1, true⟩,
   ⟨8663, 8683, 1024, 40, 11, 1, true⟩, ⟨8683, 8703, 1024, 40, 12, 1, true⟩,
   ⟨8703, 8723, 1024, 40, 12, 1, true⟩, ⟨8723, 8743, 1024, 40, 13, 1, false⟩,
   ⟨8743, 8763, 1024, 40, 12, 1, false⟩, ⟨8763, 8783, 1024, 40, 12, 1, false⟩,
   ⟨8783, 8803, 1024, 40, 11, 1, false⟩, ⟨8803, 8823, 1024, 40, 10, 1, false⟩,
   ⟨8823, 8843, 1024, 40, 10, 1, false⟩, ⟨8843, 8863, 1024, 40, 10, 1, false⟩,
   ⟨8863, 8903, 1024, 40, 12, 1, false⟩]
private theorem m8b_16aaaa_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_16aaaa_pPos m8b_16aaaa_pNeg m8b_16aaaa_pPosCol m8b_16aaaa_pNegCol
      4128 4132 10240 10245 8000 7 48 1 8903 1024 8583 1024 m8b_16aaaa_od7_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od7_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od7_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od7_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od7_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od7_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od7_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od7_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od7_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od7_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od7_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od7_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od7_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od7_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od7_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_16aaaa_od7_g0_14 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_16aaaa_od7_g0 :
    OnRect 4128 4132 10240 10245 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_16aaaa_alpha 48 1 7
        8583 1024 8903 1024) :=
  m8b_16aaaa_gOddSeg 7 8583 1024 (by decide) 8903 1024 (by decide)
    m8b_16aaaa_od7_g0_boxes rfl m8b_16aaaa_od7_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
