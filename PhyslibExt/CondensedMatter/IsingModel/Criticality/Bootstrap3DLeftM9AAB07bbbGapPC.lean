/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAB07bbbCore

/-!
# Tile-level gap boxes for `m9aab_07bbb` (windows the parent `pcp029` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m9aab_07bbb_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m9aab_07bbb_m11 m9aab_07bbb_m12 m9aab_07bbb_m22
      m9aab_07bbb_m11Col m9aab_07bbb_m12Col m9aab_07bbb_m22Col
      m9aab_07bbb_hsI m9aab_07bbb_hσI m9aab_07bbb_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 16536 16544 43895 43920 32000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aab_07bbb_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9aab_07bbb_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m9aab_07bbb_m11 m9aab_07bbb_m12 m9aab_07bbb_m22
    m9aab_07bbb_m11Col m9aab_07bbb_m12Col m9aab_07bbb_m22Col
    (by decide) (by decide) (by decide) m9aab_07bbb_mat_ok
    m9aab_07bbb_m11Col_ok m9aab_07bbb_m12Col_ok m9aab_07bbb_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m9aab_07bbb_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m9aab_07bbb_pPos m9aab_07bbb_pNeg
      m9aab_07bbb_pPosCol m9aab_07bbb_pNegCol
      16536 16544 43895 43920 32000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 16536 16544 43895 43920 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aab_07bbb_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m9aab_07bbb_δ0I.Mem s35_scale
      (((43895 + 43920 - (16536 + 16544) : ℤ) : ℝ) / ((2 * 32000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m9aab_07bbb_hδI.Mem s35_scale
      (((43920 - 43895 + (16544 - 16536) : ℤ) : ℝ) / ((2 * 32000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9aab_07bbb_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9aab_07bbb_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m9aab_07bbb_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m9aab_07bbb_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9aab_07bbb_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m9aab_07bbb_psi_ok
    m9aab_07bbb_pPosCol_ok m9aab_07bbb_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m9aab_07bbb_ev0_g0_0 :
    m9aab_07bbb_evBoxOk 0
      ⟨384, 385, 128, 23, 8, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_ev0_g0_1 :
    m9aab_07bbb_evBoxOk 0
      ⟨385, 386, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private def m9aab_07bbb_ev0_g0_boxes : List EvenFastBox :=
  [⟨384, 385, 128, 23, 8, 1⟩, ⟨385, 386, 128, 23, 7, 1⟩]
private theorem m9aab_07bbb_ev0_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_m11 m9aab_07bbb_m12 m9aab_07bbb_m22
      m9aab_07bbb_m11Col m9aab_07bbb_m12Col m9aab_07bbb_m22Col
      m9aab_07bbb_hsI m9aab_07bbb_hσI m9aab_07bbb_heI
      0 48 1 386 128 384 128 m9aab_07bbb_ev0_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev0_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev0_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem m9aab_07bbb_ev0_g0 :
    OnRect 16536 16544 43895 43920 32000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aab_07bbb_alpha 48 1 0
        384 128 386 128) :=
  m9aab_07bbb_gEvenSeg 0 384 128 (by decide) 386 128 (by decide)
    m9aab_07bbb_ev0_g0_boxes rfl m9aab_07bbb_ev0_g0_ok

private theorem m9aab_07bbb_ev2_g0_0 :
    m9aab_07bbb_evBoxOk 2
      ⟨768, 769, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_ev2_g0_1 :
    m9aab_07bbb_evBoxOk 2
      ⟨769, 771, 256, 23, 8, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_ev2_g0_2 :
    m9aab_07bbb_evBoxOk 2
      ⟨771, 772, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private def m9aab_07bbb_ev2_g0_boxes : List EvenFastBox :=
  [⟨768, 769, 256, 27, 8, 1⟩, ⟨769, 771, 256, 23, 8, 1⟩, ⟨771, 772, 256, 27, 7, 1⟩]
private theorem m9aab_07bbb_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_m11 m9aab_07bbb_m12 m9aab_07bbb_m22
      m9aab_07bbb_m11Col m9aab_07bbb_m12Col m9aab_07bbb_m22Col
      m9aab_07bbb_hsI m9aab_07bbb_hσI m9aab_07bbb_heI
      2 48 1 772 256 768 256 m9aab_07bbb_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev2_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev2_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem m9aab_07bbb_ev2_g0 :
    OnRect 16536 16544 43895 43920 32000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aab_07bbb_alpha 48 1 2
        768 256 772 256) :=
  m9aab_07bbb_gEvenSeg 2 768 256 (by decide) 772 256 (by decide)
    m9aab_07bbb_ev2_g0_boxes rfl m9aab_07bbb_ev2_g0_ok

private theorem m9aab_07bbb_ev2_g1_0 :
    m9aab_07bbb_evBoxOk 2
      ⟨5643, 5651, 1024, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_ev2_g1_1 :
    m9aab_07bbb_evBoxOk 2
      ⟨5651, 5655, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_ev2_g1_2 :
    m9aab_07bbb_evBoxOk 2
      ⟨5655, 5659, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_ev2_g1_3 :
    m9aab_07bbb_evBoxOk 2
      ⟨5659, 5663, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_ev2_g1_4 :
    m9aab_07bbb_evBoxOk 2
      ⟨5663, 5667, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_ev2_g1_5 :
    m9aab_07bbb_evBoxOk 2
      ⟨5667, 5671, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_ev2_g1_6 :
    m9aab_07bbb_evBoxOk 2
      ⟨5671, 5675, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_ev2_g1_7 :
    m9aab_07bbb_evBoxOk 2
      ⟨5675, 5679, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_ev2_g1_8 :
    m9aab_07bbb_evBoxOk 2
      ⟨5679, 5683, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_ev2_g1_9 :
    m9aab_07bbb_evBoxOk 2
      ⟨5683, 5687, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_ev2_g1_10 :
    m9aab_07bbb_evBoxOk 2
      ⟨5687, 5691, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_ev2_g1_11 :
    m9aab_07bbb_evBoxOk 2
      ⟨5691, 5695, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_ev2_g1_12 :
    m9aab_07bbb_evBoxOk 2
      ⟨5695, 5699, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_ev2_g1_13 :
    m9aab_07bbb_evBoxOk 2
      ⟨5699, 5703, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_ev2_g1_14 :
    m9aab_07bbb_evBoxOk 2
      ⟨5703, 5707, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_ev2_g1_15 :
    m9aab_07bbb_evBoxOk 2
      ⟨5707, 5711, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_ev2_g1_16 :
    m9aab_07bbb_evBoxOk 2
      ⟨5711, 5715, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_ev2_g1_17 :
    m9aab_07bbb_evBoxOk 2
      ⟨5715, 5719, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_ev2_g1_18 :
    m9aab_07bbb_evBoxOk 2
      ⟨5719, 5723, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_ev2_g1_19 :
    m9aab_07bbb_evBoxOk 2
      ⟨5723, 5727, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_ev2_g1_20 :
    m9aab_07bbb_evBoxOk 2
      ⟨5727, 5731, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_ev2_g1_21 :
    m9aab_07bbb_evBoxOk 2
      ⟨5731, 5735, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_ev2_g1_22 :
    m9aab_07bbb_evBoxOk 2
      ⟨5735, 5739, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_ev2_g1_23 :
    m9aab_07bbb_evBoxOk 2
      ⟨5739, 5743, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_ev2_g1_24 :
    m9aab_07bbb_evBoxOk 2
      ⟨5743, 5747, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_ev2_g1_25 :
    m9aab_07bbb_evBoxOk 2
      ⟨5747, 5751, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_ev2_g1_26 :
    m9aab_07bbb_evBoxOk 2
      ⟨5751, 5759, 1024, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_ev2_g1_27 :
    m9aab_07bbb_evBoxOk 2
      ⟨5759, 5765, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_ev2_g1_28 :
    m9aab_07bbb_evBoxOk 2
      ⟨5765, 5771, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private def m9aab_07bbb_ev2_g1_boxes : List EvenFastBox :=
  [⟨5643, 5651, 1024, 22, 8, 1⟩, ⟨5651, 5655, 1024, 26, 7, 1⟩, ⟨5655, 5659, 1024, 26, 7, 1⟩,
   ⟨5659, 5663, 1024, 26, 7, 1⟩, ⟨5663, 5667, 1024, 26, 7, 1⟩, ⟨5667, 5671, 1024, 26, 7, 1⟩,
   ⟨5671, 5675, 1024, 26, 7, 1⟩, ⟨5675, 5679, 1024, 26, 7, 1⟩, ⟨5679, 5683, 1024, 26, 7, 1⟩,
   ⟨5683, 5687, 1024, 26, 7, 1⟩, ⟨5687, 5691, 1024, 26, 7, 1⟩, ⟨5691, 5695, 1024, 26, 7, 1⟩,
   ⟨5695, 5699, 1024, 26, 8, 1⟩, ⟨5699, 5703, 1024, 26, 8, 1⟩, ⟨5703, 5707, 1024, 26, 8, 1⟩,
   ⟨5707, 5711, 1024, 26, 7, 1⟩, ⟨5711, 5715, 1024, 26, 7, 1⟩, ⟨5715, 5719, 1024, 26, 7, 1⟩,
   ⟨5719, 5723, 1024, 26, 7, 1⟩, ⟨5723, 5727, 1024, 26, 7, 1⟩, ⟨5727, 5731, 1024, 26, 7, 1⟩,
   ⟨5731, 5735, 1024, 26, 7, 1⟩, ⟨5735, 5739, 1024, 26, 7, 1⟩, ⟨5739, 5743, 1024, 26, 7, 1⟩,
   ⟨5743, 5747, 1024, 26, 7, 1⟩, ⟨5747, 5751, 1024, 26, 7, 1⟩, ⟨5751, 5759, 1024, 22, 8, 1⟩,
   ⟨5759, 5765, 1024, 26, 7, 1⟩, ⟨5765, 5771, 1024, 26, 7, 1⟩]
private theorem m9aab_07bbb_ev2_g1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_m11 m9aab_07bbb_m12 m9aab_07bbb_m22
      m9aab_07bbb_m11Col m9aab_07bbb_m12Col m9aab_07bbb_m22Col
      m9aab_07bbb_hsI m9aab_07bbb_hσI m9aab_07bbb_heI
      2 48 1 5771 1024 5643 1024 m9aab_07bbb_ev2_g1_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev2_g1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev2_g1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev2_g1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev2_g1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev2_g1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev2_g1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev2_g1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev2_g1_7 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev2_g1_8 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev2_g1_9 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev2_g1_10 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev2_g1_11 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev2_g1_12 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev2_g1_13 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev2_g1_14 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev2_g1_15 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev2_g1_16 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev2_g1_17 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev2_g1_18 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev2_g1_19 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev2_g1_20 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev2_g1_21 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev2_g1_22 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev2_g1_23 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev2_g1_24 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev2_g1_25 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev2_g1_26 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev2_g1_27 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev2_g1_28 <|
  checkEvenSegFast_nil (by decide)

private theorem m9aab_07bbb_ev2_g1 :
    OnRect 16536 16544 43895 43920 32000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aab_07bbb_alpha 48 1 2
        5643 1024 5771 1024) :=
  m9aab_07bbb_gEvenSeg 2 5643 1024 (by decide) 5771 1024 (by decide)
    m9aab_07bbb_ev2_g1_boxes rfl m9aab_07bbb_ev2_g1_ok

private theorem m9aab_07bbb_ev4_g0_0 :
    m9aab_07bbb_evBoxOk 4
      ⟨1280, 1281, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_ev4_g0_1 :
    m9aab_07bbb_evBoxOk 4
      ⟨1281, 1283, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_ev4_g0_2 :
    m9aab_07bbb_evBoxOk 4
      ⟨1283, 1284, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private def m9aab_07bbb_ev4_g0_boxes : List EvenFastBox :=
  [⟨1280, 1281, 256, 26, 7, 1⟩, ⟨1281, 1283, 256, 22, 6, 1⟩, ⟨1283, 1284, 256, 26, 5, 1⟩]
private theorem m9aab_07bbb_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_m11 m9aab_07bbb_m12 m9aab_07bbb_m22
      m9aab_07bbb_m11Col m9aab_07bbb_m12Col m9aab_07bbb_m22Col
      m9aab_07bbb_hsI m9aab_07bbb_hσI m9aab_07bbb_heI
      4 48 1 1284 256 1280 256 m9aab_07bbb_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev4_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev4_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem m9aab_07bbb_ev4_g0 :
    OnRect 16536 16544 43895 43920 32000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aab_07bbb_alpha 48 1 4
        1280 256 1284 256) :=
  m9aab_07bbb_gEvenSeg 4 1280 256 (by decide) 1284 256 (by decide)
    m9aab_07bbb_ev4_g0_boxes rfl m9aab_07bbb_ev4_g0_ok

private theorem m9aab_07bbb_ev4_g1_0 :
    m9aab_07bbb_evBoxOk 4
      ⟨5533, 5541, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_ev4_g1_1 :
    m9aab_07bbb_evBoxOk 4
      ⟨5541, 5549, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_ev4_g1_2 :
    m9aab_07bbb_evBoxOk 4
      ⟨5549, 5557, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_ev4_g1_3 :
    m9aab_07bbb_evBoxOk 4
      ⟨5557, 5565, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private def m9aab_07bbb_ev4_g1_boxes : List EvenFastBox :=
  [⟨5533, 5541, 1024, 22, 7, 1⟩, ⟨5541, 5549, 1024, 22, 7, 1⟩, ⟨5549, 5557, 1024, 22, 7, 1⟩,
   ⟨5557, 5565, 1024, 22, 7, 1⟩]
private theorem m9aab_07bbb_ev4_g1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_m11 m9aab_07bbb_m12 m9aab_07bbb_m22
      m9aab_07bbb_m11Col m9aab_07bbb_m12Col m9aab_07bbb_m22Col
      m9aab_07bbb_hsI m9aab_07bbb_hσI m9aab_07bbb_heI
      4 48 1 5565 1024 5533 1024 m9aab_07bbb_ev4_g1_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev4_g1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev4_g1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev4_g1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev4_g1_3 <|
  checkEvenSegFast_nil (by decide)

private theorem m9aab_07bbb_ev4_g1 :
    OnRect 16536 16544 43895 43920 32000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aab_07bbb_alpha 48 1 4
        5533 1024 5565 1024) :=
  m9aab_07bbb_gEvenSeg 4 5533 1024 (by decide) 5565 1024 (by decide)
    m9aab_07bbb_ev4_g1_boxes rfl m9aab_07bbb_ev4_g1_ok

private theorem m9aab_07bbb_ev6_g0_0 :
    m9aab_07bbb_evBoxOk 6
      ⟨3584, 3585, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_ev6_g0_1 :
    m9aab_07bbb_evBoxOk 6
      ⟨3585, 3587, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_ev6_g0_2 :
    m9aab_07bbb_evBoxOk 6
      ⟨3587, 3591, 512, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_ev6_g0_3 :
    m9aab_07bbb_evBoxOk 6
      ⟨3591, 3592, 512, 25, 6, 1⟩ = true := by
  decide +kernel
private def m9aab_07bbb_ev6_g0_boxes : List EvenFastBox :=
  [⟨3584, 3585, 512, 25, 7, 1⟩, ⟨3585, 3587, 512, 25, 7, 1⟩, ⟨3587, 3591, 512, 21, 6, 1⟩,
   ⟨3591, 3592, 512, 25, 6, 1⟩]
private theorem m9aab_07bbb_ev6_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_m11 m9aab_07bbb_m12 m9aab_07bbb_m22
      m9aab_07bbb_m11Col m9aab_07bbb_m12Col m9aab_07bbb_m22Col
      m9aab_07bbb_hsI m9aab_07bbb_hσI m9aab_07bbb_heI
      6 48 1 3592 512 3584 512 m9aab_07bbb_ev6_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev6_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev6_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev6_g0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07bbb_ev6_g0_3 <|
  checkEvenSegFast_nil (by decide)

private theorem m9aab_07bbb_ev6_g0 :
    OnRect 16536 16544 43895 43920 32000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aab_07bbb_alpha 48 1 6
        3584 512 3592 512) :=
  m9aab_07bbb_gEvenSeg 6 3584 512 (by decide) 3592 512 (by decide)
    m9aab_07bbb_ev6_g0_boxes rfl m9aab_07bbb_ev6_g0_ok

private theorem m9aab_07bbb_od0_g0_0 :
    m9aab_07bbb_odBoxOk 0
      ⟨7275, 7303, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od0_g0_1 :
    m9aab_07bbb_odBoxOk 0
      ⟨7303, 7331, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od0_g0_2 :
    m9aab_07bbb_odBoxOk 0
      ⟨7331, 7345, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od0_g0_3 :
    m9aab_07bbb_odBoxOk 0
      ⟨7345, 7359, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od0_g0_4 :
    m9aab_07bbb_odBoxOk 0
      ⟨7359, 7373, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od0_g0_5 :
    m9aab_07bbb_odBoxOk 0
      ⟨7373, 7387, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od0_g0_6 :
    m9aab_07bbb_odBoxOk 0
      ⟨7387, 7401, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od0_g0_7 :
    m9aab_07bbb_odBoxOk 0
      ⟨7401, 7415, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od0_g0_8 :
    m9aab_07bbb_odBoxOk 0
      ⟨7415, 7429, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od0_g0_9 :
    m9aab_07bbb_odBoxOk 0
      ⟨7429, 7443, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od0_g0_10 :
    m9aab_07bbb_odBoxOk 0
      ⟨7443, 7457, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od0_g0_11 :
    m9aab_07bbb_odBoxOk 0
      ⟨7457, 7485, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od0_g0_12 :
    m9aab_07bbb_odBoxOk 0
      ⟨7485, 7499, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private def m9aab_07bbb_od0_g0_boxes : List OddFastBox :=
  [⟨7275, 7303, 1024, 41, 11, 1, false⟩, ⟨7303, 7331, 1024, 41, 13, 1, false⟩,
   ⟨7331, 7345, 1024, 41, 11, 1, false⟩, ⟨7345, 7359, 1024, 41, 11, 1, false⟩,
   ⟨7359, 7373, 1024, 41, 11, 1, false⟩, ⟨7373, 7387, 1024, 41, 11, 1, false⟩,
   ⟨7387, 7401, 1024, 41, 11, 1, false⟩, ⟨7401, 7415, 1024, 41, 11, 1, false⟩,
   ⟨7415, 7429, 1024, 41, 11, 1, false⟩, ⟨7429, 7443, 1024, 41, 11, 1, false⟩,
   ⟨7443, 7457, 1024, 41, 10, 1, false⟩, ⟨7457, 7485, 1024, 41, 12, 1, false⟩,
   ⟨7485, 7499, 1024, 41, 10, 1, false⟩]
private theorem m9aab_07bbb_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_pPos m9aab_07bbb_pNeg m9aab_07bbb_pPosCol m9aab_07bbb_pNegCol
      16536 16544 43895 43920 32000 0 48 1 7499 1024 7275 1024 m9aab_07bbb_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od0_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od0_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od0_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od0_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od0_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od0_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od0_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od0_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od0_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od0_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od0_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od0_g0_12 <|
  checkOddSegFast_nil (by decide)

private theorem m9aab_07bbb_od0_g0 :
    OnRect 16536 16544 43895 43920 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aab_07bbb_alpha 48 1 0
        7275 1024 7499 1024) :=
  m9aab_07bbb_gOddSeg 0 7275 1024 (by decide) 7499 1024 (by decide)
    m9aab_07bbb_od0_g0_boxes rfl m9aab_07bbb_od0_g0_ok

private theorem m9aab_07bbb_od2_g0_0 :
    m9aab_07bbb_odBoxOk 2
      ⟨3549, 3581, 1024, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_1 :
    m9aab_07bbb_odBoxOk 2
      ⟨3581, 3613, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_2 :
    m9aab_07bbb_odBoxOk 2
      ⟨3613, 3629, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_3 :
    m9aab_07bbb_odBoxOk 2
      ⟨3629, 3645, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_4 :
    m9aab_07bbb_odBoxOk 2
      ⟨3645, 3661, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_5 :
    m9aab_07bbb_odBoxOk 2
      ⟨3661, 3677, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_6 :
    m9aab_07bbb_odBoxOk 2
      ⟨3677, 3693, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_7 :
    m9aab_07bbb_odBoxOk 2
      ⟨3693, 3709, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_8 :
    m9aab_07bbb_odBoxOk 2
      ⟨3709, 3725, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_9 :
    m9aab_07bbb_odBoxOk 2
      ⟨3725, 3741, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_10 :
    m9aab_07bbb_odBoxOk 2
      ⟨3741, 3757, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_11 :
    m9aab_07bbb_odBoxOk 2
      ⟨3757, 3773, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_12 :
    m9aab_07bbb_odBoxOk 2
      ⟨3773, 3789, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_13 :
    m9aab_07bbb_odBoxOk 2
      ⟨3789, 3805, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_14 :
    m9aab_07bbb_odBoxOk 2
      ⟨3805, 3821, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_15 :
    m9aab_07bbb_odBoxOk 2
      ⟨3821, 3829, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_16 :
    m9aab_07bbb_odBoxOk 2
      ⟨3829, 3837, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_17 :
    m9aab_07bbb_odBoxOk 2
      ⟨3837, 3845, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_18 :
    m9aab_07bbb_odBoxOk 2
      ⟨3845, 3853, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_19 :
    m9aab_07bbb_odBoxOk 2
      ⟨3853, 3861, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_20 :
    m9aab_07bbb_odBoxOk 2
      ⟨3861, 3869, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_21 :
    m9aab_07bbb_odBoxOk 2
      ⟨3869, 3877, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_22 :
    m9aab_07bbb_odBoxOk 2
      ⟨3877, 3885, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_23 :
    m9aab_07bbb_odBoxOk 2
      ⟨3885, 3893, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_24 :
    m9aab_07bbb_odBoxOk 2
      ⟨3893, 3901, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_25 :
    m9aab_07bbb_odBoxOk 2
      ⟨3901, 3909, 1024, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_26 :
    m9aab_07bbb_odBoxOk 2
      ⟨3909, 3917, 1024, 45, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_27 :
    m9aab_07bbb_odBoxOk 2
      ⟨3917, 3921, 1024, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_28 :
    m9aab_07bbb_odBoxOk 2
      ⟨3921, 3925, 1024, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_29 :
    m9aab_07bbb_odBoxOk 2
      ⟨3925, 3929, 1024, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_30 :
    m9aab_07bbb_odBoxOk 2
      ⟨3929, 3933, 1024, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_31 :
    m9aab_07bbb_odBoxOk 2
      ⟨3933, 3937, 1024, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_32 :
    m9aab_07bbb_odBoxOk 2
      ⟨3937, 3941, 1024, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_33 :
    m9aab_07bbb_odBoxOk 2
      ⟨3941, 3945, 1024, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_34 :
    m9aab_07bbb_odBoxOk 2
      ⟨3945, 3949, 1024, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_35 :
    m9aab_07bbb_odBoxOk 2
      ⟨3949, 3953, 1024, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_36 :
    m9aab_07bbb_odBoxOk 2
      ⟨3953, 3957, 1024, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_37 :
    m9aab_07bbb_odBoxOk 2
      ⟨3957, 3961, 1024, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_38 :
    m9aab_07bbb_odBoxOk 2
      ⟨3961, 3965, 1024, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_39 :
    m9aab_07bbb_odBoxOk 2
      ⟨3965, 3969, 1024, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_40 :
    m9aab_07bbb_odBoxOk 2
      ⟨3969, 3973, 1024, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_41 :
    m9aab_07bbb_odBoxOk 2
      ⟨3973, 3977, 1024, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_42 :
    m9aab_07bbb_odBoxOk 2
      ⟨3977, 3981, 1024, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_43 :
    m9aab_07bbb_odBoxOk 2
      ⟨3981, 3985, 1024, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_44 :
    m9aab_07bbb_odBoxOk 2
      ⟨3985, 3989, 1024, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_45 :
    m9aab_07bbb_odBoxOk 2
      ⟨3989, 3993, 1024, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_46 :
    m9aab_07bbb_odBoxOk 2
      ⟨3993, 3997, 1024, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_47 :
    m9aab_07bbb_odBoxOk 2
      ⟨3997, 4001, 1024, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_48 :
    m9aab_07bbb_odBoxOk 2
      ⟨4001, 4005, 1024, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_49 :
    m9aab_07bbb_odBoxOk 2
      ⟨4005, 4009, 1024, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_50 :
    m9aab_07bbb_odBoxOk 2
      ⟨4009, 4013, 1024, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_51 :
    m9aab_07bbb_odBoxOk 2
      ⟨4013, 4017, 1024, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_52 :
    m9aab_07bbb_odBoxOk 2
      ⟨4017, 4021, 1024, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_53 :
    m9aab_07bbb_odBoxOk 2
      ⟨4021, 4025, 1024, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_54 :
    m9aab_07bbb_odBoxOk 2
      ⟨4025, 4029, 1024, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_55 :
    m9aab_07bbb_odBoxOk 2
      ⟨4029, 4033, 1024, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_56 :
    m9aab_07bbb_odBoxOk 2
      ⟨4033, 4041, 1024, 45, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_57 :
    m9aab_07bbb_odBoxOk 2
      ⟨4041, 4049, 1024, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_58 :
    m9aab_07bbb_odBoxOk 2
      ⟨4049, 4057, 1024, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_59 :
    m9aab_07bbb_odBoxOk 2
      ⟨4057, 4065, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_60 :
    m9aab_07bbb_odBoxOk 2
      ⟨4065, 4073, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_61 :
    m9aab_07bbb_odBoxOk 2
      ⟨4073, 4081, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_62 :
    m9aab_07bbb_odBoxOk 2
      ⟨4081, 4089, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_63 :
    m9aab_07bbb_odBoxOk 2
      ⟨4089, 4097, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_64 :
    m9aab_07bbb_odBoxOk 2
      ⟨4097, 4105, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_65 :
    m9aab_07bbb_odBoxOk 2
      ⟨4105, 4113, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_66 :
    m9aab_07bbb_odBoxOk 2
      ⟨4113, 4121, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_67 :
    m9aab_07bbb_odBoxOk 2
      ⟨4121, 4129, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_68 :
    m9aab_07bbb_odBoxOk 2
      ⟨4129, 4137, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_69 :
    m9aab_07bbb_odBoxOk 2
      ⟨4137, 4145, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_70 :
    m9aab_07bbb_odBoxOk 2
      ⟨4145, 4153, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_71 :
    m9aab_07bbb_odBoxOk 2
      ⟨4153, 4161, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_72 :
    m9aab_07bbb_odBoxOk 2
      ⟨4161, 4169, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_73 :
    m9aab_07bbb_odBoxOk 2
      ⟨4169, 4177, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_74 :
    m9aab_07bbb_odBoxOk 2
      ⟨4177, 4185, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_75 :
    m9aab_07bbb_odBoxOk 2
      ⟨4185, 4193, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_76 :
    m9aab_07bbb_odBoxOk 2
      ⟨4193, 4201, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_77 :
    m9aab_07bbb_odBoxOk 2
      ⟨4201, 4209, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_78 :
    m9aab_07bbb_odBoxOk 2
      ⟨4209, 4217, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_79 :
    m9aab_07bbb_odBoxOk 2
      ⟨4217, 4225, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_80 :
    m9aab_07bbb_odBoxOk 2
      ⟨4225, 4233, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_81 :
    m9aab_07bbb_odBoxOk 2
      ⟨4233, 4241, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_82 :
    m9aab_07bbb_odBoxOk 2
      ⟨4241, 4249, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_83 :
    m9aab_07bbb_odBoxOk 2
      ⟨4249, 4257, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_84 :
    m9aab_07bbb_odBoxOk 2
      ⟨4257, 4265, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_85 :
    m9aab_07bbb_odBoxOk 2
      ⟨4265, 4273, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_86 :
    m9aab_07bbb_odBoxOk 2
      ⟨4273, 4281, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_87 :
    m9aab_07bbb_odBoxOk 2
      ⟨4281, 4289, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_88 :
    m9aab_07bbb_odBoxOk 2
      ⟨4289, 4297, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_89 :
    m9aab_07bbb_odBoxOk 2
      ⟨4297, 4305, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_90 :
    m9aab_07bbb_odBoxOk 2
      ⟨4305, 4313, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_91 :
    m9aab_07bbb_odBoxOk 2
      ⟨4313, 4321, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_92 :
    m9aab_07bbb_odBoxOk 2
      ⟨4321, 4329, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_93 :
    m9aab_07bbb_odBoxOk 2
      ⟨4329, 4337, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_94 :
    m9aab_07bbb_odBoxOk 2
      ⟨4337, 4345, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_95 :
    m9aab_07bbb_odBoxOk 2
      ⟨4345, 4353, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_96 :
    m9aab_07bbb_odBoxOk 2
      ⟨4353, 4361, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_97 :
    m9aab_07bbb_odBoxOk 2
      ⟨4361, 4369, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_98 :
    m9aab_07bbb_odBoxOk 2
      ⟨4369, 4377, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_99 :
    m9aab_07bbb_odBoxOk 2
      ⟨4377, 4385, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_100 :
    m9aab_07bbb_odBoxOk 2
      ⟨4385, 4393, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_101 :
    m9aab_07bbb_odBoxOk 2
      ⟨4393, 4401, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_102 :
    m9aab_07bbb_odBoxOk 2
      ⟨4401, 4409, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_103 :
    m9aab_07bbb_odBoxOk 2
      ⟨4409, 4417, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_104 :
    m9aab_07bbb_odBoxOk 2
      ⟨4417, 4425, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_105 :
    m9aab_07bbb_odBoxOk 2
      ⟨4425, 4433, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_106 :
    m9aab_07bbb_odBoxOk 2
      ⟨4433, 4441, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_107 :
    m9aab_07bbb_odBoxOk 2
      ⟨4441, 4449, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_108 :
    m9aab_07bbb_odBoxOk 2
      ⟨4449, 4457, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_109 :
    m9aab_07bbb_odBoxOk 2
      ⟨4457, 4465, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_110 :
    m9aab_07bbb_odBoxOk 2
      ⟨4465, 4473, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_111 :
    m9aab_07bbb_odBoxOk 2
      ⟨4473, 4481, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_112 :
    m9aab_07bbb_odBoxOk 2
      ⟨4481, 4489, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_113 :
    m9aab_07bbb_odBoxOk 2
      ⟨4489, 4497, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_114 :
    m9aab_07bbb_odBoxOk 2
      ⟨4497, 4505, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_115 :
    m9aab_07bbb_odBoxOk 2
      ⟨4505, 4513, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_116 :
    m9aab_07bbb_odBoxOk 2
      ⟨4513, 4521, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_117 :
    m9aab_07bbb_odBoxOk 2
      ⟨4521, 4529, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_118 :
    m9aab_07bbb_odBoxOk 2
      ⟨4529, 4537, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_119 :
    m9aab_07bbb_odBoxOk 2
      ⟨4537, 4545, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_120 :
    m9aab_07bbb_odBoxOk 2
      ⟨4545, 4553, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_121 :
    m9aab_07bbb_odBoxOk 2
      ⟨4553, 4561, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_122 :
    m9aab_07bbb_odBoxOk 2
      ⟨4561, 4569, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_123 :
    m9aab_07bbb_odBoxOk 2
      ⟨4569, 4577, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_124 :
    m9aab_07bbb_odBoxOk 2
      ⟨4577, 4585, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_125 :
    m9aab_07bbb_odBoxOk 2
      ⟨4585, 4593, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_126 :
    m9aab_07bbb_odBoxOk 2
      ⟨4593, 4601, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_127 :
    m9aab_07bbb_odBoxOk 2
      ⟨4601, 4609, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_128 :
    m9aab_07bbb_odBoxOk 2
      ⟨4609, 4617, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_129 :
    m9aab_07bbb_odBoxOk 2
      ⟨4617, 4625, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_130 :
    m9aab_07bbb_odBoxOk 2
      ⟨4625, 4633, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_131 :
    m9aab_07bbb_odBoxOk 2
      ⟨4633, 4641, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_132 :
    m9aab_07bbb_odBoxOk 2
      ⟨4641, 4649, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_133 :
    m9aab_07bbb_odBoxOk 2
      ⟨4649, 4657, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_134 :
    m9aab_07bbb_odBoxOk 2
      ⟨4657, 4665, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_135 :
    m9aab_07bbb_odBoxOk 2
      ⟨4665, 4673, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_136 :
    m9aab_07bbb_odBoxOk 2
      ⟨4673, 4681, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_137 :
    m9aab_07bbb_odBoxOk 2
      ⟨4681, 4697, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_138 :
    m9aab_07bbb_odBoxOk 2
      ⟨4697, 4713, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_139 :
    m9aab_07bbb_odBoxOk 2
      ⟨4713, 4729, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_140 :
    m9aab_07bbb_odBoxOk 2
      ⟨4729, 4745, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_141 :
    m9aab_07bbb_odBoxOk 2
      ⟨4745, 4761, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_142 :
    m9aab_07bbb_odBoxOk 2
      ⟨4761, 4777, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_143 :
    m9aab_07bbb_odBoxOk 2
      ⟨4777, 4793, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_144 :
    m9aab_07bbb_odBoxOk 2
      ⟨4793, 4809, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_145 :
    m9aab_07bbb_odBoxOk 2
      ⟨4809, 4825, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_146 :
    m9aab_07bbb_odBoxOk 2
      ⟨4825, 4841, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_147 :
    m9aab_07bbb_odBoxOk 2
      ⟨4841, 4857, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_148 :
    m9aab_07bbb_odBoxOk 2
      ⟨4857, 4873, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_149 :
    m9aab_07bbb_odBoxOk 2
      ⟨4873, 4889, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_150 :
    m9aab_07bbb_odBoxOk 2
      ⟨4889, 4905, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_151 :
    m9aab_07bbb_odBoxOk 2
      ⟨4905, 4921, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_152 :
    m9aab_07bbb_odBoxOk 2
      ⟨4921, 4937, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_153 :
    m9aab_07bbb_odBoxOk 2
      ⟨4937, 4953, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_154 :
    m9aab_07bbb_odBoxOk 2
      ⟨4953, 4969, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_155 :
    m9aab_07bbb_odBoxOk 2
      ⟨4969, 4985, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_156 :
    m9aab_07bbb_odBoxOk 2
      ⟨4985, 5001, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_157 :
    m9aab_07bbb_odBoxOk 2
      ⟨5001, 5017, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_158 :
    m9aab_07bbb_odBoxOk 2
      ⟨5017, 5033, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_159 :
    m9aab_07bbb_odBoxOk 2
      ⟨5033, 5049, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_160 :
    m9aab_07bbb_odBoxOk 2
      ⟨5049, 5065, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_161 :
    m9aab_07bbb_odBoxOk 2
      ⟨5065, 5081, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_162 :
    m9aab_07bbb_odBoxOk 2
      ⟨5081, 5113, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_163 :
    m9aab_07bbb_odBoxOk 2
      ⟨5113, 5145, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_164 :
    m9aab_07bbb_odBoxOk 2
      ⟨5145, 5177, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_165 :
    m9aab_07bbb_odBoxOk 2
      ⟨5177, 5209, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_166 :
    m9aab_07bbb_odBoxOk 2
      ⟨5209, 5241, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_167 :
    m9aab_07bbb_odBoxOk 2
      ⟨5241, 5273, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_168 :
    m9aab_07bbb_odBoxOk 2
      ⟨5273, 5305, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_169 :
    m9aab_07bbb_odBoxOk 2
      ⟨5305, 5337, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_170 :
    m9aab_07bbb_odBoxOk 2
      ⟨5337, 5369, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_171 :
    m9aab_07bbb_odBoxOk 2
      ⟨5369, 5401, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_172 :
    m9aab_07bbb_odBoxOk 2
      ⟨5401, 5433, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_173 :
    m9aab_07bbb_odBoxOk 2
      ⟨5433, 5465, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_174 :
    m9aab_07bbb_odBoxOk 2
      ⟨5465, 5497, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_175 :
    m9aab_07bbb_odBoxOk 2
      ⟨5497, 5529, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od2_g0_176 :
    m9aab_07bbb_odBoxOk 2
      ⟨5529, 5565, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private def m9aab_07bbb_od2_g0_boxes_c0 : List OddFastBox :=
  [⟨3549, 3581, 1024, 45, 11, 1, true⟩, ⟨3581, 3613, 1024, 45, 12, 1, true⟩,
   ⟨3613, 3629, 1024, 45, 11, 1, false⟩, ⟨3629, 3645, 1024, 45, 12, 1, false⟩,
   ⟨3645, 3661, 1024, 45, 12, 1, false⟩, ⟨3661, 3677, 1024, 45, 12, 1, false⟩,
   ⟨3677, 3693, 1024, 45, 12, 1, false⟩, ⟨3693, 3709, 1024, 45, 12, 1, false⟩,
   ⟨3709, 3725, 1024, 45, 12, 1, false⟩, ⟨3725, 3741, 1024, 45, 13, 1, false⟩,
   ⟨3741, 3757, 1024, 45, 13, 1, false⟩, ⟨3757, 3773, 1024, 45, 13, 1, false⟩,
   ⟨3773, 3789, 1024, 45, 14, 1, false⟩, ⟨3789, 3805, 1024, 45, 14, 1, false⟩,
   ⟨3805, 3821, 1024, 45, 15, 1, false⟩, ⟨3821, 3829, 1024, 45, 13, 1, false⟩,
   ⟨3829, 3837, 1024, 45, 13, 1, false⟩, ⟨3837, 3845, 1024, 45, 13, 1, false⟩,
   ⟨3845, 3853, 1024, 45, 14, 1, false⟩, ⟨3853, 3861, 1024, 45, 14, 1, false⟩,
   ⟨3861, 3869, 1024, 45, 14, 1, false⟩, ⟨3869, 3877, 1024, 45, 14, 1, false⟩,
   ⟨3877, 3885, 1024, 45, 14, 1, false⟩, ⟨3885, 3893, 1024, 45, 15, 1, false⟩,
   ⟨3893, 3901, 1024, 45, 15, 1, false⟩, ⟨3901, 3909, 1024, 45, 16, 1, false⟩,
   ⟨3909, 3917, 1024, 45, 17, 1, false⟩, ⟨3917, 3921, 1024, 51, 15, 1, false⟩,
   ⟨3921, 3925, 1024, 51, 15, 1, false⟩, ⟨3925, 3929, 1024, 51, 15, 1, false⟩,
   ⟨3929, 3933, 1024, 51, 15, 1, false⟩, ⟨3933, 3937, 1024, 51, 15, 1, false⟩,
   ⟨3937, 3941, 1024, 51, 16, 1, false⟩, ⟨3941, 3945, 1024, 51, 16, 1, false⟩,
   ⟨3945, 3949, 1024, 51, 16, 1, false⟩, ⟨3949, 3953, 1024, 51, 16, 1, false⟩,
   ⟨3953, 3957, 1024, 51, 17, 1, false⟩, ⟨3957, 3961, 1024, 51, 17, 1, false⟩,
   ⟨3961, 3965, 1024, 51, 17, 1, false⟩, ⟨3965, 3969, 1024, 51, 17, 1, false⟩,
   ⟨3969, 3973, 1024, 51, 17, 1, false⟩, ⟨3973, 3977, 1024, 51, 17, 1, false⟩,
   ⟨3977, 3981, 1024, 51, 17, 1, false⟩, ⟨3981, 3985, 1024, 51, 17, 1, false⟩,
   ⟨3985, 3989, 1024, 51, 16, 1, false⟩, ⟨3989, 3993, 1024, 51, 16, 1, false⟩,
   ⟨3993, 3997, 1024, 51, 16, 1, false⟩, ⟨3997, 4001, 1024, 51, 16, 1, false⟩,
   ⟨4001, 4005, 1024, 51, 16, 1, false⟩, ⟨4005, 4009, 1024, 51, 15, 1, false⟩,
   ⟨4009, 4013, 1024, 51, 15, 1, false⟩, ⟨4013, 4017, 1024, 51, 15, 1, false⟩,
   ⟨4017, 4021, 1024, 51, 15, 1, false⟩, ⟨4021, 4025, 1024, 51, 15, 1, false⟩,
   ⟨4025, 4029, 1024, 51, 15, 1, false⟩, ⟨4029, 4033, 1024, 51, 15, 1, false⟩,
   ⟨4033, 4041, 1024, 45, 17, 1, false⟩, ⟨4041, 4049, 1024, 45, 16, 1, false⟩,
   ⟨4049, 4057, 1024, 45, 16, 1, false⟩, ⟨4057, 4065, 1024, 45, 15, 1, false⟩]
private def m9aab_07bbb_od2_g0_boxes_c1 : List OddFastBox :=
  [⟨4065, 4073, 1024, 45, 15, 1, false⟩, ⟨4073, 4081, 1024, 45, 15, 1, false⟩,
   ⟨4081, 4089, 1024, 45, 15, 1, false⟩, ⟨4089, 4097, 1024, 45, 15, 1, false⟩,
   ⟨4097, 4105, 1024, 44, 14, 1, false⟩, ⟨4105, 4113, 1024, 44, 14, 1, false⟩,
   ⟨4113, 4121, 1024, 44, 14, 1, false⟩, ⟨4121, 4129, 1024, 44, 14, 1, false⟩,
   ⟨4129, 4137, 1024, 44, 14, 1, false⟩, ⟨4137, 4145, 1024, 44, 14, 1, false⟩,
   ⟨4145, 4153, 1024, 44, 14, 1, false⟩, ⟨4153, 4161, 1024, 44, 14, 1, false⟩,
   ⟨4161, 4169, 1024, 44, 14, 1, false⟩, ⟨4169, 4177, 1024, 44, 14, 1, false⟩,
   ⟨4177, 4185, 1024, 44, 14, 1, false⟩, ⟨4185, 4193, 1024, 44, 14, 1, false⟩,
   ⟨4193, 4201, 1024, 44, 14, 1, false⟩, ⟨4201, 4209, 1024, 44, 14, 1, false⟩,
   ⟨4209, 4217, 1024, 44, 14, 1, false⟩, ⟨4217, 4225, 1024, 44, 14, 1, false⟩,
   ⟨4225, 4233, 1024, 44, 14, 1, false⟩, ⟨4233, 4241, 1024, 44, 14, 1, false⟩,
   ⟨4241, 4249, 1024, 44, 14, 1, false⟩, ⟨4249, 4257, 1024, 44, 14, 1, false⟩,
   ⟨4257, 4265, 1024, 44, 14, 1, false⟩, ⟨4265, 4273, 1024, 44, 14, 1, false⟩,
   ⟨4273, 4281, 1024, 44, 14, 1, false⟩, ⟨4281, 4289, 1024, 44, 14, 1, false⟩,
   ⟨4289, 4297, 1024, 44, 14, 1, false⟩, ⟨4297, 4305, 1024, 44, 14, 1, false⟩,
   ⟨4305, 4313, 1024, 44, 14, 1, false⟩, ⟨4313, 4321, 1024, 44, 14, 1, false⟩,
   ⟨4321, 4329, 1024, 44, 14, 1, false⟩, ⟨4329, 4337, 1024, 44, 14, 1, false⟩,
   ⟨4337, 4345, 1024, 44, 14, 1, false⟩, ⟨4345, 4353, 1024, 44, 14, 1, false⟩,
   ⟨4353, 4361, 1024, 44, 14, 1, false⟩, ⟨4361, 4369, 1024, 44, 14, 1, false⟩,
   ⟨4369, 4377, 1024, 44, 14, 1, false⟩, ⟨4377, 4385, 1024, 44, 14, 1, false⟩,
   ⟨4385, 4393, 1024, 44, 14, 1, false⟩, ⟨4393, 4401, 1024, 44, 14, 1, false⟩,
   ⟨4401, 4409, 1024, 44, 14, 1, false⟩, ⟨4409, 4417, 1024, 44, 14, 1, false⟩,
   ⟨4417, 4425, 1024, 44, 14, 1, false⟩, ⟨4425, 4433, 1024, 44, 14, 1, false⟩,
   ⟨4433, 4441, 1024, 44, 14, 1, false⟩, ⟨4441, 4449, 1024, 44, 14, 1, false⟩,
   ⟨4449, 4457, 1024, 44, 14, 1, false⟩, ⟨4457, 4465, 1024, 44, 14, 1, false⟩,
   ⟨4465, 4473, 1024, 44, 14, 1, false⟩, ⟨4473, 4481, 1024, 44, 14, 1, false⟩,
   ⟨4481, 4489, 1024, 44, 14, 1, false⟩, ⟨4489, 4497, 1024, 44, 14, 1, false⟩,
   ⟨4497, 4505, 1024, 44, 14, 1, false⟩, ⟨4505, 4513, 1024, 44, 14, 1, false⟩,
   ⟨4513, 4521, 1024, 44, 14, 1, false⟩, ⟨4521, 4529, 1024, 44, 14, 1, false⟩,
   ⟨4529, 4537, 1024, 44, 14, 1, false⟩, ⟨4537, 4545, 1024, 44, 14, 1, false⟩]
private def m9aab_07bbb_od2_g0_boxes_c2 : List OddFastBox :=
  [⟨4545, 4553, 1024, 44, 14, 1, false⟩, ⟨4553, 4561, 1024, 44, 14, 1, false⟩,
   ⟨4561, 4569, 1024, 44, 14, 1, false⟩, ⟨4569, 4577, 1024, 44, 14, 1, false⟩,
   ⟨4577, 4585, 1024, 44, 14, 1, false⟩, ⟨4585, 4593, 1024, 44, 14, 1, false⟩,
   ⟨4593, 4601, 1024, 44, 13, 1, false⟩, ⟨4601, 4609, 1024, 44, 13, 1, false⟩,
   ⟨4609, 4617, 1024, 44, 13, 1, false⟩, ⟨4617, 4625, 1024, 44, 13, 1, false⟩,
   ⟨4625, 4633, 1024, 44, 13, 1, false⟩, ⟨4633, 4641, 1024, 44, 13, 1, false⟩,
   ⟨4641, 4649, 1024, 44, 13, 1, false⟩, ⟨4649, 4657, 1024, 44, 13, 1, false⟩,
   ⟨4657, 4665, 1024, 44, 13, 1, false⟩, ⟨4665, 4673, 1024, 44, 13, 1, false⟩,
   ⟨4673, 4681, 1024, 44, 13, 1, false⟩, ⟨4681, 4697, 1024, 44, 15, 1, false⟩,
   ⟨4697, 4713, 1024, 44, 15, 1, false⟩, ⟨4713, 4729, 1024, 44, 14, 1, false⟩,
   ⟨4729, 4745, 1024, 44, 14, 1, false⟩, ⟨4745, 4761, 1024, 44, 13, 1, false⟩,
   ⟨4761, 4777, 1024, 44, 13, 1, false⟩, ⟨4777, 4793, 1024, 44, 13, 1, false⟩,
   ⟨4793, 4809, 1024, 44, 13, 1, false⟩, ⟨4809, 4825, 1024, 44, 13, 1, false⟩,
   ⟨4825, 4841, 1024, 44, 13, 1, false⟩, ⟨4841, 4857, 1024, 44, 12, 1, false⟩,
   ⟨4857, 4873, 1024, 44, 12, 1, false⟩, ⟨4873, 4889, 1024, 44, 12, 1, false⟩,
   ⟨4889, 4905, 1024, 44, 12, 1, false⟩, ⟨4905, 4921, 1024, 44, 12, 1, false⟩,
   ⟨4921, 4937, 1024, 44, 12, 1, false⟩, ⟨4937, 4953, 1024, 44, 12, 1, false⟩,
   ⟨4953, 4969, 1024, 44, 12, 1, false⟩, ⟨4969, 4985, 1024, 44, 11, 1, false⟩,
   ⟨4985, 5001, 1024, 44, 11, 1, false⟩, ⟨5001, 5017, 1024, 44, 11, 1, false⟩,
   ⟨5017, 5033, 1024, 44, 11, 1, false⟩, ⟨5033, 5049, 1024, 44, 11, 1, false⟩,
   ⟨5049, 5065, 1024, 44, 11, 1, false⟩, ⟨5065, 5081, 1024, 44, 11, 1, false⟩,
   ⟨5081, 5113, 1024, 44, 14, 1, false⟩, ⟨5113, 5145, 1024, 44, 13, 1, false⟩,
   ⟨5145, 5177, 1024, 43, 13, 1, false⟩, ⟨5177, 5209, 1024, 43, 12, 1, false⟩,
   ⟨5209, 5241, 1024, 43, 12, 1, false⟩, ⟨5241, 5273, 1024, 43, 12, 1, false⟩,
   ⟨5273, 5305, 1024, 43, 12, 1, false⟩, ⟨5305, 5337, 1024, 43, 11, 1, false⟩,
   ⟨5337, 5369, 1024, 43, 11, 1, false⟩, ⟨5369, 5401, 1024, 43, 11, 1, false⟩,
   ⟨5401, 5433, 1024, 43, 11, 1, false⟩, ⟨5433, 5465, 1024, 43, 11, 1, false⟩,
   ⟨5465, 5497, 1024, 43, 11, 1, false⟩, ⟨5497, 5529, 1024, 43, 11, 1, false⟩,
   ⟨5529, 5565, 1024, 43, 11, 1, false⟩]
private def m9aab_07bbb_od2_g0_boxes : List OddFastBox :=
  m9aab_07bbb_od2_g0_boxes_c0 ++ m9aab_07bbb_od2_g0_boxes_c1 ++ m9aab_07bbb_od2_g0_boxes_c2
private theorem m9aab_07bbb_od2_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_pPos m9aab_07bbb_pNeg m9aab_07bbb_pPosCol m9aab_07bbb_pNegCol
      16536 16544 43895 43920 32000 2 48 1 5565 1024
      4065 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_pPos m9aab_07bbb_pNeg m9aab_07bbb_pPosCol m9aab_07bbb_pNegCol
      16536 16544 43895 43920 32000 2 48 1 5565 1024
      3549 1024 (m9aab_07bbb_od2_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_59 <|
  hr
private theorem m9aab_07bbb_od2_g0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_pPos m9aab_07bbb_pNeg m9aab_07bbb_pPosCol m9aab_07bbb_pNegCol
      16536 16544 43895 43920 32000 2 48 1 5565 1024
      4545 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_pPos m9aab_07bbb_pNeg m9aab_07bbb_pPosCol m9aab_07bbb_pNegCol
      16536 16544 43895 43920 32000 2 48 1 5565 1024
      4065 1024 (m9aab_07bbb_od2_g0_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_83 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_84 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_85 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_86 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_87 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_88 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_89 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_90 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_91 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_92 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_93 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_94 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_95 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_96 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_97 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_98 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_99 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_100 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_101 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_102 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_103 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_104 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_105 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_106 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_107 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_108 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_109 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_110 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_111 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_112 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_113 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_114 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_115 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_116 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_117 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_118 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_119 <|
  hr
private theorem m9aab_07bbb_od2_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_pPos m9aab_07bbb_pNeg m9aab_07bbb_pPosCol m9aab_07bbb_pNegCol
      16536 16544 43895 43920 32000 2 48 1 5565 1024
      4545 1024 m9aab_07bbb_od2_g0_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_120 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_121 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_122 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_123 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_124 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_125 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_126 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_127 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_128 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_129 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_130 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_131 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_132 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_133 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_134 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_135 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_136 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_137 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_138 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_139 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_140 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_141 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_142 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_143 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_144 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_145 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_146 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_147 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_148 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_149 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_150 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_151 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_152 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_153 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_154 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_155 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_156 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_157 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_158 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_159 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_160 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_161 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_162 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_163 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_164 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_165 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_166 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_167 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_168 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_169 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_170 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_171 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_172 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_173 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_174 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_175 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od2_g0_176 <|
  checkOddSegFast_nil (by decide)
private theorem m9aab_07bbb_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_pPos m9aab_07bbb_pNeg m9aab_07bbb_pPosCol m9aab_07bbb_pNegCol
      16536 16544 43895 43920 32000 2 48 1 5565 1024
      3549 1024 m9aab_07bbb_od2_g0_boxes = true :=
  m9aab_07bbb_od2_g0_ok_s0 <|
  m9aab_07bbb_od2_g0_ok_s1 <|
  m9aab_07bbb_od2_g0_ok_last

private theorem m9aab_07bbb_od2_g0 :
    OnRect 16536 16544 43895 43920 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aab_07bbb_alpha 48 1 2
        3549 1024 5565 1024) :=
  m9aab_07bbb_gOddSeg 2 3549 1024 (by decide) 5565 1024 (by decide)
    m9aab_07bbb_od2_g0_boxes rfl m9aab_07bbb_od2_g0_ok

private theorem m9aab_07bbb_od3_g0_0 :
    m9aab_07bbb_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_1 :
    m9aab_07bbb_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_2 :
    m9aab_07bbb_odBoxOk 3
      ⟨130, 131, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_3 :
    m9aab_07bbb_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_4 :
    m9aab_07bbb_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_5 :
    m9aab_07bbb_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_6 :
    m9aab_07bbb_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_7 :
    m9aab_07bbb_odBoxOk 3
      ⟨135, 136, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_8 :
    m9aab_07bbb_odBoxOk 3
      ⟨136, 137, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_9 :
    m9aab_07bbb_odBoxOk 3
      ⟨137, 138, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_10 :
    m9aab_07bbb_odBoxOk 3
      ⟨138, 139, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_11 :
    m9aab_07bbb_odBoxOk 3
      ⟨278, 279, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_12 :
    m9aab_07bbb_odBoxOk 3
      ⟨279, 280, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_13 :
    m9aab_07bbb_odBoxOk 3
      ⟨280, 281, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_14 :
    m9aab_07bbb_odBoxOk 3
      ⟨281, 282, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_15 :
    m9aab_07bbb_odBoxOk 3
      ⟨282, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_16 :
    m9aab_07bbb_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_17 :
    m9aab_07bbb_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_18 :
    m9aab_07bbb_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_19 :
    m9aab_07bbb_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_20 :
    m9aab_07bbb_odBoxOk 3
      ⟨287, 288, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_21 :
    m9aab_07bbb_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_22 :
    m9aab_07bbb_odBoxOk 3
      ⟨577, 578, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_23 :
    m9aab_07bbb_odBoxOk 3
      ⟨578, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_24 :
    m9aab_07bbb_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_25 :
    m9aab_07bbb_odBoxOk 3
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_26 :
    m9aab_07bbb_odBoxOk 3
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_27 :
    m9aab_07bbb_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_28 :
    m9aab_07bbb_odBoxOk 3
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_29 :
    m9aab_07bbb_odBoxOk 3
      ⟨584, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_30 :
    m9aab_07bbb_odBoxOk 3
      ⟨585, 586, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_31 :
    m9aab_07bbb_odBoxOk 3
      ⟨586, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_32 :
    m9aab_07bbb_odBoxOk 3
      ⟨587, 588, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_33 :
    m9aab_07bbb_odBoxOk 3
      ⟨588, 589, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_34 :
    m9aab_07bbb_odBoxOk 3
      ⟨589, 590, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_35 :
    m9aab_07bbb_odBoxOk 3
      ⟨590, 591, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_36 :
    m9aab_07bbb_odBoxOk 3
      ⟨591, 592, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_37 :
    m9aab_07bbb_odBoxOk 3
      ⟨592, 593, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_38 :
    m9aab_07bbb_odBoxOk 3
      ⟨593, 594, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_39 :
    m9aab_07bbb_odBoxOk 3
      ⟨594, 595, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_40 :
    m9aab_07bbb_odBoxOk 3
      ⟨595, 597, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_41 :
    m9aab_07bbb_odBoxOk 3
      ⟨597, 599, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_42 :
    m9aab_07bbb_odBoxOk 3
      ⟨599, 601, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_43 :
    m9aab_07bbb_odBoxOk 3
      ⟨601, 603, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_44 :
    m9aab_07bbb_odBoxOk 3
      ⟨603, 605, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_45 :
    m9aab_07bbb_odBoxOk 3
      ⟨605, 607, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_46 :
    m9aab_07bbb_odBoxOk 3
      ⟨607, 609, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_47 :
    m9aab_07bbb_odBoxOk 3
      ⟨609, 611, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_48 :
    m9aab_07bbb_odBoxOk 3
      ⟨611, 613, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_49 :
    m9aab_07bbb_odBoxOk 3
      ⟨613, 615, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_50 :
    m9aab_07bbb_odBoxOk 3
      ⟨615, 617, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_51 :
    m9aab_07bbb_odBoxOk 3
      ⟨617, 619, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_52 :
    m9aab_07bbb_odBoxOk 3
      ⟨619, 621, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_53 :
    m9aab_07bbb_odBoxOk 3
      ⟨621, 623, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_54 :
    m9aab_07bbb_odBoxOk 3
      ⟨623, 625, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_55 :
    m9aab_07bbb_odBoxOk 3
      ⟨625, 627, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_56 :
    m9aab_07bbb_odBoxOk 3
      ⟨627, 629, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_57 :
    m9aab_07bbb_odBoxOk 3
      ⟨629, 631, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_58 :
    m9aab_07bbb_odBoxOk 3
      ⟨631, 633, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_59 :
    m9aab_07bbb_odBoxOk 3
      ⟨633, 635, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_60 :
    m9aab_07bbb_odBoxOk 3
      ⟨635, 637, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_61 :
    m9aab_07bbb_odBoxOk 3
      ⟨637, 639, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_62 :
    m9aab_07bbb_odBoxOk 3
      ⟨639, 641, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_63 :
    m9aab_07bbb_odBoxOk 3
      ⟨641, 643, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_64 :
    m9aab_07bbb_odBoxOk 3
      ⟨643, 645, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_65 :
    m9aab_07bbb_odBoxOk 3
      ⟨645, 647, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_66 :
    m9aab_07bbb_odBoxOk 3
      ⟨647, 649, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_67 :
    m9aab_07bbb_odBoxOk 3
      ⟨649, 651, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_68 :
    m9aab_07bbb_odBoxOk 3
      ⟨651, 653, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_69 :
    m9aab_07bbb_odBoxOk 3
      ⟨653, 655, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_70 :
    m9aab_07bbb_odBoxOk 3
      ⟨655, 657, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_71 :
    m9aab_07bbb_odBoxOk 3
      ⟨657, 659, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_72 :
    m9aab_07bbb_odBoxOk 3
      ⟨659, 661, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_73 :
    m9aab_07bbb_odBoxOk 3
      ⟨661, 663, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_74 :
    m9aab_07bbb_odBoxOk 3
      ⟨663, 665, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_75 :
    m9aab_07bbb_odBoxOk 3
      ⟨665, 667, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_76 :
    m9aab_07bbb_odBoxOk 3
      ⟨667, 669, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_77 :
    m9aab_07bbb_odBoxOk 3
      ⟨669, 671, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_78 :
    m9aab_07bbb_odBoxOk 3
      ⟨671, 673, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_79 :
    m9aab_07bbb_odBoxOk 3
      ⟨673, 675, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_80 :
    m9aab_07bbb_odBoxOk 3
      ⟨675, 677, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_81 :
    m9aab_07bbb_odBoxOk 3
      ⟨677, 681, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_82 :
    m9aab_07bbb_odBoxOk 3
      ⟨681, 685, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_83 :
    m9aab_07bbb_odBoxOk 3
      ⟨685, 689, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_84 :
    m9aab_07bbb_odBoxOk 3
      ⟨689, 693, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_85 :
    m9aab_07bbb_odBoxOk 3
      ⟨1386, 1393, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od3_g0_86 :
    m9aab_07bbb_odBoxOk 3
      ⟨1393, 1400, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private def m9aab_07bbb_od3_g0_boxes_c0 : List OddFastBox :=
  [⟨128, 129, 32, 44, 14, 4, true⟩, ⟨129, 130, 32, 44, 13, 1, true⟩,
   ⟨130, 131, 32, 44, 13, 1, true⟩, ⟨131, 132, 32, 44, 12, 1, true⟩,
   ⟨132, 133, 32, 44, 12, 1, true⟩, ⟨133, 134, 32, 44, 12, 1, true⟩,
   ⟨134, 135, 32, 44, 13, 1, true⟩, ⟨135, 136, 32, 44, 13, 1, true⟩,
   ⟨136, 137, 32, 44, 13, 1, true⟩, ⟨137, 138, 32, 44, 14, 1, true⟩,
   ⟨138, 139, 32, 44, 14, 1, true⟩, ⟨278, 279, 64, 44, 12, 1, true⟩,
   ⟨279, 280, 64, 44, 12, 1, true⟩, ⟨280, 281, 64, 44, 12, 1, true⟩,
   ⟨281, 282, 64, 44, 13, 1, true⟩, ⟨282, 283, 64, 44, 13, 1, true⟩,
   ⟨283, 284, 64, 44, 13, 1, true⟩, ⟨284, 285, 64, 44, 13, 1, true⟩,
   ⟨285, 286, 64, 44, 13, 1, true⟩, ⟨286, 287, 64, 44, 13, 1, true⟩,
   ⟨287, 288, 64, 44, 13, 1, true⟩, ⟨576, 577, 128, 44, 13, 1, false⟩,
   ⟨577, 578, 128, 44, 13, 1, false⟩, ⟨578, 579, 128, 44, 13, 1, false⟩,
   ⟨579, 580, 128, 44, 13, 1, false⟩, ⟨580, 581, 128, 44, 13, 1, false⟩,
   ⟨581, 582, 128, 44, 13, 1, false⟩, ⟨582, 583, 128, 44, 13, 1, false⟩,
   ⟨583, 584, 128, 44, 13, 1, false⟩, ⟨584, 585, 128, 44, 13, 1, false⟩,
   ⟨585, 586, 128, 44, 13, 1, false⟩, ⟨586, 587, 128, 44, 13, 1, false⟩,
   ⟨587, 588, 128, 44, 13, 1, false⟩, ⟨588, 589, 128, 44, 13, 1, false⟩,
   ⟨589, 590, 128, 44, 13, 1, false⟩, ⟨590, 591, 128, 44, 13, 1, false⟩,
   ⟨591, 592, 128, 44, 13, 1, false⟩, ⟨592, 593, 128, 44, 13, 1, false⟩,
   ⟨593, 594, 128, 44, 13, 1, false⟩, ⟨594, 595, 128, 44, 13, 1, false⟩,
   ⟨595, 597, 128, 44, 16, 1, false⟩, ⟨597, 599, 128, 44, 15, 1, false⟩,
   ⟨599, 601, 128, 44, 15, 1, false⟩, ⟨601, 603, 128, 44, 15, 1, false⟩,
   ⟨603, 605, 128, 44, 14, 1, false⟩, ⟨605, 607, 128, 44, 14, 1, false⟩,
   ⟨607, 609, 128, 44, 14, 1, false⟩, ⟨609, 611, 128, 44, 14, 1, false⟩,
   ⟨611, 613, 128, 44, 14, 1, false⟩, ⟨613, 615, 128, 44, 14, 1, false⟩,
   ⟨615, 617, 128, 44, 14, 1, false⟩, ⟨617, 619, 128, 44, 14, 1, false⟩,
   ⟨619, 621, 128, 44, 14, 1, false⟩, ⟨621, 623, 128, 44, 14, 1, false⟩,
   ⟨623, 625, 128, 44, 14, 1, false⟩, ⟨625, 627, 128, 44, 14, 1, false⟩,
   ⟨627, 629, 128, 44, 14, 1, false⟩, ⟨629, 631, 128, 44, 14, 1, false⟩,
   ⟨631, 633, 128, 44, 14, 1, false⟩, ⟨633, 635, 128, 44, 14, 1, false⟩]
private def m9aab_07bbb_od3_g0_boxes_c1 : List OddFastBox :=
  [⟨635, 637, 128, 44, 13, 1, false⟩, ⟨637, 639, 128, 44, 13, 1, false⟩,
   ⟨639, 641, 128, 44, 13, 1, false⟩, ⟨641, 643, 128, 43, 13, 1, false⟩,
   ⟨643, 645, 128, 43, 13, 1, false⟩, ⟨645, 647, 128, 43, 13, 1, false⟩,
   ⟨647, 649, 128, 43, 13, 1, false⟩, ⟨649, 651, 128, 43, 13, 1, false⟩,
   ⟨651, 653, 128, 43, 13, 1, false⟩, ⟨653, 655, 128, 43, 13, 1, false⟩,
   ⟨655, 657, 128, 43, 13, 1, false⟩, ⟨657, 659, 128, 43, 13, 1, false⟩,
   ⟨659, 661, 128, 43, 12, 1, false⟩, ⟨661, 663, 128, 43, 12, 1, false⟩,
   ⟨663, 665, 128, 43, 12, 1, false⟩, ⟨665, 667, 128, 43, 12, 1, false⟩,
   ⟨667, 669, 128, 43, 12, 1, false⟩, ⟨669, 671, 128, 43, 12, 1, false⟩,
   ⟨671, 673, 128, 43, 12, 1, false⟩, ⟨673, 675, 128, 43, 11, 1, false⟩,
   ⟨675, 677, 128, 43, 11, 1, false⟩, ⟨677, 681, 128, 43, 14, 1, false⟩,
   ⟨681, 685, 128, 43, 12, 1, false⟩, ⟨685, 689, 128, 43, 12, 1, false⟩,
   ⟨689, 693, 128, 43, 12, 1, false⟩, ⟨1386, 1393, 256, 43, 11, 1, false⟩,
   ⟨1393, 1400, 256, 43, 11, 1, false⟩]
private def m9aab_07bbb_od3_g0_boxes : List OddFastBox :=
  m9aab_07bbb_od3_g0_boxes_c0 ++ m9aab_07bbb_od3_g0_boxes_c1
private theorem m9aab_07bbb_od3_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_pPos m9aab_07bbb_pNeg m9aab_07bbb_pPosCol m9aab_07bbb_pNegCol
      16536 16544 43895 43920 32000 3 48 1 1400 256
      635 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_pPos m9aab_07bbb_pNeg m9aab_07bbb_pPosCol m9aab_07bbb_pNegCol
      16536 16544 43895 43920 32000 3 48 1 1400 256
      128 32 (m9aab_07bbb_od3_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_59 <|
  hr
private theorem m9aab_07bbb_od3_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_pPos m9aab_07bbb_pNeg m9aab_07bbb_pPosCol m9aab_07bbb_pNegCol
      16536 16544 43895 43920 32000 3 48 1 1400 256
      635 128 m9aab_07bbb_od3_g0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_83 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_84 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_85 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od3_g0_86 <|
  checkOddSegFast_nil (by decide)
private theorem m9aab_07bbb_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_pPos m9aab_07bbb_pNeg m9aab_07bbb_pPosCol m9aab_07bbb_pNegCol
      16536 16544 43895 43920 32000 3 48 1 1400 256
      128 32 m9aab_07bbb_od3_g0_boxes = true :=
  m9aab_07bbb_od3_g0_ok_s0 <|
  m9aab_07bbb_od3_g0_ok_last

private theorem m9aab_07bbb_od3_g0 :
    OnRect 16536 16544 43895 43920 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aab_07bbb_alpha 48 1 3
        128 32 1400 256) :=
  m9aab_07bbb_gOddSeg 3 128 32 (by decide) 1400 256 (by decide)
    m9aab_07bbb_od3_g0_boxes rfl m9aab_07bbb_od3_g0_ok

private theorem m9aab_07bbb_od4_g0_0 :
    m9aab_07bbb_odBoxOk 4
      ⟨6119, 6136, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od4_g0_1 :
    m9aab_07bbb_odBoxOk 4
      ⟨6136, 6153, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od4_g0_2 :
    m9aab_07bbb_odBoxOk 4
      ⟨6153, 6170, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od4_g0_3 :
    m9aab_07bbb_odBoxOk 4
      ⟨6170, 6187, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od4_g0_4 :
    m9aab_07bbb_odBoxOk 4
      ⟨6187, 6204, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od4_g0_5 :
    m9aab_07bbb_odBoxOk 4
      ⟨12408, 12425, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od4_g0_6 :
    m9aab_07bbb_odBoxOk 4
      ⟨12425, 12442, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od4_g0_7 :
    m9aab_07bbb_odBoxOk 4
      ⟨12442, 12459, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od4_g0_8 :
    m9aab_07bbb_odBoxOk 4
      ⟨12459, 12476, 2048, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od4_g0_9 :
    m9aab_07bbb_odBoxOk 4
      ⟨24952, 24969, 4096, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od4_g0_10 :
    m9aab_07bbb_odBoxOk 4
      ⟨24969, 24986, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od4_g0_11 :
    m9aab_07bbb_odBoxOk 4
      ⟨24986, 25003, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od4_g0_12 :
    m9aab_07bbb_odBoxOk 4
      ⟨25003, 25020, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od4_g0_13 :
    m9aab_07bbb_odBoxOk 4
      ⟨25020, 25037, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od4_g0_14 :
    m9aab_07bbb_odBoxOk 4
      ⟨25037, 25054, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od4_g0_15 :
    m9aab_07bbb_odBoxOk 4
      ⟨12527, 12544, 2048, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od4_g0_16 :
    m9aab_07bbb_odBoxOk 4
      ⟨12544, 12561, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od4_g0_17 :
    m9aab_07bbb_odBoxOk 4
      ⟨12561, 12578, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od4_g0_18 :
    m9aab_07bbb_odBoxOk 4
      ⟨12578, 12595, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od4_g0_19 :
    m9aab_07bbb_odBoxOk 4
      ⟨12595, 12629, 2048, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od4_g0_20 :
    m9aab_07bbb_odBoxOk 4
      ⟨12629, 12663, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od4_g0_21 :
    m9aab_07bbb_odBoxOk 4
      ⟨12663, 12697, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od4_g0_22 :
    m9aab_07bbb_odBoxOk 4
      ⟨12697, 12731, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od4_g0_23 :
    m9aab_07bbb_odBoxOk 4
      ⟨12731, 12782, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private def m9aab_07bbb_od4_g0_boxes : List OddFastBox :=
  [⟨6119, 6136, 1024, 43, 11, 1, false⟩, ⟨6136, 6153, 1024, 43, 11, 1, false⟩,
   ⟨6153, 6170, 1024, 42, 11, 1, false⟩, ⟨6170, 6187, 1024, 42, 12, 1, false⟩,
   ⟨6187, 6204, 1024, 42, 13, 1, false⟩, ⟨12408, 12425, 2048, 42, 12, 1, false⟩,
   ⟨12425, 12442, 2048, 42, 13, 1, false⟩, ⟨12442, 12459, 2048, 42, 13, 1, false⟩,
   ⟨12459, 12476, 2048, 42, 14, 1, false⟩, ⟨24952, 24969, 4096, 48, 13, 1, false⟩,
   ⟨24969, 24986, 4096, 48, 14, 1, false⟩, ⟨24986, 25003, 4096, 48, 14, 1, false⟩,
   ⟨25003, 25020, 4096, 48, 14, 1, false⟩, ⟨25020, 25037, 4096, 48, 14, 1, false⟩,
   ⟨25037, 25054, 4096, 48, 14, 1, false⟩, ⟨12527, 12544, 2048, 42, 16, 1, false⟩,
   ⟨12544, 12561, 2048, 42, 13, 1, false⟩, ⟨12561, 12578, 2048, 42, 13, 1, false⟩,
   ⟨12578, 12595, 2048, 42, 12, 1, false⟩, ⟨12595, 12629, 2048, 42, 14, 1, false⟩,
   ⟨12629, 12663, 2048, 42, 12, 1, false⟩, ⟨12663, 12697, 2048, 42, 11, 1, false⟩,
   ⟨12697, 12731, 2048, 42, 11, 1, false⟩, ⟨12731, 12782, 2048, 42, 11, 1, false⟩]
private theorem m9aab_07bbb_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_pPos m9aab_07bbb_pNeg m9aab_07bbb_pPosCol m9aab_07bbb_pNegCol
      16536 16544 43895 43920 32000 4 48 1 12782 2048 6119 1024 m9aab_07bbb_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od4_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od4_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od4_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od4_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od4_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od4_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od4_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od4_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od4_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od4_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od4_g0_23 <|
  checkOddSegFast_nil (by decide)

private theorem m9aab_07bbb_od4_g0 :
    OnRect 16536 16544 43895 43920 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aab_07bbb_alpha 48 1 4
        6119 1024 12782 2048) :=
  m9aab_07bbb_gOddSeg 4 6119 1024 (by decide) 12782 2048 (by decide)
    m9aab_07bbb_od4_g0_boxes rfl m9aab_07bbb_od4_g0_ok

private theorem m9aab_07bbb_od5_g0_0 :
    m9aab_07bbb_odBoxOk 5
      ⟨6403, 6435, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_1 :
    m9aab_07bbb_odBoxOk 5
      ⟨6435, 6451, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_2 :
    m9aab_07bbb_odBoxOk 5
      ⟨6451, 6467, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_3 :
    m9aab_07bbb_odBoxOk 5
      ⟨6467, 6483, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_4 :
    m9aab_07bbb_odBoxOk 5
      ⟨6483, 6499, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_5 :
    m9aab_07bbb_odBoxOk 5
      ⟨6499, 6515, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_6 :
    m9aab_07bbb_odBoxOk 5
      ⟨6515, 6531, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_7 :
    m9aab_07bbb_odBoxOk 5
      ⟨6531, 6547, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_8 :
    m9aab_07bbb_odBoxOk 5
      ⟨6547, 6563, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_9 :
    m9aab_07bbb_odBoxOk 5
      ⟨6563, 6579, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_10 :
    m9aab_07bbb_odBoxOk 5
      ⟨6579, 6595, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_11 :
    m9aab_07bbb_odBoxOk 5
      ⟨6595, 6611, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_12 :
    m9aab_07bbb_odBoxOk 5
      ⟨6611, 6627, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_13 :
    m9aab_07bbb_odBoxOk 5
      ⟨6627, 6643, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_14 :
    m9aab_07bbb_odBoxOk 5
      ⟨6643, 6659, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_15 :
    m9aab_07bbb_odBoxOk 5
      ⟨6659, 6675, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_16 :
    m9aab_07bbb_odBoxOk 5
      ⟨6675, 6691, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_17 :
    m9aab_07bbb_odBoxOk 5
      ⟨6691, 6707, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_18 :
    m9aab_07bbb_odBoxOk 5
      ⟨6707, 6723, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_19 :
    m9aab_07bbb_odBoxOk 5
      ⟨6723, 6739, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_20 :
    m9aab_07bbb_odBoxOk 5
      ⟨6739, 6755, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_21 :
    m9aab_07bbb_odBoxOk 5
      ⟨6755, 6771, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_22 :
    m9aab_07bbb_odBoxOk 5
      ⟨6771, 6803, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_23 :
    m9aab_07bbb_odBoxOk 5
      ⟨6803, 6835, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_24 :
    m9aab_07bbb_odBoxOk 5
      ⟨6835, 6867, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_25 :
    m9aab_07bbb_odBoxOk 5
      ⟨6867, 6899, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_26 :
    m9aab_07bbb_odBoxOk 5
      ⟨6899, 6931, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_27 :
    m9aab_07bbb_odBoxOk 5
      ⟨6931, 6947, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_28 :
    m9aab_07bbb_odBoxOk 5
      ⟨6947, 6963, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_29 :
    m9aab_07bbb_odBoxOk 5
      ⟨6963, 6979, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_30 :
    m9aab_07bbb_odBoxOk 5
      ⟨6979, 6995, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_31 :
    m9aab_07bbb_odBoxOk 5
      ⟨6995, 7011, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_32 :
    m9aab_07bbb_odBoxOk 5
      ⟨7011, 7027, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_33 :
    m9aab_07bbb_odBoxOk 5
      ⟨7027, 7043, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_34 :
    m9aab_07bbb_odBoxOk 5
      ⟨7043, 7059, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_35 :
    m9aab_07bbb_odBoxOk 5
      ⟨7059, 7075, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_36 :
    m9aab_07bbb_odBoxOk 5
      ⟨7075, 7091, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_37 :
    m9aab_07bbb_odBoxOk 5
      ⟨7091, 7107, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_38 :
    m9aab_07bbb_odBoxOk 5
      ⟨7107, 7123, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_39 :
    m9aab_07bbb_odBoxOk 5
      ⟨7123, 7139, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_40 :
    m9aab_07bbb_odBoxOk 5
      ⟨7139, 7155, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_41 :
    m9aab_07bbb_odBoxOk 5
      ⟨7155, 7163, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_42 :
    m9aab_07bbb_odBoxOk 5
      ⟨7163, 7171, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_43 :
    m9aab_07bbb_odBoxOk 5
      ⟨7171, 7179, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_44 :
    m9aab_07bbb_odBoxOk 5
      ⟨7179, 7187, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_45 :
    m9aab_07bbb_odBoxOk 5
      ⟨7187, 7195, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_46 :
    m9aab_07bbb_odBoxOk 5
      ⟨7195, 7203, 1024, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_47 :
    m9aab_07bbb_odBoxOk 5
      ⟨7203, 7207, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_48 :
    m9aab_07bbb_odBoxOk 5
      ⟨7207, 7211, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_49 :
    m9aab_07bbb_odBoxOk 5
      ⟨7211, 7215, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_50 :
    m9aab_07bbb_odBoxOk 5
      ⟨7215, 7219, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_51 :
    m9aab_07bbb_odBoxOk 5
      ⟨7219, 7223, 1024, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_52 :
    m9aab_07bbb_odBoxOk 5
      ⟨7223, 7227, 1024, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_53 :
    m9aab_07bbb_odBoxOk 5
      ⟨7227, 7231, 1024, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_54 :
    m9aab_07bbb_odBoxOk 5
      ⟨7231, 7235, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_55 :
    m9aab_07bbb_odBoxOk 5
      ⟨7235, 7239, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_56 :
    m9aab_07bbb_odBoxOk 5
      ⟨7239, 7243, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_57 :
    m9aab_07bbb_odBoxOk 5
      ⟨7243, 7251, 1024, 41, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_58 :
    m9aab_07bbb_odBoxOk 5
      ⟨7251, 7259, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_59 :
    m9aab_07bbb_odBoxOk 5
      ⟨7259, 7267, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_60 :
    m9aab_07bbb_odBoxOk 5
      ⟨7267, 7275, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_61 :
    m9aab_07bbb_odBoxOk 5
      ⟨7275, 7283, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_62 :
    m9aab_07bbb_odBoxOk 5
      ⟨7283, 7291, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_63 :
    m9aab_07bbb_odBoxOk 5
      ⟨7291, 7307, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_64 :
    m9aab_07bbb_odBoxOk 5
      ⟨7307, 7323, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_65 :
    m9aab_07bbb_odBoxOk 5
      ⟨7323, 7339, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_66 :
    m9aab_07bbb_odBoxOk 5
      ⟨7339, 7355, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_67 :
    m9aab_07bbb_odBoxOk 5
      ⟨7355, 7371, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_68 :
    m9aab_07bbb_odBoxOk 5
      ⟨7371, 7387, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od5_g0_69 :
    m9aab_07bbb_odBoxOk 5
      ⟨7387, 7411, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private def m9aab_07bbb_od5_g0_boxes : List OddFastBox :=
  [⟨6403, 6435, 1024, 42, 14, 1, true⟩, ⟨6435, 6451, 1024, 42, 12, 1, true⟩,
   ⟨6451, 6467, 1024, 42, 12, 1, true⟩, ⟨6467, 6483, 1024, 42, 12, 1, true⟩,
   ⟨6483, 6499, 1024, 42, 12, 1, true⟩, ⟨6499, 6515, 1024, 42, 12, 1, true⟩,
   ⟨6515, 6531, 1024, 42, 12, 1, true⟩, ⟨6531, 6547, 1024, 42, 12, 1, true⟩,
   ⟨6547, 6563, 1024, 42, 12, 1, true⟩, ⟨6563, 6579, 1024, 42, 12, 1, true⟩,
   ⟨6579, 6595, 1024, 42, 12, 1, true⟩, ⟨6595, 6611, 1024, 42, 12, 1, true⟩,
   ⟨6611, 6627, 1024, 42, 12, 1, true⟩, ⟨6627, 6643, 1024, 42, 11, 1, true⟩,
   ⟨6643, 6659, 1024, 42, 11, 1, true⟩, ⟨6659, 6675, 1024, 42, 12, 1, false⟩,
   ⟨6675, 6691, 1024, 42, 11, 1, false⟩, ⟨6691, 6707, 1024, 42, 11, 1, false⟩,
   ⟨6707, 6723, 1024, 42, 11, 1, false⟩, ⟨6723, 6739, 1024, 42, 11, 1, false⟩,
   ⟨6739, 6755, 1024, 42, 11, 1, false⟩, ⟨6755, 6771, 1024, 42, 11, 1, false⟩,
   ⟨6771, 6803, 1024, 42, 14, 1, false⟩, ⟨6803, 6835, 1024, 42, 13, 1, false⟩,
   ⟨6835, 6867, 1024, 42, 13, 1, false⟩, ⟨6867, 6899, 1024, 42, 13, 1, false⟩,
   ⟨6899, 6931, 1024, 42, 14, 1, false⟩, ⟨6931, 6947, 1024, 42, 11, 1, false⟩,
   ⟨6947, 6963, 1024, 42, 11, 1, false⟩, ⟨6963, 6979, 1024, 42, 11, 1, false⟩,
   ⟨6979, 6995, 1024, 42, 11, 1, false⟩, ⟨6995, 7011, 1024, 42, 11, 1, false⟩,
   ⟨7011, 7027, 1024, 42, 11, 1, false⟩, ⟨7027, 7043, 1024, 42, 11, 1, false⟩,
   ⟨7043, 7059, 1024, 42, 11, 1, false⟩, ⟨7059, 7075, 1024, 42, 12, 1, false⟩,
   ⟨7075, 7091, 1024, 42, 12, 1, false⟩, ⟨7091, 7107, 1024, 42, 12, 1, false⟩,
   ⟨7107, 7123, 1024, 42, 12, 1, false⟩, ⟨7123, 7139, 1024, 42, 13, 1, false⟩,
   ⟨7139, 7155, 1024, 42, 15, 1, false⟩, ⟨7155, 7163, 1024, 42, 12, 1, false⟩,
   ⟨7163, 7171, 1024, 42, 12, 1, false⟩, ⟨7171, 7179, 1024, 41, 13, 1, false⟩,
   ⟨7179, 7187, 1024, 41, 13, 1, false⟩, ⟨7187, 7195, 1024, 41, 14, 1, false⟩,
   ⟨7195, 7203, 1024, 41, 15, 1, false⟩, ⟨7203, 7207, 1024, 47, 14, 1, false⟩,
   ⟨7207, 7211, 1024, 47, 14, 1, false⟩, ⟨7211, 7215, 1024, 47, 14, 1, false⟩,
   ⟨7215, 7219, 1024, 47, 14, 1, false⟩, ⟨7219, 7223, 1024, 47, 15, 1, false⟩,
   ⟨7223, 7227, 1024, 47, 15, 1, false⟩, ⟨7227, 7231, 1024, 47, 15, 1, false⟩,
   ⟨7231, 7235, 1024, 47, 14, 1, false⟩, ⟨7235, 7239, 1024, 47, 14, 1, false⟩,
   ⟨7239, 7243, 1024, 47, 14, 1, false⟩, ⟨7243, 7251, 1024, 41, 17, 1, false⟩,
   ⟨7251, 7259, 1024, 41, 14, 1, false⟩, ⟨7259, 7267, 1024, 41, 13, 1, false⟩,
   ⟨7267, 7275, 1024, 41, 13, 1, false⟩, ⟨7275, 7283, 1024, 41, 12, 1, false⟩,
   ⟨7283, 7291, 1024, 41, 12, 1, false⟩, ⟨7291, 7307, 1024, 41, 14, 1, false⟩,
   ⟨7307, 7323, 1024, 41, 12, 1, false⟩, ⟨7323, 7339, 1024, 41, 12, 1, false⟩,
   ⟨7339, 7355, 1024, 41, 11, 1, false⟩, ⟨7355, 7371, 1024, 41, 11, 1, false⟩,
   ⟨7371, 7387, 1024, 41, 11, 1, false⟩, ⟨7387, 7411, 1024, 41, 11, 1, false⟩]
private theorem m9aab_07bbb_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_pPos m9aab_07bbb_pNeg m9aab_07bbb_pPosCol m9aab_07bbb_pNegCol
      16536 16544 43895 43920 32000 5 48 1 7411 1024 6403 1024 m9aab_07bbb_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od5_g0_69 <|
  checkOddSegFast_nil (by decide)

private theorem m9aab_07bbb_od5_g0 :
    OnRect 16536 16544 43895 43920 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aab_07bbb_alpha 48 1 5
        6403 1024 7411 1024) :=
  m9aab_07bbb_gOddSeg 5 6403 1024 (by decide) 7411 1024 (by decide)
    m9aab_07bbb_od5_g0_boxes rfl m9aab_07bbb_od5_g0_ok

private theorem m9aab_07bbb_od6_g0_0 :
    m9aab_07bbb_odBoxOk 6
      ⟨7789, 7801, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_g0_1 :
    m9aab_07bbb_odBoxOk 6
      ⟨7801, 7813, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_g0_2 :
    m9aab_07bbb_odBoxOk 6
      ⟨7813, 7825, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_g0_3 :
    m9aab_07bbb_odBoxOk 6
      ⟨7825, 7837, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_g0_4 :
    m9aab_07bbb_odBoxOk 6
      ⟨7837, 7849, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_g0_5 :
    m9aab_07bbb_odBoxOk 6
      ⟨7849, 7855, 1024, 47, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_g0_6 :
    m9aab_07bbb_odBoxOk 6
      ⟨7855, 7861, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_g0_7 :
    m9aab_07bbb_odBoxOk 6
      ⟨7861, 7867, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_g0_8 :
    m9aab_07bbb_odBoxOk 6
      ⟨7867, 7873, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_g0_9 :
    m9aab_07bbb_odBoxOk 6
      ⟨7873, 7879, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_g0_10 :
    m9aab_07bbb_odBoxOk 6
      ⟨7879, 7885, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_g0_11 :
    m9aab_07bbb_odBoxOk 6
      ⟨7885, 7891, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_g0_12 :
    m9aab_07bbb_odBoxOk 6
      ⟨7891, 7897, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_g0_13 :
    m9aab_07bbb_odBoxOk 6
      ⟨7897, 7903, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_g0_14 :
    m9aab_07bbb_odBoxOk 6
      ⟨7903, 7909, 1024, 47, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_g0_15 :
    m9aab_07bbb_odBoxOk 6
      ⟨7909, 7921, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_g0_16 :
    m9aab_07bbb_odBoxOk 6
      ⟨7921, 7933, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_g0_17 :
    m9aab_07bbb_odBoxOk 6
      ⟨7933, 7945, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_g0_18 :
    m9aab_07bbb_odBoxOk 6
      ⟨7945, 7957, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_g0_19 :
    m9aab_07bbb_odBoxOk 6
      ⟨7957, 7969, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od6_g0_20 :
    m9aab_07bbb_odBoxOk 6
      ⟨7969, 7981, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private def m9aab_07bbb_od6_g0_boxes : List OddFastBox :=
  [⟨7789, 7801, 1024, 41, 11, 1, false⟩, ⟨7801, 7813, 1024, 41, 11, 1, false⟩,
   ⟨7813, 7825, 1024, 41, 11, 1, false⟩, ⟨7825, 7837, 1024, 41, 12, 1, false⟩,
   ⟨7837, 7849, 1024, 41, 13, 1, false⟩, ⟨7849, 7855, 1024, 47, 12, 1, false⟩,
   ⟨7855, 7861, 1024, 47, 13, 1, false⟩, ⟨7861, 7867, 1024, 47, 13, 1, false⟩,
   ⟨7867, 7873, 1024, 47, 14, 1, false⟩, ⟨7873, 7879, 1024, 47, 14, 1, false⟩,
   ⟨7879, 7885, 1024, 47, 14, 1, false⟩, ⟨7885, 7891, 1024, 47, 14, 1, false⟩,
   ⟨7891, 7897, 1024, 47, 13, 1, false⟩, ⟨7897, 7903, 1024, 47, 13, 1, false⟩,
   ⟨7903, 7909, 1024, 47, 12, 1, false⟩, ⟨7909, 7921, 1024, 41, 13, 1, false⟩,
   ⟨7921, 7933, 1024, 41, 12, 1, false⟩, ⟨7933, 7945, 1024, 41, 11, 1, false⟩,
   ⟨7945, 7957, 1024, 41, 11, 1, false⟩, ⟨7957, 7969, 1024, 41, 11, 1, false⟩,
   ⟨7969, 7981, 1024, 41, 10, 1, false⟩]
private theorem m9aab_07bbb_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_pPos m9aab_07bbb_pNeg m9aab_07bbb_pPosCol m9aab_07bbb_pNegCol
      16536 16544 43895 43920 32000 6 48 1 7981 1024 7789 1024 m9aab_07bbb_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od6_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od6_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od6_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od6_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od6_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od6_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od6_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od6_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od6_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od6_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od6_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od6_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od6_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od6_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od6_g0_20 <|
  checkOddSegFast_nil (by decide)

private theorem m9aab_07bbb_od6_g0 :
    OnRect 16536 16544 43895 43920 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aab_07bbb_alpha 48 1 6
        7789 1024 7981 1024) :=
  m9aab_07bbb_gOddSeg 6 7789 1024 (by decide) 7981 1024 (by decide)
    m9aab_07bbb_od6_g0_boxes rfl m9aab_07bbb_od6_g0_ok

private theorem m9aab_07bbb_od7_g0_0 :
    m9aab_07bbb_odBoxOk 7
      ⟨8981, 9001, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_g0_1 :
    m9aab_07bbb_odBoxOk 7
      ⟨9001, 9011, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_g0_2 :
    m9aab_07bbb_odBoxOk 7
      ⟨9011, 9021, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_g0_3 :
    m9aab_07bbb_odBoxOk 7
      ⟨9021, 9031, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_g0_4 :
    m9aab_07bbb_odBoxOk 7
      ⟨9031, 9041, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_g0_5 :
    m9aab_07bbb_odBoxOk 7
      ⟨9041, 9051, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_g0_6 :
    m9aab_07bbb_odBoxOk 7
      ⟨9051, 9061, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_g0_7 :
    m9aab_07bbb_odBoxOk 7
      ⟨9061, 9071, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_g0_8 :
    m9aab_07bbb_odBoxOk 7
      ⟨9071, 9081, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_g0_9 :
    m9aab_07bbb_odBoxOk 7
      ⟨9081, 9091, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_g0_10 :
    m9aab_07bbb_odBoxOk 7
      ⟨9091, 9101, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_g0_11 :
    m9aab_07bbb_odBoxOk 7
      ⟨9101, 9121, 1024, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od7_g0_12 :
    m9aab_07bbb_odBoxOk 7
      ⟨9121, 9141, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private def m9aab_07bbb_od7_g0_boxes : List OddFastBox :=
  [⟨8981, 9001, 1024, 40, 12, 1, false⟩, ⟨9001, 9011, 1024, 40, 11, 1, false⟩,
   ⟨9011, 9021, 1024, 40, 11, 1, false⟩, ⟨9021, 9031, 1024, 40, 12, 1, false⟩,
   ⟨9031, 9041, 1024, 40, 12, 1, false⟩, ⟨9041, 9051, 1024, 40, 12, 1, false⟩,
   ⟨9051, 9061, 1024, 40, 12, 1, false⟩, ⟨9061, 9071, 1024, 40, 12, 1, false⟩,
   ⟨9071, 9081, 1024, 40, 12, 1, false⟩, ⟨9081, 9091, 1024, 40, 12, 1, false⟩,
   ⟨9091, 9101, 1024, 40, 11, 1, false⟩, ⟨9101, 9121, 1024, 40, 13, 1, false⟩,
   ⟨9121, 9141, 1024, 40, 11, 1, false⟩]
private theorem m9aab_07bbb_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_pPos m9aab_07bbb_pNeg m9aab_07bbb_pPosCol m9aab_07bbb_pNegCol
      16536 16544 43895 43920 32000 7 48 1 9141 1024 8981 1024 m9aab_07bbb_od7_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od7_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od7_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od7_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od7_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od7_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od7_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od7_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od7_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od7_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od7_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od7_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od7_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od7_g0_12 <|
  checkOddSegFast_nil (by decide)

private theorem m9aab_07bbb_od7_g0 :
    OnRect 16536 16544 43895 43920 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aab_07bbb_alpha 48 1 7
        8981 1024 9141 1024) :=
  m9aab_07bbb_gOddSeg 7 8981 1024 (by decide) 9141 1024 (by decide)
    m9aab_07bbb_od7_g0_boxes rfl m9aab_07bbb_od7_g0_ok

private theorem m9aab_07bbb_od8_g0_0 :
    m9aab_07bbb_odBoxOk 8
      ⟨10383, 10397, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od8_g0_1 :
    m9aab_07bbb_odBoxOk 8
      ⟨10397, 10411, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od8_g0_2 :
    m9aab_07bbb_odBoxOk 8
      ⟨10411, 10425, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od8_g0_3 :
    m9aab_07bbb_odBoxOk 8
      ⟨10425, 10439, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od8_g0_4 :
    m9aab_07bbb_odBoxOk 8
      ⟨10439, 10453, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od8_g0_5 :
    m9aab_07bbb_odBoxOk 8
      ⟨10453, 10467, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od8_g0_6 :
    m9aab_07bbb_odBoxOk 8
      ⟨10467, 10481, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07bbb_od8_g0_7 :
    m9aab_07bbb_odBoxOk 8
      ⟨10481, 10495, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private def m9aab_07bbb_od8_g0_boxes : List OddFastBox :=
  [⟨10383, 10397, 1024, 38, 9, 1, false⟩, ⟨10397, 10411, 1024, 38, 10, 1, false⟩,
   ⟨10411, 10425, 1024, 38, 10, 1, false⟩, ⟨10425, 10439, 1024, 38, 10, 1, false⟩,
   ⟨10439, 10453, 1024, 38, 10, 1, false⟩, ⟨10453, 10467, 1024, 38, 10, 1, false⟩,
   ⟨10467, 10481, 1024, 38, 10, 1, false⟩, ⟨10481, 10495, 1024, 38, 9, 1, false⟩]
private theorem m9aab_07bbb_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07bbb_pPos m9aab_07bbb_pNeg m9aab_07bbb_pPosCol m9aab_07bbb_pNegCol
      16536 16544 43895 43920 32000 8 48 1 10495 1024 10383 1024 m9aab_07bbb_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od8_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od8_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od8_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od8_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od8_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od8_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07bbb_od8_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9aab_07bbb_od8_g0 :
    OnRect 16536 16544 43895 43920 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aab_07bbb_alpha 48 1 8
        10383 1024 10495 1024) :=
  m9aab_07bbb_gOddSeg 8 10383 1024 (by decide) 10495 1024 (by decide)
    m9aab_07bbb_od8_g0_boxes rfl m9aab_07bbb_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
