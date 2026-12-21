/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAB07aaCore

/-!
# Tile-level gap boxes for `m9aab_07aa` (windows the parent `pcp029` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m9aab_07aa_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m9aab_07aa_m11 m9aab_07aa_m12 m9aab_07aa_m22
      m9aab_07aa_m11Col m9aab_07aa_m12Col m9aab_07aa_m22Col
      m9aab_07aa_hsI m9aab_07aa_hσI m9aab_07aa_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 16512 16528 43870 43895 32000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aab_07aa_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9aab_07aa_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m9aab_07aa_m11 m9aab_07aa_m12 m9aab_07aa_m22
    m9aab_07aa_m11Col m9aab_07aa_m12Col m9aab_07aa_m22Col
    (by decide) (by decide) (by decide) m9aab_07aa_mat_ok
    m9aab_07aa_m11Col_ok m9aab_07aa_m12Col_ok m9aab_07aa_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m9aab_07aa_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m9aab_07aa_pPos m9aab_07aa_pNeg
      m9aab_07aa_pPosCol m9aab_07aa_pNegCol
      16512 16528 43870 43895 32000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 16512 16528 43870 43895 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aab_07aa_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m9aab_07aa_δ0I.Mem s35_scale
      (((43870 + 43895 - (16512 + 16528) : ℤ) : ℝ) / ((2 * 32000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m9aab_07aa_hδI.Mem s35_scale
      (((43895 - 43870 + (16528 - 16512) : ℤ) : ℝ) / ((2 * 32000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9aab_07aa_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9aab_07aa_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m9aab_07aa_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m9aab_07aa_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9aab_07aa_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m9aab_07aa_psi_ok
    m9aab_07aa_pPosCol_ok m9aab_07aa_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m9aab_07aa_ev0_g0_0 :
    m9aab_07aa_evBoxOk 0
      ⟨192, 193, 64, 23, 8, 1⟩ = true := by
  decide +kernel
private def m9aab_07aa_ev0_g0_boxes : List EvenFastBox :=
  [⟨192, 193, 64, 23, 8, 1⟩]
private theorem m9aab_07aa_ev0_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9aab_07aa_m11 m9aab_07aa_m12 m9aab_07aa_m22
      m9aab_07aa_m11Col m9aab_07aa_m12Col m9aab_07aa_m22Col
      m9aab_07aa_hsI m9aab_07aa_hσI m9aab_07aa_heI
      0 48 1 193 64 192 64 m9aab_07aa_ev0_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07aa_ev0_g0_0 <|
  checkEvenSegFast_nil (by decide)

private theorem m9aab_07aa_ev0_g0 :
    OnRect 16512 16528 43870 43895 32000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aab_07aa_alpha 48 1 0
        192 64 193 64) :=
  m9aab_07aa_gEvenSeg 0 192 64 (by decide) 193 64 (by decide)
    m9aab_07aa_ev0_g0_boxes rfl m9aab_07aa_ev0_g0_ok

private theorem m9aab_07aa_ev2_g0_0 :
    m9aab_07aa_evBoxOk 2
      ⟨384, 385, 128, 23, 8, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_ev2_g0_1 :
    m9aab_07aa_evBoxOk 2
      ⟨385, 386, 128, 23, 8, 1⟩ = true := by
  decide +kernel
private def m9aab_07aa_ev2_g0_boxes : List EvenFastBox :=
  [⟨384, 385, 128, 23, 8, 1⟩, ⟨385, 386, 128, 23, 8, 1⟩]
private theorem m9aab_07aa_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9aab_07aa_m11 m9aab_07aa_m12 m9aab_07aa_m22
      m9aab_07aa_m11Col m9aab_07aa_m12Col m9aab_07aa_m22Col
      m9aab_07aa_hsI m9aab_07aa_hσI m9aab_07aa_heI
      2 48 1 386 128 384 128 m9aab_07aa_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07aa_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07aa_ev2_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem m9aab_07aa_ev2_g0 :
    OnRect 16512 16528 43870 43895 32000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aab_07aa_alpha 48 1 2
        384 128 386 128) :=
  m9aab_07aa_gEvenSeg 2 384 128 (by decide) 386 128 (by decide)
    m9aab_07aa_ev2_g0_boxes rfl m9aab_07aa_ev2_g0_ok

private theorem m9aab_07aa_ev2_g1_0 :
    m9aab_07aa_evBoxOk 2
      ⟨5643, 5651, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_ev2_g1_1 :
    m9aab_07aa_evBoxOk 2
      ⟨5651, 5659, 1024, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_ev2_g1_2 :
    m9aab_07aa_evBoxOk 2
      ⟨5659, 5667, 1024, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_ev2_g1_3 :
    m9aab_07aa_evBoxOk 2
      ⟨5667, 5671, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_ev2_g1_4 :
    m9aab_07aa_evBoxOk 2
      ⟨5671, 5675, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_ev2_g1_5 :
    m9aab_07aa_evBoxOk 2
      ⟨5675, 5679, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_ev2_g1_6 :
    m9aab_07aa_evBoxOk 2
      ⟨5679, 5683, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_ev2_g1_7 :
    m9aab_07aa_evBoxOk 2
      ⟨5683, 5687, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_ev2_g1_8 :
    m9aab_07aa_evBoxOk 2
      ⟨5687, 5691, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_ev2_g1_9 :
    m9aab_07aa_evBoxOk 2
      ⟨5691, 5695, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_ev2_g1_10 :
    m9aab_07aa_evBoxOk 2
      ⟨5695, 5699, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_ev2_g1_11 :
    m9aab_07aa_evBoxOk 2
      ⟨5699, 5703, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_ev2_g1_12 :
    m9aab_07aa_evBoxOk 2
      ⟨5703, 5707, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_ev2_g1_13 :
    m9aab_07aa_evBoxOk 2
      ⟨5707, 5711, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_ev2_g1_14 :
    m9aab_07aa_evBoxOk 2
      ⟨5711, 5715, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_ev2_g1_15 :
    m9aab_07aa_evBoxOk 2
      ⟨5715, 5719, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_ev2_g1_16 :
    m9aab_07aa_evBoxOk 2
      ⟨5719, 5723, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_ev2_g1_17 :
    m9aab_07aa_evBoxOk 2
      ⟨5723, 5727, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_ev2_g1_18 :
    m9aab_07aa_evBoxOk 2
      ⟨5727, 5731, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_ev2_g1_19 :
    m9aab_07aa_evBoxOk 2
      ⟨5731, 5735, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_ev2_g1_20 :
    m9aab_07aa_evBoxOk 2
      ⟨5735, 5743, 1024, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_ev2_g1_21 :
    m9aab_07aa_evBoxOk 2
      ⟨5743, 5751, 1024, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_ev2_g1_22 :
    m9aab_07aa_evBoxOk 2
      ⟨5751, 5759, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_ev2_g1_23 :
    m9aab_07aa_evBoxOk 2
      ⟨5759, 5765, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_ev2_g1_24 :
    m9aab_07aa_evBoxOk 2
      ⟨5765, 5771, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private def m9aab_07aa_ev2_g1_boxes : List EvenFastBox :=
  [⟨5643, 5651, 1024, 22, 7, 1⟩, ⟨5651, 5659, 1024, 22, 8, 1⟩, ⟨5659, 5667, 1024, 22, 8, 1⟩,
   ⟨5667, 5671, 1024, 26, 7, 1⟩, ⟨5671, 5675, 1024, 26, 7, 1⟩, ⟨5675, 5679, 1024, 26, 7, 1⟩,
   ⟨5679, 5683, 1024, 26, 7, 1⟩, ⟨5683, 5687, 1024, 26, 7, 1⟩, ⟨5687, 5691, 1024, 26, 7, 1⟩,
   ⟨5691, 5695, 1024, 26, 7, 1⟩, ⟨5695, 5699, 1024, 26, 7, 1⟩, ⟨5699, 5703, 1024, 26, 7, 1⟩,
   ⟨5703, 5707, 1024, 26, 7, 1⟩, ⟨5707, 5711, 1024, 26, 7, 1⟩, ⟨5711, 5715, 1024, 26, 7, 1⟩,
   ⟨5715, 5719, 1024, 26, 7, 1⟩, ⟨5719, 5723, 1024, 26, 7, 1⟩, ⟨5723, 5727, 1024, 26, 7, 1⟩,
   ⟨5727, 5731, 1024, 26, 7, 1⟩, ⟨5731, 5735, 1024, 26, 7, 1⟩, ⟨5735, 5743, 1024, 22, 8, 1⟩,
   ⟨5743, 5751, 1024, 22, 8, 1⟩, ⟨5751, 5759, 1024, 22, 7, 1⟩, ⟨5759, 5765, 1024, 26, 7, 1⟩,
   ⟨5765, 5771, 1024, 26, 7, 1⟩]
private theorem m9aab_07aa_ev2_g1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9aab_07aa_m11 m9aab_07aa_m12 m9aab_07aa_m22
      m9aab_07aa_m11Col m9aab_07aa_m12Col m9aab_07aa_m22Col
      m9aab_07aa_hsI m9aab_07aa_hσI m9aab_07aa_heI
      2 48 1 5771 1024 5643 1024 m9aab_07aa_ev2_g1_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07aa_ev2_g1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07aa_ev2_g1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07aa_ev2_g1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07aa_ev2_g1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07aa_ev2_g1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07aa_ev2_g1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07aa_ev2_g1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07aa_ev2_g1_7 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07aa_ev2_g1_8 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07aa_ev2_g1_9 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07aa_ev2_g1_10 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07aa_ev2_g1_11 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07aa_ev2_g1_12 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07aa_ev2_g1_13 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07aa_ev2_g1_14 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07aa_ev2_g1_15 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07aa_ev2_g1_16 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07aa_ev2_g1_17 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07aa_ev2_g1_18 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07aa_ev2_g1_19 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07aa_ev2_g1_20 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07aa_ev2_g1_21 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07aa_ev2_g1_22 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07aa_ev2_g1_23 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07aa_ev2_g1_24 <|
  checkEvenSegFast_nil (by decide)

private theorem m9aab_07aa_ev2_g1 :
    OnRect 16512 16528 43870 43895 32000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aab_07aa_alpha 48 1 2
        5643 1024 5771 1024) :=
  m9aab_07aa_gEvenSeg 2 5643 1024 (by decide) 5771 1024 (by decide)
    m9aab_07aa_ev2_g1_boxes rfl m9aab_07aa_ev2_g1_ok

private theorem m9aab_07aa_ev4_g0_0 :
    m9aab_07aa_evBoxOk 4
      ⟨640, 641, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_ev4_g0_1 :
    m9aab_07aa_evBoxOk 4
      ⟨641, 642, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private def m9aab_07aa_ev4_g0_boxes : List EvenFastBox :=
  [⟨640, 641, 128, 22, 7, 1⟩, ⟨641, 642, 128, 22, 5, 1⟩]
private theorem m9aab_07aa_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9aab_07aa_m11 m9aab_07aa_m12 m9aab_07aa_m22
      m9aab_07aa_m11Col m9aab_07aa_m12Col m9aab_07aa_m22Col
      m9aab_07aa_hsI m9aab_07aa_hσI m9aab_07aa_heI
      4 48 1 642 128 640 128 m9aab_07aa_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07aa_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07aa_ev4_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem m9aab_07aa_ev4_g0 :
    OnRect 16512 16528 43870 43895 32000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aab_07aa_alpha 48 1 4
        640 128 642 128) :=
  m9aab_07aa_gEvenSeg 4 640 128 (by decide) 642 128 (by decide)
    m9aab_07aa_ev4_g0_boxes rfl m9aab_07aa_ev4_g0_ok

private theorem m9aab_07aa_ev4_g1_0 :
    m9aab_07aa_evBoxOk 4
      ⟨5533, 5541, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_ev4_g1_1 :
    m9aab_07aa_evBoxOk 4
      ⟨5541, 5549, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_ev4_g1_2 :
    m9aab_07aa_evBoxOk 4
      ⟨5549, 5557, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_ev4_g1_3 :
    m9aab_07aa_evBoxOk 4
      ⟨5557, 5565, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private def m9aab_07aa_ev4_g1_boxes : List EvenFastBox :=
  [⟨5533, 5541, 1024, 22, 7, 1⟩, ⟨5541, 5549, 1024, 22, 7, 1⟩, ⟨5549, 5557, 1024, 22, 7, 1⟩,
   ⟨5557, 5565, 1024, 22, 7, 1⟩]
private theorem m9aab_07aa_ev4_g1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9aab_07aa_m11 m9aab_07aa_m12 m9aab_07aa_m22
      m9aab_07aa_m11Col m9aab_07aa_m12Col m9aab_07aa_m22Col
      m9aab_07aa_hsI m9aab_07aa_hσI m9aab_07aa_heI
      4 48 1 5565 1024 5533 1024 m9aab_07aa_ev4_g1_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07aa_ev4_g1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07aa_ev4_g1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07aa_ev4_g1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07aa_ev4_g1_3 <|
  checkEvenSegFast_nil (by decide)

private theorem m9aab_07aa_ev4_g1 :
    OnRect 16512 16528 43870 43895 32000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aab_07aa_alpha 48 1 4
        5533 1024 5565 1024) :=
  m9aab_07aa_gEvenSeg 4 5533 1024 (by decide) 5565 1024 (by decide)
    m9aab_07aa_ev4_g1_boxes rfl m9aab_07aa_ev4_g1_ok

private theorem m9aab_07aa_ev6_g0_0 :
    m9aab_07aa_evBoxOk 6
      ⟨896, 897, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_ev6_g0_1 :
    m9aab_07aa_evBoxOk 6
      ⟨897, 898, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private def m9aab_07aa_ev6_g0_boxes : List EvenFastBox :=
  [⟨896, 897, 128, 21, 7, 1⟩, ⟨897, 898, 128, 21, 6, 1⟩]
private theorem m9aab_07aa_ev6_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9aab_07aa_m11 m9aab_07aa_m12 m9aab_07aa_m22
      m9aab_07aa_m11Col m9aab_07aa_m12Col m9aab_07aa_m22Col
      m9aab_07aa_hsI m9aab_07aa_hσI m9aab_07aa_heI
      6 48 1 898 128 896 128 m9aab_07aa_ev6_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07aa_ev6_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07aa_ev6_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem m9aab_07aa_ev6_g0 :
    OnRect 16512 16528 43870 43895 32000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aab_07aa_alpha 48 1 6
        896 128 898 128) :=
  m9aab_07aa_gEvenSeg 6 896 128 (by decide) 898 128 (by decide)
    m9aab_07aa_ev6_g0_boxes rfl m9aab_07aa_ev6_g0_ok

private theorem m9aab_07aa_od0_g0_0 :
    m9aab_07aa_odBoxOk 0
      ⟨7275, 7303, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od0_g0_1 :
    m9aab_07aa_odBoxOk 0
      ⟨7303, 7331, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od0_g0_2 :
    m9aab_07aa_odBoxOk 0
      ⟨7331, 7345, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od0_g0_3 :
    m9aab_07aa_odBoxOk 0
      ⟨7345, 7359, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od0_g0_4 :
    m9aab_07aa_odBoxOk 0
      ⟨7359, 7373, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od0_g0_5 :
    m9aab_07aa_odBoxOk 0
      ⟨7373, 7387, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od0_g0_6 :
    m9aab_07aa_odBoxOk 0
      ⟨7387, 7401, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od0_g0_7 :
    m9aab_07aa_odBoxOk 0
      ⟨7401, 7415, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od0_g0_8 :
    m9aab_07aa_odBoxOk 0
      ⟨7415, 7429, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od0_g0_9 :
    m9aab_07aa_odBoxOk 0
      ⟨7429, 7457, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od0_g0_10 :
    m9aab_07aa_odBoxOk 0
      ⟨7457, 7478, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od0_g0_11 :
    m9aab_07aa_odBoxOk 0
      ⟨7478, 7499, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private def m9aab_07aa_od0_g0_boxes : List OddFastBox :=
  [⟨7275, 7303, 1024, 41, 11, 1, false⟩, ⟨7303, 7331, 1024, 41, 12, 1, false⟩,
   ⟨7331, 7345, 1024, 41, 11, 1, false⟩, ⟨7345, 7359, 1024, 41, 11, 1, false⟩,
   ⟨7359, 7373, 1024, 41, 11, 1, false⟩, ⟨7373, 7387, 1024, 41, 11, 1, false⟩,
   ⟨7387, 7401, 1024, 41, 11, 1, false⟩, ⟨7401, 7415, 1024, 41, 11, 1, false⟩,
   ⟨7415, 7429, 1024, 41, 11, 1, false⟩, ⟨7429, 7457, 1024, 41, 14, 1, false⟩,
   ⟨7457, 7478, 1024, 41, 11, 1, false⟩, ⟨7478, 7499, 1024, 41, 10, 1, false⟩]
private theorem m9aab_07aa_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07aa_pPos m9aab_07aa_pNeg m9aab_07aa_pPosCol m9aab_07aa_pNegCol
      16512 16528 43870 43895 32000 0 48 1 7499 1024 7275 1024 m9aab_07aa_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od0_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od0_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od0_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od0_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od0_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od0_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od0_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od0_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od0_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od0_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od0_g0_11 <|
  checkOddSegFast_nil (by decide)

private theorem m9aab_07aa_od0_g0 :
    OnRect 16512 16528 43870 43895 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aab_07aa_alpha 48 1 0
        7275 1024 7499 1024) :=
  m9aab_07aa_gOddSeg 0 7275 1024 (by decide) 7499 1024 (by decide)
    m9aab_07aa_od0_g0_boxes rfl m9aab_07aa_od0_g0_ok

private theorem m9aab_07aa_od2_g0_0 :
    m9aab_07aa_odBoxOk 2
      ⟨3549, 3581, 1024, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_1 :
    m9aab_07aa_odBoxOk 2
      ⟨3581, 3613, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_2 :
    m9aab_07aa_odBoxOk 2
      ⟨3613, 3629, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_3 :
    m9aab_07aa_odBoxOk 2
      ⟨3629, 3645, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_4 :
    m9aab_07aa_odBoxOk 2
      ⟨3645, 3661, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_5 :
    m9aab_07aa_odBoxOk 2
      ⟨3661, 3677, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_6 :
    m9aab_07aa_odBoxOk 2
      ⟨3677, 3693, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_7 :
    m9aab_07aa_odBoxOk 2
      ⟨3693, 3709, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_8 :
    m9aab_07aa_odBoxOk 2
      ⟨3709, 3725, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_9 :
    m9aab_07aa_odBoxOk 2
      ⟨3725, 3741, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_10 :
    m9aab_07aa_odBoxOk 2
      ⟨3741, 3757, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_11 :
    m9aab_07aa_odBoxOk 2
      ⟨3757, 3773, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_12 :
    m9aab_07aa_odBoxOk 2
      ⟨3773, 3789, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_13 :
    m9aab_07aa_odBoxOk 2
      ⟨3789, 3805, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_14 :
    m9aab_07aa_odBoxOk 2
      ⟨3805, 3821, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_15 :
    m9aab_07aa_odBoxOk 2
      ⟨3821, 3837, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_16 :
    m9aab_07aa_odBoxOk 2
      ⟨3837, 3853, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_17 :
    m9aab_07aa_odBoxOk 2
      ⟨3853, 3869, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_18 :
    m9aab_07aa_odBoxOk 2
      ⟨3869, 3885, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_19 :
    m9aab_07aa_odBoxOk 2
      ⟨3885, 3901, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_20 :
    m9aab_07aa_odBoxOk 2
      ⟨3901, 3917, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_21 :
    m9aab_07aa_odBoxOk 2
      ⟨3917, 3933, 1024, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_22 :
    m9aab_07aa_odBoxOk 2
      ⟨3933, 3941, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_23 :
    m9aab_07aa_odBoxOk 2
      ⟨3941, 3949, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_24 :
    m9aab_07aa_odBoxOk 2
      ⟨3949, 3957, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_25 :
    m9aab_07aa_odBoxOk 2
      ⟨3957, 3965, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_26 :
    m9aab_07aa_odBoxOk 2
      ⟨3965, 3973, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_27 :
    m9aab_07aa_odBoxOk 2
      ⟨3973, 3981, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_28 :
    m9aab_07aa_odBoxOk 2
      ⟨3981, 3989, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_29 :
    m9aab_07aa_odBoxOk 2
      ⟨3989, 4005, 1024, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_30 :
    m9aab_07aa_odBoxOk 2
      ⟨4005, 4021, 1024, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_31 :
    m9aab_07aa_odBoxOk 2
      ⟨4021, 4037, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_32 :
    m9aab_07aa_odBoxOk 2
      ⟨4037, 4053, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_33 :
    m9aab_07aa_odBoxOk 2
      ⟨4053, 4069, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_34 :
    m9aab_07aa_odBoxOk 2
      ⟨4069, 4085, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_35 :
    m9aab_07aa_odBoxOk 2
      ⟨4085, 4101, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_36 :
    m9aab_07aa_odBoxOk 2
      ⟨4101, 4117, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_37 :
    m9aab_07aa_odBoxOk 2
      ⟨4117, 4133, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_38 :
    m9aab_07aa_odBoxOk 2
      ⟨4133, 4149, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_39 :
    m9aab_07aa_odBoxOk 2
      ⟨4149, 4165, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_40 :
    m9aab_07aa_odBoxOk 2
      ⟨4165, 4181, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_41 :
    m9aab_07aa_odBoxOk 2
      ⟨4181, 4197, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_42 :
    m9aab_07aa_odBoxOk 2
      ⟨4197, 4213, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_43 :
    m9aab_07aa_odBoxOk 2
      ⟨4213, 4229, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_44 :
    m9aab_07aa_odBoxOk 2
      ⟨4229, 4245, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_45 :
    m9aab_07aa_odBoxOk 2
      ⟨4245, 4261, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_46 :
    m9aab_07aa_odBoxOk 2
      ⟨4261, 4277, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_47 :
    m9aab_07aa_odBoxOk 2
      ⟨4277, 4293, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_48 :
    m9aab_07aa_odBoxOk 2
      ⟨4293, 4309, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_49 :
    m9aab_07aa_odBoxOk 2
      ⟨4309, 4325, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_50 :
    m9aab_07aa_odBoxOk 2
      ⟨4325, 4341, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_51 :
    m9aab_07aa_odBoxOk 2
      ⟨4341, 4357, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_52 :
    m9aab_07aa_odBoxOk 2
      ⟨4357, 4373, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_53 :
    m9aab_07aa_odBoxOk 2
      ⟨4373, 4389, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_54 :
    m9aab_07aa_odBoxOk 2
      ⟨4389, 4405, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_55 :
    m9aab_07aa_odBoxOk 2
      ⟨4405, 4421, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_56 :
    m9aab_07aa_odBoxOk 2
      ⟨4421, 4437, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_57 :
    m9aab_07aa_odBoxOk 2
      ⟨4437, 4453, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_58 :
    m9aab_07aa_odBoxOk 2
      ⟨4453, 4469, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_59 :
    m9aab_07aa_odBoxOk 2
      ⟨4469, 4485, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_60 :
    m9aab_07aa_odBoxOk 2
      ⟨4485, 4493, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_61 :
    m9aab_07aa_odBoxOk 2
      ⟨4493, 4501, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_62 :
    m9aab_07aa_odBoxOk 2
      ⟨4501, 4509, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_63 :
    m9aab_07aa_odBoxOk 2
      ⟨4509, 4517, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_64 :
    m9aab_07aa_odBoxOk 2
      ⟨4517, 4525, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_65 :
    m9aab_07aa_odBoxOk 2
      ⟨4525, 4533, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_66 :
    m9aab_07aa_odBoxOk 2
      ⟨4533, 4541, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_67 :
    m9aab_07aa_odBoxOk 2
      ⟨4541, 4549, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_68 :
    m9aab_07aa_odBoxOk 2
      ⟨4549, 4557, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_69 :
    m9aab_07aa_odBoxOk 2
      ⟨4557, 4565, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_70 :
    m9aab_07aa_odBoxOk 2
      ⟨4565, 4581, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_71 :
    m9aab_07aa_odBoxOk 2
      ⟨4581, 4597, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_72 :
    m9aab_07aa_odBoxOk 2
      ⟨4597, 4613, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_73 :
    m9aab_07aa_odBoxOk 2
      ⟨4613, 4629, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_74 :
    m9aab_07aa_odBoxOk 2
      ⟨4629, 4645, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_75 :
    m9aab_07aa_odBoxOk 2
      ⟨4645, 4661, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_76 :
    m9aab_07aa_odBoxOk 2
      ⟨4661, 4677, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_77 :
    m9aab_07aa_odBoxOk 2
      ⟨4677, 4693, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_78 :
    m9aab_07aa_odBoxOk 2
      ⟨4693, 4709, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_79 :
    m9aab_07aa_odBoxOk 2
      ⟨4709, 4725, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_80 :
    m9aab_07aa_odBoxOk 2
      ⟨4725, 4741, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_81 :
    m9aab_07aa_odBoxOk 2
      ⟨4741, 4757, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_82 :
    m9aab_07aa_odBoxOk 2
      ⟨4757, 4773, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_83 :
    m9aab_07aa_odBoxOk 2
      ⟨4773, 4789, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_84 :
    m9aab_07aa_odBoxOk 2
      ⟨4789, 4805, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_85 :
    m9aab_07aa_odBoxOk 2
      ⟨4805, 4821, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_86 :
    m9aab_07aa_odBoxOk 2
      ⟨4821, 4837, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_87 :
    m9aab_07aa_odBoxOk 2
      ⟨4837, 4853, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_88 :
    m9aab_07aa_odBoxOk 2
      ⟨4853, 4869, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_89 :
    m9aab_07aa_odBoxOk 2
      ⟨4869, 4885, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_90 :
    m9aab_07aa_odBoxOk 2
      ⟨4885, 4901, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_91 :
    m9aab_07aa_odBoxOk 2
      ⟨4901, 4917, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_92 :
    m9aab_07aa_odBoxOk 2
      ⟨4917, 4933, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_93 :
    m9aab_07aa_odBoxOk 2
      ⟨4933, 4949, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_94 :
    m9aab_07aa_odBoxOk 2
      ⟨4949, 4965, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_95 :
    m9aab_07aa_odBoxOk 2
      ⟨4965, 4981, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_96 :
    m9aab_07aa_odBoxOk 2
      ⟨4981, 4997, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_97 :
    m9aab_07aa_odBoxOk 2
      ⟨4997, 5013, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_98 :
    m9aab_07aa_odBoxOk 2
      ⟨5013, 5029, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_99 :
    m9aab_07aa_odBoxOk 2
      ⟨5029, 5045, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_100 :
    m9aab_07aa_odBoxOk 2
      ⟨5045, 5061, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_101 :
    m9aab_07aa_odBoxOk 2
      ⟨5061, 5093, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_102 :
    m9aab_07aa_odBoxOk 2
      ⟨5093, 5125, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_103 :
    m9aab_07aa_odBoxOk 2
      ⟨5125, 5157, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_104 :
    m9aab_07aa_odBoxOk 2
      ⟨5157, 5189, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_105 :
    m9aab_07aa_odBoxOk 2
      ⟨5189, 5221, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_106 :
    m9aab_07aa_odBoxOk 2
      ⟨5221, 5253, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_107 :
    m9aab_07aa_odBoxOk 2
      ⟨5253, 5285, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_108 :
    m9aab_07aa_odBoxOk 2
      ⟨5285, 5317, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_109 :
    m9aab_07aa_odBoxOk 2
      ⟨5317, 5349, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_110 :
    m9aab_07aa_odBoxOk 2
      ⟨5349, 5381, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_111 :
    m9aab_07aa_odBoxOk 2
      ⟨5381, 5413, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_112 :
    m9aab_07aa_odBoxOk 2
      ⟨5413, 5445, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_113 :
    m9aab_07aa_odBoxOk 2
      ⟨5445, 5477, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_114 :
    m9aab_07aa_odBoxOk 2
      ⟨5477, 5509, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_115 :
    m9aab_07aa_odBoxOk 2
      ⟨5509, 5537, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od2_g0_116 :
    m9aab_07aa_odBoxOk 2
      ⟨5537, 5565, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private def m9aab_07aa_od2_g0_boxes_c0 : List OddFastBox :=
  [⟨3549, 3581, 1024, 45, 11, 1, true⟩, ⟨3581, 3613, 1024, 45, 12, 1, true⟩,
   ⟨3613, 3629, 1024, 45, 11, 1, false⟩, ⟨3629, 3645, 1024, 45, 11, 1, false⟩,
   ⟨3645, 3661, 1024, 45, 12, 1, false⟩, ⟨3661, 3677, 1024, 45, 12, 1, false⟩,
   ⟨3677, 3693, 1024, 45, 12, 1, false⟩, ⟨3693, 3709, 1024, 45, 12, 1, false⟩,
   ⟨3709, 3725, 1024, 45, 12, 1, false⟩, ⟨3725, 3741, 1024, 45, 12, 1, false⟩,
   ⟨3741, 3757, 1024, 45, 13, 1, false⟩, ⟨3757, 3773, 1024, 45, 13, 1, false⟩,
   ⟨3773, 3789, 1024, 45, 13, 1, false⟩, ⟨3789, 3805, 1024, 45, 13, 1, false⟩,
   ⟨3805, 3821, 1024, 45, 13, 1, false⟩, ⟨3821, 3837, 1024, 45, 14, 1, false⟩,
   ⟨3837, 3853, 1024, 45, 14, 1, false⟩, ⟨3853, 3869, 1024, 45, 14, 1, false⟩,
   ⟨3869, 3885, 1024, 45, 15, 1, false⟩, ⟨3885, 3901, 1024, 45, 15, 1, false⟩,
   ⟨3901, 3917, 1024, 45, 15, 1, false⟩, ⟨3917, 3933, 1024, 45, 16, 1, false⟩,
   ⟨3933, 3941, 1024, 45, 13, 1, false⟩, ⟨3941, 3949, 1024, 45, 13, 1, false⟩,
   ⟨3949, 3957, 1024, 45, 13, 1, false⟩, ⟨3957, 3965, 1024, 45, 13, 1, false⟩,
   ⟨3965, 3973, 1024, 45, 13, 1, false⟩, ⟨3973, 3981, 1024, 45, 13, 1, false⟩,
   ⟨3981, 3989, 1024, 45, 13, 1, false⟩, ⟨3989, 4005, 1024, 45, 16, 1, false⟩,
   ⟨4005, 4021, 1024, 45, 16, 1, false⟩, ⟨4021, 4037, 1024, 45, 15, 1, false⟩,
   ⟨4037, 4053, 1024, 45, 15, 1, false⟩, ⟨4053, 4069, 1024, 45, 15, 1, false⟩,
   ⟨4069, 4085, 1024, 45, 15, 1, false⟩, ⟨4085, 4101, 1024, 45, 15, 1, false⟩,
   ⟨4101, 4117, 1024, 44, 15, 1, false⟩, ⟨4117, 4133, 1024, 44, 14, 1, false⟩,
   ⟨4133, 4149, 1024, 44, 14, 1, false⟩, ⟨4149, 4165, 1024, 44, 14, 1, false⟩,
   ⟨4165, 4181, 1024, 44, 14, 1, false⟩, ⟨4181, 4197, 1024, 44, 14, 1, false⟩,
   ⟨4197, 4213, 1024, 44, 14, 1, false⟩, ⟨4213, 4229, 1024, 44, 14, 1, false⟩,
   ⟨4229, 4245, 1024, 44, 14, 1, false⟩, ⟨4245, 4261, 1024, 44, 14, 1, false⟩,
   ⟨4261, 4277, 1024, 44, 14, 1, false⟩, ⟨4277, 4293, 1024, 44, 14, 1, false⟩,
   ⟨4293, 4309, 1024, 44, 14, 1, false⟩, ⟨4309, 4325, 1024, 44, 14, 1, false⟩,
   ⟨4325, 4341, 1024, 44, 14, 1, false⟩, ⟨4341, 4357, 1024, 44, 15, 1, false⟩,
   ⟨4357, 4373, 1024, 44, 15, 1, false⟩, ⟨4373, 4389, 1024, 44, 15, 1, false⟩,
   ⟨4389, 4405, 1024, 44, 15, 1, false⟩, ⟨4405, 4421, 1024, 44, 15, 1, false⟩,
   ⟨4421, 4437, 1024, 44, 15, 1, false⟩, ⟨4437, 4453, 1024, 44, 15, 1, false⟩,
   ⟨4453, 4469, 1024, 44, 15, 1, false⟩, ⟨4469, 4485, 1024, 44, 16, 1, false⟩]
private def m9aab_07aa_od2_g0_boxes_c1 : List OddFastBox :=
  [⟨4485, 4493, 1024, 44, 13, 1, false⟩, ⟨4493, 4501, 1024, 44, 13, 1, false⟩,
   ⟨4501, 4509, 1024, 44, 13, 1, false⟩, ⟨4509, 4517, 1024, 44, 13, 1, false⟩,
   ⟨4517, 4525, 1024, 44, 13, 1, false⟩, ⟨4525, 4533, 1024, 44, 13, 1, false⟩,
   ⟨4533, 4541, 1024, 44, 13, 1, false⟩, ⟨4541, 4549, 1024, 44, 13, 1, false⟩,
   ⟨4549, 4557, 1024, 44, 13, 1, false⟩, ⟨4557, 4565, 1024, 44, 13, 1, false⟩,
   ⟨4565, 4581, 1024, 44, 16, 1, false⟩, ⟨4581, 4597, 1024, 44, 15, 1, false⟩,
   ⟨4597, 4613, 1024, 44, 15, 1, false⟩, ⟨4613, 4629, 1024, 44, 15, 1, false⟩,
   ⟨4629, 4645, 1024, 44, 15, 1, false⟩, ⟨4645, 4661, 1024, 44, 14, 1, false⟩,
   ⟨4661, 4677, 1024, 44, 14, 1, false⟩, ⟨4677, 4693, 1024, 44, 14, 1, false⟩,
   ⟨4693, 4709, 1024, 44, 14, 1, false⟩, ⟨4709, 4725, 1024, 44, 13, 1, false⟩,
   ⟨4725, 4741, 1024, 44, 13, 1, false⟩, ⟨4741, 4757, 1024, 44, 13, 1, false⟩,
   ⟨4757, 4773, 1024, 44, 13, 1, false⟩, ⟨4773, 4789, 1024, 44, 13, 1, false⟩,
   ⟨4789, 4805, 1024, 44, 13, 1, false⟩, ⟨4805, 4821, 1024, 44, 13, 1, false⟩,
   ⟨4821, 4837, 1024, 44, 12, 1, false⟩, ⟨4837, 4853, 1024, 44, 12, 1, false⟩,
   ⟨4853, 4869, 1024, 44, 12, 1, false⟩, ⟨4869, 4885, 1024, 44, 12, 1, false⟩,
   ⟨4885, 4901, 1024, 44, 12, 1, false⟩, ⟨4901, 4917, 1024, 44, 12, 1, false⟩,
   ⟨4917, 4933, 1024, 44, 12, 1, false⟩, ⟨4933, 4949, 1024, 44, 12, 1, false⟩,
   ⟨4949, 4965, 1024, 44, 12, 1, false⟩, ⟨4965, 4981, 1024, 44, 11, 1, false⟩,
   ⟨4981, 4997, 1024, 44, 11, 1, false⟩, ⟨4997, 5013, 1024, 44, 11, 1, false⟩,
   ⟨5013, 5029, 1024, 44, 11, 1, false⟩, ⟨5029, 5045, 1024, 44, 11, 1, false⟩,
   ⟨5045, 5061, 1024, 44, 11, 1, false⟩, ⟨5061, 5093, 1024, 44, 14, 1, false⟩,
   ⟨5093, 5125, 1024, 44, 13, 1, false⟩, ⟨5125, 5157, 1024, 43, 13, 1, false⟩,
   ⟨5157, 5189, 1024, 43, 12, 1, false⟩, ⟨5189, 5221, 1024, 43, 12, 1, false⟩,
   ⟨5221, 5253, 1024, 43, 12, 1, false⟩, ⟨5253, 5285, 1024, 43, 12, 1, false⟩,
   ⟨5285, 5317, 1024, 43, 11, 1, false⟩, ⟨5317, 5349, 1024, 43, 11, 1, false⟩,
   ⟨5349, 5381, 1024, 43, 11, 1, false⟩, ⟨5381, 5413, 1024, 43, 11, 1, false⟩,
   ⟨5413, 5445, 1024, 43, 11, 1, false⟩, ⟨5445, 5477, 1024, 43, 11, 1, false⟩,
   ⟨5477, 5509, 1024, 43, 11, 1, false⟩, ⟨5509, 5537, 1024, 43, 11, 1, false⟩,
   ⟨5537, 5565, 1024, 43, 11, 1, false⟩]
private def m9aab_07aa_od2_g0_boxes : List OddFastBox :=
  m9aab_07aa_od2_g0_boxes_c0 ++ m9aab_07aa_od2_g0_boxes_c1
private theorem m9aab_07aa_od2_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07aa_pPos m9aab_07aa_pNeg m9aab_07aa_pPosCol m9aab_07aa_pNegCol
      16512 16528 43870 43895 32000 2 48 1 5565 1024
      4485 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07aa_pPos m9aab_07aa_pNeg m9aab_07aa_pPosCol m9aab_07aa_pNegCol
      16512 16528 43870 43895 32000 2 48 1 5565 1024
      3549 1024 (m9aab_07aa_od2_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_59 <|
  hr
private theorem m9aab_07aa_od2_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07aa_pPos m9aab_07aa_pNeg m9aab_07aa_pPosCol m9aab_07aa_pNegCol
      16512 16528 43870 43895 32000 2 48 1 5565 1024
      4485 1024 m9aab_07aa_od2_g0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_83 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_84 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_85 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_86 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_87 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_88 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_89 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_90 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_91 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_92 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_93 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_94 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_95 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_96 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_97 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_98 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_99 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_100 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_101 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_102 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_103 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_104 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_105 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_106 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_107 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_108 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_109 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_110 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_111 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_112 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_113 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_114 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_115 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od2_g0_116 <|
  checkOddSegFast_nil (by decide)
private theorem m9aab_07aa_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07aa_pPos m9aab_07aa_pNeg m9aab_07aa_pPosCol m9aab_07aa_pNegCol
      16512 16528 43870 43895 32000 2 48 1 5565 1024
      3549 1024 m9aab_07aa_od2_g0_boxes = true :=
  m9aab_07aa_od2_g0_ok_s0 <|
  m9aab_07aa_od2_g0_ok_last

private theorem m9aab_07aa_od2_g0 :
    OnRect 16512 16528 43870 43895 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aab_07aa_alpha 48 1 2
        3549 1024 5565 1024) :=
  m9aab_07aa_gOddSeg 2 3549 1024 (by decide) 5565 1024 (by decide)
    m9aab_07aa_od2_g0_boxes rfl m9aab_07aa_od2_g0_ok

private theorem m9aab_07aa_od3_g0_0 :
    m9aab_07aa_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_1 :
    m9aab_07aa_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_2 :
    m9aab_07aa_odBoxOk 3
      ⟨130, 131, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_3 :
    m9aab_07aa_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_4 :
    m9aab_07aa_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_5 :
    m9aab_07aa_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_6 :
    m9aab_07aa_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_7 :
    m9aab_07aa_odBoxOk 3
      ⟨135, 136, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_8 :
    m9aab_07aa_odBoxOk 3
      ⟨136, 137, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_9 :
    m9aab_07aa_odBoxOk 3
      ⟨137, 138, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_10 :
    m9aab_07aa_odBoxOk 3
      ⟨138, 139, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_11 :
    m9aab_07aa_odBoxOk 3
      ⟨278, 279, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_12 :
    m9aab_07aa_odBoxOk 3
      ⟨279, 280, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_13 :
    m9aab_07aa_odBoxOk 3
      ⟨280, 281, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_14 :
    m9aab_07aa_odBoxOk 3
      ⟨281, 282, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_15 :
    m9aab_07aa_odBoxOk 3
      ⟨282, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_16 :
    m9aab_07aa_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_17 :
    m9aab_07aa_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_18 :
    m9aab_07aa_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_19 :
    m9aab_07aa_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_20 :
    m9aab_07aa_odBoxOk 3
      ⟨287, 288, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_21 :
    m9aab_07aa_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_22 :
    m9aab_07aa_odBoxOk 3
      ⟨577, 578, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_23 :
    m9aab_07aa_odBoxOk 3
      ⟨578, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_24 :
    m9aab_07aa_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_25 :
    m9aab_07aa_odBoxOk 3
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_26 :
    m9aab_07aa_odBoxOk 3
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_27 :
    m9aab_07aa_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_28 :
    m9aab_07aa_odBoxOk 3
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_29 :
    m9aab_07aa_odBoxOk 3
      ⟨584, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_30 :
    m9aab_07aa_odBoxOk 3
      ⟨585, 586, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_31 :
    m9aab_07aa_odBoxOk 3
      ⟨586, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_32 :
    m9aab_07aa_odBoxOk 3
      ⟨587, 588, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_33 :
    m9aab_07aa_odBoxOk 3
      ⟨588, 589, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_34 :
    m9aab_07aa_odBoxOk 3
      ⟨589, 590, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_35 :
    m9aab_07aa_odBoxOk 3
      ⟨295, 296, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_36 :
    m9aab_07aa_odBoxOk 3
      ⟨296, 297, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_37 :
    m9aab_07aa_odBoxOk 3
      ⟨297, 298, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_38 :
    m9aab_07aa_odBoxOk 3
      ⟨298, 299, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_39 :
    m9aab_07aa_odBoxOk 3
      ⟨299, 300, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_40 :
    m9aab_07aa_odBoxOk 3
      ⟨300, 301, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_41 :
    m9aab_07aa_odBoxOk 3
      ⟨301, 302, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_42 :
    m9aab_07aa_odBoxOk 3
      ⟨302, 303, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_43 :
    m9aab_07aa_odBoxOk 3
      ⟨303, 304, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_44 :
    m9aab_07aa_odBoxOk 3
      ⟨304, 305, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_45 :
    m9aab_07aa_odBoxOk 3
      ⟨305, 306, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_46 :
    m9aab_07aa_odBoxOk 3
      ⟨306, 307, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_47 :
    m9aab_07aa_odBoxOk 3
      ⟨307, 308, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_48 :
    m9aab_07aa_odBoxOk 3
      ⟨308, 309, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_49 :
    m9aab_07aa_odBoxOk 3
      ⟨309, 310, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_50 :
    m9aab_07aa_odBoxOk 3
      ⟨310, 311, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_51 :
    m9aab_07aa_odBoxOk 3
      ⟨311, 312, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_52 :
    m9aab_07aa_odBoxOk 3
      ⟨312, 313, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_53 :
    m9aab_07aa_odBoxOk 3
      ⟨313, 314, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_54 :
    m9aab_07aa_odBoxOk 3
      ⟨314, 315, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_55 :
    m9aab_07aa_odBoxOk 3
      ⟨315, 316, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_56 :
    m9aab_07aa_odBoxOk 3
      ⟨316, 317, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_57 :
    m9aab_07aa_odBoxOk 3
      ⟨317, 318, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_58 :
    m9aab_07aa_odBoxOk 3
      ⟨318, 319, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_59 :
    m9aab_07aa_odBoxOk 3
      ⟨319, 320, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_60 :
    m9aab_07aa_odBoxOk 3
      ⟨320, 321, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_61 :
    m9aab_07aa_odBoxOk 3
      ⟨321, 322, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_62 :
    m9aab_07aa_odBoxOk 3
      ⟨322, 323, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_63 :
    m9aab_07aa_odBoxOk 3
      ⟨323, 324, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_64 :
    m9aab_07aa_odBoxOk 3
      ⟨324, 325, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_65 :
    m9aab_07aa_odBoxOk 3
      ⟨325, 326, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_66 :
    m9aab_07aa_odBoxOk 3
      ⟨326, 327, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_67 :
    m9aab_07aa_odBoxOk 3
      ⟨327, 328, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_68 :
    m9aab_07aa_odBoxOk 3
      ⟨328, 329, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_69 :
    m9aab_07aa_odBoxOk 3
      ⟨329, 330, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_70 :
    m9aab_07aa_odBoxOk 3
      ⟨330, 331, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_71 :
    m9aab_07aa_odBoxOk 3
      ⟨331, 332, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_72 :
    m9aab_07aa_odBoxOk 3
      ⟨332, 333, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_73 :
    m9aab_07aa_odBoxOk 3
      ⟨333, 334, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_74 :
    m9aab_07aa_odBoxOk 3
      ⟨334, 335, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_75 :
    m9aab_07aa_odBoxOk 3
      ⟨335, 336, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_76 :
    m9aab_07aa_odBoxOk 3
      ⟨336, 337, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_77 :
    m9aab_07aa_odBoxOk 3
      ⟨337, 339, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_78 :
    m9aab_07aa_odBoxOk 3
      ⟨339, 341, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_79 :
    m9aab_07aa_odBoxOk 3
      ⟨341, 343, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_80 :
    m9aab_07aa_odBoxOk 3
      ⟨343, 345, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_81 :
    m9aab_07aa_odBoxOk 3
      ⟨345, 347, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_82 :
    m9aab_07aa_odBoxOk 3
      ⟨694, 697, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od3_g0_83 :
    m9aab_07aa_odBoxOk 3
      ⟨697, 700, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private def m9aab_07aa_od3_g0_boxes_c0 : List OddFastBox :=
  [⟨128, 129, 32, 44, 14, 4, true⟩, ⟨129, 130, 32, 44, 13, 1, true⟩,
   ⟨130, 131, 32, 44, 13, 1, true⟩, ⟨131, 132, 32, 44, 12, 1, true⟩,
   ⟨132, 133, 32, 44, 12, 1, true⟩, ⟨133, 134, 32, 44, 12, 1, true⟩,
   ⟨134, 135, 32, 44, 13, 1, true⟩, ⟨135, 136, 32, 44, 13, 1, true⟩,
   ⟨136, 137, 32, 44, 13, 1, true⟩, ⟨137, 138, 32, 44, 14, 1, true⟩,
   ⟨138, 139, 32, 44, 15, 1, true⟩, ⟨278, 279, 64, 44, 12, 1, true⟩,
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
   ⟨589, 590, 128, 44, 13, 1, false⟩, ⟨295, 296, 64, 44, 16, 1, false⟩,
   ⟨296, 297, 64, 44, 15, 1, false⟩, ⟨297, 298, 64, 44, 15, 1, false⟩,
   ⟨298, 299, 64, 44, 15, 1, false⟩, ⟨299, 300, 64, 44, 14, 1, false⟩,
   ⟨300, 301, 64, 44, 14, 1, false⟩, ⟨301, 302, 64, 44, 14, 1, false⟩,
   ⟨302, 303, 64, 44, 14, 1, false⟩, ⟨303, 304, 64, 44, 14, 1, false⟩,
   ⟨304, 305, 64, 44, 14, 1, false⟩, ⟨305, 306, 64, 44, 14, 1, false⟩,
   ⟨306, 307, 64, 44, 13, 1, false⟩, ⟨307, 308, 64, 44, 13, 1, false⟩,
   ⟨308, 309, 64, 44, 13, 1, false⟩, ⟨309, 310, 64, 44, 13, 1, false⟩,
   ⟨310, 311, 64, 44, 13, 1, false⟩, ⟨311, 312, 64, 44, 13, 1, false⟩,
   ⟨312, 313, 64, 44, 13, 1, false⟩, ⟨313, 314, 64, 44, 13, 1, false⟩,
   ⟨314, 315, 64, 44, 13, 1, false⟩, ⟨315, 316, 64, 44, 13, 1, false⟩,
   ⟨316, 317, 64, 44, 13, 1, false⟩, ⟨317, 318, 64, 44, 13, 1, false⟩,
   ⟨318, 319, 64, 44, 13, 1, false⟩, ⟨319, 320, 64, 44, 13, 1, false⟩]
private def m9aab_07aa_od3_g0_boxes_c1 : List OddFastBox :=
  [⟨320, 321, 64, 43, 13, 1, false⟩, ⟨321, 322, 64, 43, 13, 1, false⟩,
   ⟨322, 323, 64, 43, 13, 1, false⟩, ⟨323, 324, 64, 43, 13, 1, false⟩,
   ⟨324, 325, 64, 43, 13, 1, false⟩, ⟨325, 326, 64, 43, 12, 1, false⟩,
   ⟨326, 327, 64, 43, 12, 1, false⟩, ⟨327, 328, 64, 43, 12, 1, false⟩,
   ⟨328, 329, 64, 43, 12, 1, false⟩, ⟨329, 330, 64, 43, 12, 1, false⟩,
   ⟨330, 331, 64, 43, 12, 1, false⟩, ⟨331, 332, 64, 43, 12, 1, false⟩,
   ⟨332, 333, 64, 43, 12, 1, false⟩, ⟨333, 334, 64, 43, 12, 1, false⟩,
   ⟨334, 335, 64, 43, 12, 1, false⟩, ⟨335, 336, 64, 43, 12, 1, false⟩,
   ⟨336, 337, 64, 43, 11, 1, false⟩, ⟨337, 339, 64, 43, 14, 1, false⟩,
   ⟨339, 341, 64, 43, 13, 1, false⟩, ⟨341, 343, 64, 43, 12, 1, false⟩,
   ⟨343, 345, 64, 43, 12, 1, false⟩, ⟨345, 347, 64, 43, 11, 1, false⟩,
   ⟨694, 697, 128, 43, 11, 1, false⟩, ⟨697, 700, 128, 43, 10, 1, false⟩]
private def m9aab_07aa_od3_g0_boxes : List OddFastBox :=
  m9aab_07aa_od3_g0_boxes_c0 ++ m9aab_07aa_od3_g0_boxes_c1
private theorem m9aab_07aa_od3_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07aa_pPos m9aab_07aa_pNeg m9aab_07aa_pPosCol m9aab_07aa_pNegCol
      16512 16528 43870 43895 32000 3 48 1 700 128
      320 64 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07aa_pPos m9aab_07aa_pNeg m9aab_07aa_pPosCol m9aab_07aa_pNegCol
      16512 16528 43870 43895 32000 3 48 1 700 128
      128 32 (m9aab_07aa_od3_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_59 <|
  hr
private theorem m9aab_07aa_od3_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07aa_pPos m9aab_07aa_pNeg m9aab_07aa_pPosCol m9aab_07aa_pNegCol
      16512 16528 43870 43895 32000 3 48 1 700 128
      320 64 m9aab_07aa_od3_g0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od3_g0_83 <|
  checkOddSegFast_nil (by decide)
private theorem m9aab_07aa_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07aa_pPos m9aab_07aa_pNeg m9aab_07aa_pPosCol m9aab_07aa_pNegCol
      16512 16528 43870 43895 32000 3 48 1 700 128
      128 32 m9aab_07aa_od3_g0_boxes = true :=
  m9aab_07aa_od3_g0_ok_s0 <|
  m9aab_07aa_od3_g0_ok_last

private theorem m9aab_07aa_od3_g0 :
    OnRect 16512 16528 43870 43895 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aab_07aa_alpha 48 1 3
        128 32 700 128) :=
  m9aab_07aa_gOddSeg 3 128 32 (by decide) 700 128 (by decide)
    m9aab_07aa_od3_g0_boxes rfl m9aab_07aa_od3_g0_ok

private theorem m9aab_07aa_od4_g0_0 :
    m9aab_07aa_odBoxOk 4
      ⟨6119, 6136, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_g0_1 :
    m9aab_07aa_odBoxOk 4
      ⟨6136, 6153, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_g0_2 :
    m9aab_07aa_odBoxOk 4
      ⟨6153, 6170, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_g0_3 :
    m9aab_07aa_odBoxOk 4
      ⟨6170, 6187, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_g0_4 :
    m9aab_07aa_odBoxOk 4
      ⟨6187, 6204, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_g0_5 :
    m9aab_07aa_odBoxOk 4
      ⟨6204, 6221, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_g0_6 :
    m9aab_07aa_odBoxOk 4
      ⟨12442, 12459, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_g0_7 :
    m9aab_07aa_odBoxOk 4
      ⟨12459, 12476, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_g0_8 :
    m9aab_07aa_odBoxOk 4
      ⟨12476, 12493, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_g0_9 :
    m9aab_07aa_odBoxOk 4
      ⟨12493, 12510, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_g0_10 :
    m9aab_07aa_odBoxOk 4
      ⟨12510, 12527, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_g0_11 :
    m9aab_07aa_odBoxOk 4
      ⟨12527, 12544, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_g0_12 :
    m9aab_07aa_odBoxOk 4
      ⟨12544, 12561, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_g0_13 :
    m9aab_07aa_odBoxOk 4
      ⟨12561, 12578, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_g0_14 :
    m9aab_07aa_odBoxOk 4
      ⟨6289, 6306, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_g0_15 :
    m9aab_07aa_odBoxOk 4
      ⟨6306, 6323, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_g0_16 :
    m9aab_07aa_odBoxOk 4
      ⟨6323, 6340, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_g0_17 :
    m9aab_07aa_odBoxOk 4
      ⟨6340, 6357, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_g0_18 :
    m9aab_07aa_odBoxOk 4
      ⟨6357, 6374, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_g0_19 :
    m9aab_07aa_odBoxOk 4
      ⟨6374, 6391, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private def m9aab_07aa_od4_g0_boxes : List OddFastBox :=
  [⟨6119, 6136, 1024, 43, 11, 1, false⟩, ⟨6136, 6153, 1024, 43, 11, 1, false⟩,
   ⟨6153, 6170, 1024, 42, 11, 1, false⟩, ⟨6170, 6187, 1024, 42, 12, 1, false⟩,
   ⟨6187, 6204, 1024, 42, 13, 1, false⟩, ⟨6204, 6221, 1024, 42, 14, 1, false⟩,
   ⟨12442, 12459, 2048, 42, 12, 1, false⟩, ⟨12459, 12476, 2048, 42, 12, 1, false⟩,
   ⟨12476, 12493, 2048, 42, 13, 1, false⟩, ⟨12493, 12510, 2048, 42, 13, 1, false⟩,
   ⟨12510, 12527, 2048, 42, 13, 1, false⟩, ⟨12527, 12544, 2048, 42, 13, 1, false⟩,
   ⟨12544, 12561, 2048, 42, 12, 1, false⟩, ⟨12561, 12578, 2048, 42, 12, 1, false⟩,
   ⟨6289, 6306, 1024, 42, 13, 1, false⟩, ⟨6306, 6323, 1024, 42, 12, 1, false⟩,
   ⟨6323, 6340, 1024, 42, 11, 1, false⟩, ⟨6340, 6357, 1024, 42, 11, 1, false⟩,
   ⟨6357, 6374, 1024, 42, 11, 1, false⟩, ⟨6374, 6391, 1024, 42, 11, 1, false⟩]
private theorem m9aab_07aa_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07aa_pPos m9aab_07aa_pNeg m9aab_07aa_pPosCol m9aab_07aa_pNegCol
      16512 16528 43870 43895 32000 4 48 1 6391 1024 6119 1024 m9aab_07aa_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od4_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od4_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od4_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od4_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od4_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od4_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od4_g0_19 <|
  checkOddSegFast_nil (by decide)

private theorem m9aab_07aa_od4_g0 :
    OnRect 16512 16528 43870 43895 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aab_07aa_alpha 48 1 4
        6119 1024 6391 1024) :=
  m9aab_07aa_gOddSeg 4 6119 1024 (by decide) 6391 1024 (by decide)
    m9aab_07aa_od4_g0_boxes rfl m9aab_07aa_od4_g0_ok

private theorem m9aab_07aa_od5_g0_0 :
    m9aab_07aa_odBoxOk 5
      ⟨6403, 6435, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_1 :
    m9aab_07aa_odBoxOk 5
      ⟨6435, 6451, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_2 :
    m9aab_07aa_odBoxOk 5
      ⟨6451, 6467, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_3 :
    m9aab_07aa_odBoxOk 5
      ⟨6467, 6483, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_4 :
    m9aab_07aa_odBoxOk 5
      ⟨6483, 6499, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_5 :
    m9aab_07aa_odBoxOk 5
      ⟨6499, 6515, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_6 :
    m9aab_07aa_odBoxOk 5
      ⟨6515, 6531, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_7 :
    m9aab_07aa_odBoxOk 5
      ⟨6531, 6547, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_8 :
    m9aab_07aa_odBoxOk 5
      ⟨6547, 6563, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_9 :
    m9aab_07aa_odBoxOk 5
      ⟨6563, 6579, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_10 :
    m9aab_07aa_odBoxOk 5
      ⟨6579, 6595, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_11 :
    m9aab_07aa_odBoxOk 5
      ⟨6595, 6611, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_12 :
    m9aab_07aa_odBoxOk 5
      ⟨6611, 6627, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_13 :
    m9aab_07aa_odBoxOk 5
      ⟨6627, 6643, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_14 :
    m9aab_07aa_odBoxOk 5
      ⟨6643, 6675, 1024, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_15 :
    m9aab_07aa_odBoxOk 5
      ⟨6675, 6691, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_16 :
    m9aab_07aa_odBoxOk 5
      ⟨6691, 6707, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_17 :
    m9aab_07aa_odBoxOk 5
      ⟨6707, 6723, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_18 :
    m9aab_07aa_odBoxOk 5
      ⟨6723, 6739, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_19 :
    m9aab_07aa_odBoxOk 5
      ⟨6739, 6755, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_20 :
    m9aab_07aa_odBoxOk 5
      ⟨6755, 6787, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_21 :
    m9aab_07aa_odBoxOk 5
      ⟨6787, 6819, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_22 :
    m9aab_07aa_odBoxOk 5
      ⟨6819, 6851, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_23 :
    m9aab_07aa_odBoxOk 5
      ⟨6851, 6883, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_24 :
    m9aab_07aa_odBoxOk 5
      ⟨6883, 6915, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_25 :
    m9aab_07aa_odBoxOk 5
      ⟨6915, 6947, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_26 :
    m9aab_07aa_odBoxOk 5
      ⟨6947, 6979, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_27 :
    m9aab_07aa_odBoxOk 5
      ⟨6979, 6995, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_28 :
    m9aab_07aa_odBoxOk 5
      ⟨6995, 7011, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_29 :
    m9aab_07aa_odBoxOk 5
      ⟨7011, 7027, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_30 :
    m9aab_07aa_odBoxOk 5
      ⟨7027, 7043, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_31 :
    m9aab_07aa_odBoxOk 5
      ⟨7043, 7059, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_32 :
    m9aab_07aa_odBoxOk 5
      ⟨7059, 7075, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_33 :
    m9aab_07aa_odBoxOk 5
      ⟨7075, 7091, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_34 :
    m9aab_07aa_odBoxOk 5
      ⟨7091, 7107, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_35 :
    m9aab_07aa_odBoxOk 5
      ⟨7107, 7123, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_36 :
    m9aab_07aa_odBoxOk 5
      ⟨7123, 7139, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_37 :
    m9aab_07aa_odBoxOk 5
      ⟨7139, 7155, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_38 :
    m9aab_07aa_odBoxOk 5
      ⟨7155, 7171, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_39 :
    m9aab_07aa_odBoxOk 5
      ⟨7171, 7187, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_40 :
    m9aab_07aa_odBoxOk 5
      ⟨7187, 7203, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_41 :
    m9aab_07aa_odBoxOk 5
      ⟨7203, 7219, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_42 :
    m9aab_07aa_odBoxOk 5
      ⟨7219, 7235, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_43 :
    m9aab_07aa_odBoxOk 5
      ⟨7235, 7251, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_44 :
    m9aab_07aa_odBoxOk 5
      ⟨7251, 7267, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_45 :
    m9aab_07aa_odBoxOk 5
      ⟨7267, 7283, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_46 :
    m9aab_07aa_odBoxOk 5
      ⟨7283, 7299, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_47 :
    m9aab_07aa_odBoxOk 5
      ⟨7299, 7315, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_48 :
    m9aab_07aa_odBoxOk 5
      ⟨7315, 7331, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_49 :
    m9aab_07aa_odBoxOk 5
      ⟨7331, 7347, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_50 :
    m9aab_07aa_odBoxOk 5
      ⟨7347, 7363, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_51 :
    m9aab_07aa_odBoxOk 5
      ⟨7363, 7379, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od5_g0_52 :
    m9aab_07aa_odBoxOk 5
      ⟨7379, 7411, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private def m9aab_07aa_od5_g0_boxes : List OddFastBox :=
  [⟨6403, 6435, 1024, 42, 13, 1, true⟩, ⟨6435, 6451, 1024, 42, 12, 1, true⟩,
   ⟨6451, 6467, 1024, 42, 12, 1, true⟩, ⟨6467, 6483, 1024, 42, 12, 1, true⟩,
   ⟨6483, 6499, 1024, 42, 12, 1, true⟩, ⟨6499, 6515, 1024, 42, 12, 1, true⟩,
   ⟨6515, 6531, 1024, 42, 12, 1, true⟩, ⟨6531, 6547, 1024, 42, 12, 1, true⟩,
   ⟨6547, 6563, 1024, 42, 12, 1, true⟩, ⟨6563, 6579, 1024, 42, 12, 1, true⟩,
   ⟨6579, 6595, 1024, 42, 12, 1, true⟩, ⟨6595, 6611, 1024, 42, 12, 1, true⟩,
   ⟨6611, 6627, 1024, 42, 11, 1, true⟩, ⟨6627, 6643, 1024, 42, 11, 1, true⟩,
   ⟨6643, 6675, 1024, 42, 15, 1, true⟩, ⟨6675, 6691, 1024, 42, 11, 1, false⟩,
   ⟨6691, 6707, 1024, 42, 11, 1, false⟩, ⟨6707, 6723, 1024, 42, 11, 1, false⟩,
   ⟨6723, 6739, 1024, 42, 11, 1, false⟩, ⟨6739, 6755, 1024, 42, 11, 1, false⟩,
   ⟨6755, 6787, 1024, 42, 14, 1, false⟩, ⟨6787, 6819, 1024, 42, 13, 1, false⟩,
   ⟨6819, 6851, 1024, 42, 12, 1, false⟩, ⟨6851, 6883, 1024, 42, 12, 1, false⟩,
   ⟨6883, 6915, 1024, 42, 13, 1, false⟩, ⟨6915, 6947, 1024, 42, 13, 1, false⟩,
   ⟨6947, 6979, 1024, 42, 14, 1, false⟩, ⟨6979, 6995, 1024, 42, 11, 1, false⟩,
   ⟨6995, 7011, 1024, 42, 11, 1, false⟩, ⟨7011, 7027, 1024, 42, 11, 1, false⟩,
   ⟨7027, 7043, 1024, 42, 11, 1, false⟩, ⟨7043, 7059, 1024, 42, 11, 1, false⟩,
   ⟨7059, 7075, 1024, 42, 11, 1, false⟩, ⟨7075, 7091, 1024, 42, 11, 1, false⟩,
   ⟨7091, 7107, 1024, 42, 12, 1, false⟩, ⟨7107, 7123, 1024, 42, 12, 1, false⟩,
   ⟨7123, 7139, 1024, 42, 12, 1, false⟩, ⟨7139, 7155, 1024, 42, 12, 1, false⟩,
   ⟨7155, 7171, 1024, 42, 12, 1, false⟩, ⟨7171, 7187, 1024, 41, 13, 1, false⟩,
   ⟨7187, 7203, 1024, 41, 13, 1, false⟩, ⟨7203, 7219, 1024, 41, 13, 1, false⟩,
   ⟨7219, 7235, 1024, 41, 13, 1, false⟩, ⟨7235, 7251, 1024, 41, 13, 1, false⟩,
   ⟨7251, 7267, 1024, 41, 12, 1, false⟩, ⟨7267, 7283, 1024, 41, 12, 1, false⟩,
   ⟨7283, 7299, 1024, 41, 12, 1, false⟩, ⟨7299, 7315, 1024, 41, 12, 1, false⟩,
   ⟨7315, 7331, 1024, 41, 11, 1, false⟩, ⟨7331, 7347, 1024, 41, 11, 1, false⟩,
   ⟨7347, 7363, 1024, 41, 11, 1, false⟩, ⟨7363, 7379, 1024, 41, 11, 1, false⟩,
   ⟨7379, 7411, 1024, 41, 12, 1, false⟩]
private theorem m9aab_07aa_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07aa_pPos m9aab_07aa_pNeg m9aab_07aa_pPosCol m9aab_07aa_pNegCol
      16512 16528 43870 43895 32000 5 48 1 7411 1024 6403 1024 m9aab_07aa_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od5_g0_52 <|
  checkOddSegFast_nil (by decide)

private theorem m9aab_07aa_od5_g0 :
    OnRect 16512 16528 43870 43895 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aab_07aa_alpha 48 1 5
        6403 1024 7411 1024) :=
  m9aab_07aa_gOddSeg 5 6403 1024 (by decide) 7411 1024 (by decide)
    m9aab_07aa_od5_g0_boxes rfl m9aab_07aa_od5_g0_ok

private theorem m9aab_07aa_od6_g0_0 :
    m9aab_07aa_odBoxOk 6
      ⟨7789, 7801, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od6_g0_1 :
    m9aab_07aa_odBoxOk 6
      ⟨7801, 7813, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od6_g0_2 :
    m9aab_07aa_odBoxOk 6
      ⟨7813, 7825, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od6_g0_3 :
    m9aab_07aa_odBoxOk 6
      ⟨7825, 7837, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od6_g0_4 :
    m9aab_07aa_odBoxOk 6
      ⟨7837, 7849, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od6_g0_5 :
    m9aab_07aa_odBoxOk 6
      ⟨7849, 7861, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od6_g0_6 :
    m9aab_07aa_odBoxOk 6
      ⟨7861, 7873, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od6_g0_7 :
    m9aab_07aa_odBoxOk 6
      ⟨7873, 7885, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od6_g0_8 :
    m9aab_07aa_odBoxOk 6
      ⟨7885, 7897, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od6_g0_9 :
    m9aab_07aa_odBoxOk 6
      ⟨7897, 7909, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od6_g0_10 :
    m9aab_07aa_odBoxOk 6
      ⟨7909, 7921, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od6_g0_11 :
    m9aab_07aa_odBoxOk 6
      ⟨7921, 7933, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od6_g0_12 :
    m9aab_07aa_odBoxOk 6
      ⟨7933, 7945, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od6_g0_13 :
    m9aab_07aa_odBoxOk 6
      ⟨7945, 7957, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od6_g0_14 :
    m9aab_07aa_odBoxOk 6
      ⟨7957, 7981, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private def m9aab_07aa_od6_g0_boxes : List OddFastBox :=
  [⟨7789, 7801, 1024, 41, 11, 1, false⟩, ⟨7801, 7813, 1024, 41, 11, 1, false⟩,
   ⟨7813, 7825, 1024, 41, 11, 1, false⟩, ⟨7825, 7837, 1024, 41, 11, 1, false⟩,
   ⟨7837, 7849, 1024, 41, 12, 1, false⟩, ⟨7849, 7861, 1024, 41, 12, 1, false⟩,
   ⟨7861, 7873, 1024, 41, 12, 1, false⟩, ⟨7873, 7885, 1024, 41, 12, 1, false⟩,
   ⟨7885, 7897, 1024, 41, 12, 1, false⟩, ⟨7897, 7909, 1024, 41, 12, 1, false⟩,
   ⟨7909, 7921, 1024, 41, 12, 1, false⟩, ⟨7921, 7933, 1024, 41, 11, 1, false⟩,
   ⟨7933, 7945, 1024, 41, 11, 1, false⟩, ⟨7945, 7957, 1024, 41, 11, 1, false⟩,
   ⟨7957, 7981, 1024, 41, 12, 1, false⟩]
private theorem m9aab_07aa_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07aa_pPos m9aab_07aa_pNeg m9aab_07aa_pPosCol m9aab_07aa_pNegCol
      16512 16528 43870 43895 32000 6 48 1 7981 1024 7789 1024 m9aab_07aa_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od6_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od6_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od6_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od6_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od6_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od6_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od6_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od6_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od6_g0_14 <|
  checkOddSegFast_nil (by decide)

private theorem m9aab_07aa_od6_g0 :
    OnRect 16512 16528 43870 43895 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aab_07aa_alpha 48 1 6
        7789 1024 7981 1024) :=
  m9aab_07aa_gOddSeg 6 7789 1024 (by decide) 7981 1024 (by decide)
    m9aab_07aa_od6_g0_boxes rfl m9aab_07aa_od6_g0_ok

private theorem m9aab_07aa_od7_g0_0 :
    m9aab_07aa_odBoxOk 7
      ⟨8981, 9001, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od7_g0_1 :
    m9aab_07aa_odBoxOk 7
      ⟨9001, 9021, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od7_g0_2 :
    m9aab_07aa_odBoxOk 7
      ⟨9021, 9041, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od7_g0_3 :
    m9aab_07aa_odBoxOk 7
      ⟨9041, 9061, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od7_g0_4 :
    m9aab_07aa_odBoxOk 7
      ⟨9061, 9081, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od7_g0_5 :
    m9aab_07aa_odBoxOk 7
      ⟨9081, 9101, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od7_g0_6 :
    m9aab_07aa_odBoxOk 7
      ⟨9101, 9121, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od7_g0_7 :
    m9aab_07aa_odBoxOk 7
      ⟨9121, 9141, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private def m9aab_07aa_od7_g0_boxes : List OddFastBox :=
  [⟨8981, 9001, 1024, 40, 11, 1, false⟩, ⟨9001, 9021, 1024, 40, 12, 1, false⟩,
   ⟨9021, 9041, 1024, 40, 12, 1, false⟩, ⟨9041, 9061, 1024, 40, 12, 1, false⟩,
   ⟨9061, 9081, 1024, 40, 12, 1, false⟩, ⟨9081, 9101, 1024, 40, 12, 1, false⟩,
   ⟨9101, 9121, 1024, 40, 11, 1, false⟩, ⟨9121, 9141, 1024, 40, 10, 1, false⟩]
private theorem m9aab_07aa_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07aa_pPos m9aab_07aa_pNeg m9aab_07aa_pPosCol m9aab_07aa_pNegCol
      16512 16528 43870 43895 32000 7 48 1 9141 1024 8981 1024 m9aab_07aa_od7_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od7_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od7_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od7_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od7_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od7_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od7_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od7_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od7_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9aab_07aa_od7_g0 :
    OnRect 16512 16528 43870 43895 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aab_07aa_alpha 48 1 7
        8981 1024 9141 1024) :=
  m9aab_07aa_gOddSeg 7 8981 1024 (by decide) 9141 1024 (by decide)
    m9aab_07aa_od7_g0_boxes rfl m9aab_07aa_od7_g0_ok

private theorem m9aab_07aa_od8_g0_0 :
    m9aab_07aa_odBoxOk 8
      ⟨10383, 10397, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od8_g0_1 :
    m9aab_07aa_odBoxOk 8
      ⟨10397, 10411, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od8_g0_2 :
    m9aab_07aa_odBoxOk 8
      ⟨10411, 10425, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od8_g0_3 :
    m9aab_07aa_odBoxOk 8
      ⟨10425, 10439, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od8_g0_4 :
    m9aab_07aa_odBoxOk 8
      ⟨10439, 10453, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od8_g0_5 :
    m9aab_07aa_odBoxOk 8
      ⟨10453, 10467, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od8_g0_6 :
    m9aab_07aa_odBoxOk 8
      ⟨10467, 10481, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od8_g0_7 :
    m9aab_07aa_odBoxOk 8
      ⟨10481, 10495, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private def m9aab_07aa_od8_g0_boxes : List OddFastBox :=
  [⟨10383, 10397, 1024, 38, 9, 1, false⟩, ⟨10397, 10411, 1024, 38, 9, 1, false⟩,
   ⟨10411, 10425, 1024, 38, 9, 1, false⟩, ⟨10425, 10439, 1024, 38, 9, 1, false⟩,
   ⟨10439, 10453, 1024, 38, 9, 1, false⟩, ⟨10453, 10467, 1024, 38, 9, 1, false⟩,
   ⟨10467, 10481, 1024, 38, 9, 1, false⟩, ⟨10481, 10495, 1024, 38, 9, 1, false⟩]
private theorem m9aab_07aa_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07aa_pPos m9aab_07aa_pNeg m9aab_07aa_pPosCol m9aab_07aa_pNegCol
      16512 16528 43870 43895 32000 8 48 1 10495 1024 10383 1024 m9aab_07aa_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od8_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od8_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od8_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od8_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od8_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od8_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07aa_od8_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9aab_07aa_od8_g0 :
    OnRect 16512 16528 43870 43895 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aab_07aa_alpha 48 1 8
        10383 1024 10495 1024) :=
  m9aab_07aa_gOddSeg 8 10383 1024 (by decide) 10495 1024 (by decide)
    m9aab_07aa_od8_g0_boxes rfl m9aab_07aa_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
