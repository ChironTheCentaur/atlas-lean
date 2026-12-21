/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAB07baCore

/-!
# Tile-level gap boxes for `m9aab_07ba` (windows the parent `pcp029` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m9aab_07ba_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m9aab_07ba_m11 m9aab_07ba_m12 m9aab_07ba_m22
      m9aab_07ba_m11Col m9aab_07ba_m12Col m9aab_07ba_m22Col
      m9aab_07ba_hsI m9aab_07ba_hσI m9aab_07ba_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 16528 16544 43870 43895 32000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aab_07ba_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9aab_07ba_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m9aab_07ba_m11 m9aab_07ba_m12 m9aab_07ba_m22
    m9aab_07ba_m11Col m9aab_07ba_m12Col m9aab_07ba_m22Col
    (by decide) (by decide) (by decide) m9aab_07ba_mat_ok
    m9aab_07ba_m11Col_ok m9aab_07ba_m12Col_ok m9aab_07ba_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m9aab_07ba_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m9aab_07ba_pPos m9aab_07ba_pNeg
      m9aab_07ba_pPosCol m9aab_07ba_pNegCol
      16528 16544 43870 43895 32000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 16528 16544 43870 43895 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aab_07ba_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m9aab_07ba_δ0I.Mem s35_scale
      (((43870 + 43895 - (16528 + 16544) : ℤ) : ℝ) / ((2 * 32000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m9aab_07ba_hδI.Mem s35_scale
      (((43895 - 43870 + (16544 - 16528) : ℤ) : ℝ) / ((2 * 32000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9aab_07ba_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9aab_07ba_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m9aab_07ba_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m9aab_07ba_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9aab_07ba_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m9aab_07ba_psi_ok
    m9aab_07ba_pPosCol_ok m9aab_07ba_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m9aab_07ba_ev0_g0_0 :
    m9aab_07ba_evBoxOk 0
      ⟨192, 193, 64, 23, 9, 1⟩ = true := by
  decide +kernel
private def m9aab_07ba_ev0_g0_boxes : List EvenFastBox :=
  [⟨192, 193, 64, 23, 9, 1⟩]
private theorem m9aab_07ba_ev0_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9aab_07ba_m11 m9aab_07ba_m12 m9aab_07ba_m22
      m9aab_07ba_m11Col m9aab_07ba_m12Col m9aab_07ba_m22Col
      m9aab_07ba_hsI m9aab_07ba_hσI m9aab_07ba_heI
      0 48 1 193 64 192 64 m9aab_07ba_ev0_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07ba_ev0_g0_0 <|
  checkEvenSegFast_nil (by decide)

private theorem m9aab_07ba_ev0_g0 :
    OnRect 16528 16544 43870 43895 32000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aab_07ba_alpha 48 1 0
        192 64 193 64) :=
  m9aab_07ba_gEvenSeg 0 192 64 (by decide) 193 64 (by decide)
    m9aab_07ba_ev0_g0_boxes rfl m9aab_07ba_ev0_g0_ok

private theorem m9aab_07ba_ev2_g0_0 :
    m9aab_07ba_evBoxOk 2
      ⟨768, 769, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_ev2_g0_1 :
    m9aab_07ba_evBoxOk 2
      ⟨769, 771, 256, 23, 8, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_ev2_g0_2 :
    m9aab_07ba_evBoxOk 2
      ⟨771, 772, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private def m9aab_07ba_ev2_g0_boxes : List EvenFastBox :=
  [⟨768, 769, 256, 27, 8, 1⟩, ⟨769, 771, 256, 23, 8, 1⟩, ⟨771, 772, 256, 27, 7, 1⟩]
private theorem m9aab_07ba_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9aab_07ba_m11 m9aab_07ba_m12 m9aab_07ba_m22
      m9aab_07ba_m11Col m9aab_07ba_m12Col m9aab_07ba_m22Col
      m9aab_07ba_hsI m9aab_07ba_hσI m9aab_07ba_heI
      2 48 1 772 256 768 256 m9aab_07ba_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07ba_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07ba_ev2_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07ba_ev2_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem m9aab_07ba_ev2_g0 :
    OnRect 16528 16544 43870 43895 32000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aab_07ba_alpha 48 1 2
        768 256 772 256) :=
  m9aab_07ba_gEvenSeg 2 768 256 (by decide) 772 256 (by decide)
    m9aab_07ba_ev2_g0_boxes rfl m9aab_07ba_ev2_g0_ok

private theorem m9aab_07ba_ev2_g1_0 :
    m9aab_07ba_evBoxOk 2
      ⟨5643, 5651, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_ev2_g1_1 :
    m9aab_07ba_evBoxOk 2
      ⟨5651, 5659, 1024, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_ev2_g1_2 :
    m9aab_07ba_evBoxOk 2
      ⟨5659, 5667, 1024, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_ev2_g1_3 :
    m9aab_07ba_evBoxOk 2
      ⟨5667, 5671, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_ev2_g1_4 :
    m9aab_07ba_evBoxOk 2
      ⟨5671, 5675, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_ev2_g1_5 :
    m9aab_07ba_evBoxOk 2
      ⟨5675, 5679, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_ev2_g1_6 :
    m9aab_07ba_evBoxOk 2
      ⟨5679, 5683, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_ev2_g1_7 :
    m9aab_07ba_evBoxOk 2
      ⟨5683, 5687, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_ev2_g1_8 :
    m9aab_07ba_evBoxOk 2
      ⟨5687, 5691, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_ev2_g1_9 :
    m9aab_07ba_evBoxOk 2
      ⟨5691, 5695, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_ev2_g1_10 :
    m9aab_07ba_evBoxOk 2
      ⟨5695, 5699, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_ev2_g1_11 :
    m9aab_07ba_evBoxOk 2
      ⟨5699, 5703, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_ev2_g1_12 :
    m9aab_07ba_evBoxOk 2
      ⟨5703, 5707, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_ev2_g1_13 :
    m9aab_07ba_evBoxOk 2
      ⟨5707, 5711, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_ev2_g1_14 :
    m9aab_07ba_evBoxOk 2
      ⟨5711, 5715, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_ev2_g1_15 :
    m9aab_07ba_evBoxOk 2
      ⟨5715, 5719, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_ev2_g1_16 :
    m9aab_07ba_evBoxOk 2
      ⟨5719, 5723, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_ev2_g1_17 :
    m9aab_07ba_evBoxOk 2
      ⟨5723, 5727, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_ev2_g1_18 :
    m9aab_07ba_evBoxOk 2
      ⟨5727, 5731, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_ev2_g1_19 :
    m9aab_07ba_evBoxOk 2
      ⟨5731, 5735, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_ev2_g1_20 :
    m9aab_07ba_evBoxOk 2
      ⟨5735, 5739, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_ev2_g1_21 :
    m9aab_07ba_evBoxOk 2
      ⟨5739, 5747, 1024, 22, 9, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_ev2_g1_22 :
    m9aab_07ba_evBoxOk 2
      ⟨5747, 5755, 1024, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_ev2_g1_23 :
    m9aab_07ba_evBoxOk 2
      ⟨5755, 5763, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_ev2_g1_24 :
    m9aab_07ba_evBoxOk 2
      ⟨5763, 5771, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private def m9aab_07ba_ev2_g1_boxes : List EvenFastBox :=
  [⟨5643, 5651, 1024, 22, 7, 1⟩, ⟨5651, 5659, 1024, 22, 8, 1⟩, ⟨5659, 5667, 1024, 22, 8, 1⟩,
   ⟨5667, 5671, 1024, 26, 7, 1⟩, ⟨5671, 5675, 1024, 26, 7, 1⟩, ⟨5675, 5679, 1024, 26, 7, 1⟩,
   ⟨5679, 5683, 1024, 26, 7, 1⟩, ⟨5683, 5687, 1024, 26, 7, 1⟩, ⟨5687, 5691, 1024, 26, 7, 1⟩,
   ⟨5691, 5695, 1024, 26, 7, 1⟩, ⟨5695, 5699, 1024, 26, 7, 1⟩, ⟨5699, 5703, 1024, 26, 7, 1⟩,
   ⟨5703, 5707, 1024, 26, 7, 1⟩, ⟨5707, 5711, 1024, 26, 7, 1⟩, ⟨5711, 5715, 1024, 26, 7, 1⟩,
   ⟨5715, 5719, 1024, 26, 7, 1⟩, ⟨5719, 5723, 1024, 26, 7, 1⟩, ⟨5723, 5727, 1024, 26, 7, 1⟩,
   ⟨5727, 5731, 1024, 26, 7, 1⟩, ⟨5731, 5735, 1024, 26, 7, 1⟩, ⟨5735, 5739, 1024, 26, 7, 1⟩,
   ⟨5739, 5747, 1024, 22, 9, 1⟩, ⟨5747, 5755, 1024, 22, 8, 1⟩, ⟨5755, 5763, 1024, 22, 7, 1⟩,
   ⟨5763, 5771, 1024, 22, 7, 1⟩]
private theorem m9aab_07ba_ev2_g1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9aab_07ba_m11 m9aab_07ba_m12 m9aab_07ba_m22
      m9aab_07ba_m11Col m9aab_07ba_m12Col m9aab_07ba_m22Col
      m9aab_07ba_hsI m9aab_07ba_hσI m9aab_07ba_heI
      2 48 1 5771 1024 5643 1024 m9aab_07ba_ev2_g1_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07ba_ev2_g1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07ba_ev2_g1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07ba_ev2_g1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07ba_ev2_g1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07ba_ev2_g1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07ba_ev2_g1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07ba_ev2_g1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07ba_ev2_g1_7 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07ba_ev2_g1_8 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07ba_ev2_g1_9 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07ba_ev2_g1_10 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07ba_ev2_g1_11 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07ba_ev2_g1_12 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07ba_ev2_g1_13 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07ba_ev2_g1_14 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07ba_ev2_g1_15 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07ba_ev2_g1_16 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07ba_ev2_g1_17 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07ba_ev2_g1_18 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07ba_ev2_g1_19 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07ba_ev2_g1_20 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07ba_ev2_g1_21 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07ba_ev2_g1_22 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07ba_ev2_g1_23 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07ba_ev2_g1_24 <|
  checkEvenSegFast_nil (by decide)

private theorem m9aab_07ba_ev2_g1 :
    OnRect 16528 16544 43870 43895 32000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aab_07ba_alpha 48 1 2
        5643 1024 5771 1024) :=
  m9aab_07ba_gEvenSeg 2 5643 1024 (by decide) 5771 1024 (by decide)
    m9aab_07ba_ev2_g1_boxes rfl m9aab_07ba_ev2_g1_ok

private theorem m9aab_07ba_ev4_g0_0 :
    m9aab_07ba_evBoxOk 4
      ⟨1280, 1281, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_ev4_g0_1 :
    m9aab_07ba_evBoxOk 4
      ⟨1281, 1283, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_ev4_g0_2 :
    m9aab_07ba_evBoxOk 4
      ⟨1283, 1284, 256, 26, 5, 1⟩ = true := by
  decide +kernel
private def m9aab_07ba_ev4_g0_boxes : List EvenFastBox :=
  [⟨1280, 1281, 256, 26, 7, 1⟩, ⟨1281, 1283, 256, 22, 6, 1⟩, ⟨1283, 1284, 256, 26, 5, 1⟩]
private theorem m9aab_07ba_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9aab_07ba_m11 m9aab_07ba_m12 m9aab_07ba_m22
      m9aab_07ba_m11Col m9aab_07ba_m12Col m9aab_07ba_m22Col
      m9aab_07ba_hsI m9aab_07ba_hσI m9aab_07ba_heI
      4 48 1 1284 256 1280 256 m9aab_07ba_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07ba_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07ba_ev4_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07ba_ev4_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem m9aab_07ba_ev4_g0 :
    OnRect 16528 16544 43870 43895 32000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aab_07ba_alpha 48 1 4
        1280 256 1284 256) :=
  m9aab_07ba_gEvenSeg 4 1280 256 (by decide) 1284 256 (by decide)
    m9aab_07ba_ev4_g0_boxes rfl m9aab_07ba_ev4_g0_ok

private theorem m9aab_07ba_ev4_g1_0 :
    m9aab_07ba_evBoxOk 4
      ⟨5533, 5541, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_ev4_g1_1 :
    m9aab_07ba_evBoxOk 4
      ⟨5541, 5549, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_ev4_g1_2 :
    m9aab_07ba_evBoxOk 4
      ⟨5549, 5557, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_ev4_g1_3 :
    m9aab_07ba_evBoxOk 4
      ⟨5557, 5565, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private def m9aab_07ba_ev4_g1_boxes : List EvenFastBox :=
  [⟨5533, 5541, 1024, 22, 7, 1⟩, ⟨5541, 5549, 1024, 22, 7, 1⟩, ⟨5549, 5557, 1024, 22, 7, 1⟩,
   ⟨5557, 5565, 1024, 22, 7, 1⟩]
private theorem m9aab_07ba_ev4_g1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9aab_07ba_m11 m9aab_07ba_m12 m9aab_07ba_m22
      m9aab_07ba_m11Col m9aab_07ba_m12Col m9aab_07ba_m22Col
      m9aab_07ba_hsI m9aab_07ba_hσI m9aab_07ba_heI
      4 48 1 5565 1024 5533 1024 m9aab_07ba_ev4_g1_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07ba_ev4_g1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07ba_ev4_g1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07ba_ev4_g1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07ba_ev4_g1_3 <|
  checkEvenSegFast_nil (by decide)

private theorem m9aab_07ba_ev4_g1 :
    OnRect 16528 16544 43870 43895 32000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aab_07ba_alpha 48 1 4
        5533 1024 5565 1024) :=
  m9aab_07ba_gEvenSeg 4 5533 1024 (by decide) 5565 1024 (by decide)
    m9aab_07ba_ev4_g1_boxes rfl m9aab_07ba_ev4_g1_ok

private theorem m9aab_07ba_ev6_g0_0 :
    m9aab_07ba_evBoxOk 6
      ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_ev6_g0_1 :
    m9aab_07ba_evBoxOk 6
      ⟨1793, 1795, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_ev6_g0_2 :
    m9aab_07ba_evBoxOk 6
      ⟨1795, 1796, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private def m9aab_07ba_ev6_g0_boxes : List EvenFastBox :=
  [⟨1792, 1793, 256, 25, 7, 1⟩, ⟨1793, 1795, 256, 21, 6, 1⟩, ⟨1795, 1796, 256, 25, 6, 1⟩]
private theorem m9aab_07ba_ev6_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9aab_07ba_m11 m9aab_07ba_m12 m9aab_07ba_m22
      m9aab_07ba_m11Col m9aab_07ba_m12Col m9aab_07ba_m22Col
      m9aab_07ba_hsI m9aab_07ba_hσI m9aab_07ba_heI
      6 48 1 1796 256 1792 256 m9aab_07ba_ev6_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07ba_ev6_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07ba_ev6_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_07ba_ev6_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem m9aab_07ba_ev6_g0 :
    OnRect 16528 16544 43870 43895 32000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aab_07ba_alpha 48 1 6
        1792 256 1796 256) :=
  m9aab_07ba_gEvenSeg 6 1792 256 (by decide) 1796 256 (by decide)
    m9aab_07ba_ev6_g0_boxes rfl m9aab_07ba_ev6_g0_ok

private theorem m9aab_07ba_od0_g0_0 :
    m9aab_07ba_odBoxOk 0
      ⟨7275, 7303, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od0_g0_1 :
    m9aab_07ba_odBoxOk 0
      ⟨7303, 7331, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od0_g0_2 :
    m9aab_07ba_odBoxOk 0
      ⟨7331, 7345, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od0_g0_3 :
    m9aab_07ba_odBoxOk 0
      ⟨7345, 7359, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od0_g0_4 :
    m9aab_07ba_odBoxOk 0
      ⟨7359, 7373, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od0_g0_5 :
    m9aab_07ba_odBoxOk 0
      ⟨7373, 7387, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od0_g0_6 :
    m9aab_07ba_odBoxOk 0
      ⟨7387, 7401, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od0_g0_7 :
    m9aab_07ba_odBoxOk 0
      ⟨7401, 7415, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od0_g0_8 :
    m9aab_07ba_odBoxOk 0
      ⟨7415, 7429, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od0_g0_9 :
    m9aab_07ba_odBoxOk 0
      ⟨7429, 7443, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od0_g0_10 :
    m9aab_07ba_odBoxOk 0
      ⟨7443, 7457, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od0_g0_11 :
    m9aab_07ba_odBoxOk 0
      ⟨7457, 7485, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od0_g0_12 :
    m9aab_07ba_odBoxOk 0
      ⟨7485, 7499, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private def m9aab_07ba_od0_g0_boxes : List OddFastBox :=
  [⟨7275, 7303, 1024, 41, 11, 1, false⟩, ⟨7303, 7331, 1024, 41, 13, 1, false⟩,
   ⟨7331, 7345, 1024, 41, 11, 1, false⟩, ⟨7345, 7359, 1024, 41, 11, 1, false⟩,
   ⟨7359, 7373, 1024, 41, 11, 1, false⟩, ⟨7373, 7387, 1024, 41, 11, 1, false⟩,
   ⟨7387, 7401, 1024, 41, 11, 1, false⟩, ⟨7401, 7415, 1024, 41, 11, 1, false⟩,
   ⟨7415, 7429, 1024, 41, 11, 1, false⟩, ⟨7429, 7443, 1024, 41, 11, 1, false⟩,
   ⟨7443, 7457, 1024, 41, 10, 1, false⟩, ⟨7457, 7485, 1024, 41, 12, 1, false⟩,
   ⟨7485, 7499, 1024, 41, 10, 1, false⟩]
private theorem m9aab_07ba_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07ba_pPos m9aab_07ba_pNeg m9aab_07ba_pPosCol m9aab_07ba_pNegCol
      16528 16544 43870 43895 32000 0 48 1 7499 1024 7275 1024 m9aab_07ba_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od0_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od0_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od0_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od0_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od0_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od0_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od0_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od0_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od0_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od0_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od0_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od0_g0_12 <|
  checkOddSegFast_nil (by decide)

private theorem m9aab_07ba_od0_g0 :
    OnRect 16528 16544 43870 43895 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aab_07ba_alpha 48 1 0
        7275 1024 7499 1024) :=
  m9aab_07ba_gOddSeg 0 7275 1024 (by decide) 7499 1024 (by decide)
    m9aab_07ba_od0_g0_boxes rfl m9aab_07ba_od0_g0_ok

private theorem m9aab_07ba_od2_g0_0 :
    m9aab_07ba_odBoxOk 2
      ⟨3549, 3581, 1024, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_1 :
    m9aab_07ba_odBoxOk 2
      ⟨3581, 3613, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_2 :
    m9aab_07ba_odBoxOk 2
      ⟨3613, 3629, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_3 :
    m9aab_07ba_odBoxOk 2
      ⟨3629, 3645, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_4 :
    m9aab_07ba_odBoxOk 2
      ⟨3645, 3661, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_5 :
    m9aab_07ba_odBoxOk 2
      ⟨3661, 3677, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_6 :
    m9aab_07ba_odBoxOk 2
      ⟨3677, 3693, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_7 :
    m9aab_07ba_odBoxOk 2
      ⟨3693, 3709, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_8 :
    m9aab_07ba_odBoxOk 2
      ⟨3709, 3725, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_9 :
    m9aab_07ba_odBoxOk 2
      ⟨3725, 3741, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_10 :
    m9aab_07ba_odBoxOk 2
      ⟨3741, 3757, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_11 :
    m9aab_07ba_odBoxOk 2
      ⟨3757, 3773, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_12 :
    m9aab_07ba_odBoxOk 2
      ⟨3773, 3789, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_13 :
    m9aab_07ba_odBoxOk 2
      ⟨3789, 3805, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_14 :
    m9aab_07ba_odBoxOk 2
      ⟨3805, 3821, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_15 :
    m9aab_07ba_odBoxOk 2
      ⟨3821, 3837, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_16 :
    m9aab_07ba_odBoxOk 2
      ⟨3837, 3845, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_17 :
    m9aab_07ba_odBoxOk 2
      ⟨3845, 3853, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_18 :
    m9aab_07ba_odBoxOk 2
      ⟨3853, 3861, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_19 :
    m9aab_07ba_odBoxOk 2
      ⟨3861, 3869, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_20 :
    m9aab_07ba_odBoxOk 2
      ⟨3869, 3877, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_21 :
    m9aab_07ba_odBoxOk 2
      ⟨3877, 3885, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_22 :
    m9aab_07ba_odBoxOk 2
      ⟨3885, 3893, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_23 :
    m9aab_07ba_odBoxOk 2
      ⟨3893, 3901, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_24 :
    m9aab_07ba_odBoxOk 2
      ⟨3901, 3909, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_25 :
    m9aab_07ba_odBoxOk 2
      ⟨3909, 3917, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_26 :
    m9aab_07ba_odBoxOk 2
      ⟨3917, 3925, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_27 :
    m9aab_07ba_odBoxOk 2
      ⟨3925, 3933, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_28 :
    m9aab_07ba_odBoxOk 2
      ⟨3933, 3941, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_29 :
    m9aab_07ba_odBoxOk 2
      ⟨3941, 3949, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_30 :
    m9aab_07ba_odBoxOk 2
      ⟨3949, 3957, 1024, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_31 :
    m9aab_07ba_odBoxOk 2
      ⟨3957, 3965, 1024, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_32 :
    m9aab_07ba_odBoxOk 2
      ⟨3965, 3973, 1024, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_33 :
    m9aab_07ba_odBoxOk 2
      ⟨3973, 3981, 1024, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_34 :
    m9aab_07ba_odBoxOk 2
      ⟨3981, 3989, 1024, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_35 :
    m9aab_07ba_odBoxOk 2
      ⟨3989, 3997, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_36 :
    m9aab_07ba_odBoxOk 2
      ⟨3997, 4005, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_37 :
    m9aab_07ba_odBoxOk 2
      ⟨4005, 4013, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_38 :
    m9aab_07ba_odBoxOk 2
      ⟨4013, 4021, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_39 :
    m9aab_07ba_odBoxOk 2
      ⟨4021, 4029, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_40 :
    m9aab_07ba_odBoxOk 2
      ⟨4029, 4037, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_41 :
    m9aab_07ba_odBoxOk 2
      ⟨4037, 4045, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_42 :
    m9aab_07ba_odBoxOk 2
      ⟨4045, 4053, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_43 :
    m9aab_07ba_odBoxOk 2
      ⟨4053, 4061, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_44 :
    m9aab_07ba_odBoxOk 2
      ⟨4061, 4069, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_45 :
    m9aab_07ba_odBoxOk 2
      ⟨4069, 4077, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_46 :
    m9aab_07ba_odBoxOk 2
      ⟨4077, 4085, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_47 :
    m9aab_07ba_odBoxOk 2
      ⟨4085, 4093, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_48 :
    m9aab_07ba_odBoxOk 2
      ⟨4093, 4101, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_49 :
    m9aab_07ba_odBoxOk 2
      ⟨4101, 4109, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_50 :
    m9aab_07ba_odBoxOk 2
      ⟨4109, 4117, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_51 :
    m9aab_07ba_odBoxOk 2
      ⟨4117, 4125, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_52 :
    m9aab_07ba_odBoxOk 2
      ⟨4125, 4133, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_53 :
    m9aab_07ba_odBoxOk 2
      ⟨4133, 4141, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_54 :
    m9aab_07ba_odBoxOk 2
      ⟨4141, 4149, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_55 :
    m9aab_07ba_odBoxOk 2
      ⟨4149, 4157, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_56 :
    m9aab_07ba_odBoxOk 2
      ⟨4157, 4165, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_57 :
    m9aab_07ba_odBoxOk 2
      ⟨4165, 4173, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_58 :
    m9aab_07ba_odBoxOk 2
      ⟨4173, 4181, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_59 :
    m9aab_07ba_odBoxOk 2
      ⟨4181, 4189, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_60 :
    m9aab_07ba_odBoxOk 2
      ⟨4189, 4197, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_61 :
    m9aab_07ba_odBoxOk 2
      ⟨4197, 4205, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_62 :
    m9aab_07ba_odBoxOk 2
      ⟨4205, 4213, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_63 :
    m9aab_07ba_odBoxOk 2
      ⟨4213, 4221, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_64 :
    m9aab_07ba_odBoxOk 2
      ⟨4221, 4229, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_65 :
    m9aab_07ba_odBoxOk 2
      ⟨4229, 4237, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_66 :
    m9aab_07ba_odBoxOk 2
      ⟨4237, 4245, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_67 :
    m9aab_07ba_odBoxOk 2
      ⟨4245, 4253, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_68 :
    m9aab_07ba_odBoxOk 2
      ⟨4253, 4261, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_69 :
    m9aab_07ba_odBoxOk 2
      ⟨4261, 4269, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_70 :
    m9aab_07ba_odBoxOk 2
      ⟨4269, 4277, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_71 :
    m9aab_07ba_odBoxOk 2
      ⟨4277, 4285, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_72 :
    m9aab_07ba_odBoxOk 2
      ⟨4285, 4293, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_73 :
    m9aab_07ba_odBoxOk 2
      ⟨4293, 4301, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_74 :
    m9aab_07ba_odBoxOk 2
      ⟨4301, 4309, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_75 :
    m9aab_07ba_odBoxOk 2
      ⟨4309, 4317, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_76 :
    m9aab_07ba_odBoxOk 2
      ⟨4317, 4325, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_77 :
    m9aab_07ba_odBoxOk 2
      ⟨4325, 4333, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_78 :
    m9aab_07ba_odBoxOk 2
      ⟨4333, 4341, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_79 :
    m9aab_07ba_odBoxOk 2
      ⟨4341, 4349, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_80 :
    m9aab_07ba_odBoxOk 2
      ⟨4349, 4357, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_81 :
    m9aab_07ba_odBoxOk 2
      ⟨4357, 4365, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_82 :
    m9aab_07ba_odBoxOk 2
      ⟨4365, 4373, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_83 :
    m9aab_07ba_odBoxOk 2
      ⟨4373, 4381, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_84 :
    m9aab_07ba_odBoxOk 2
      ⟨4381, 4389, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_85 :
    m9aab_07ba_odBoxOk 2
      ⟨4389, 4397, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_86 :
    m9aab_07ba_odBoxOk 2
      ⟨4397, 4405, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_87 :
    m9aab_07ba_odBoxOk 2
      ⟨4405, 4413, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_88 :
    m9aab_07ba_odBoxOk 2
      ⟨4413, 4421, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_89 :
    m9aab_07ba_odBoxOk 2
      ⟨4421, 4429, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_90 :
    m9aab_07ba_odBoxOk 2
      ⟨4429, 4437, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_91 :
    m9aab_07ba_odBoxOk 2
      ⟨4437, 4445, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_92 :
    m9aab_07ba_odBoxOk 2
      ⟨4445, 4453, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_93 :
    m9aab_07ba_odBoxOk 2
      ⟨4453, 4461, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_94 :
    m9aab_07ba_odBoxOk 2
      ⟨4461, 4469, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_95 :
    m9aab_07ba_odBoxOk 2
      ⟨4469, 4477, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_96 :
    m9aab_07ba_odBoxOk 2
      ⟨4477, 4485, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_97 :
    m9aab_07ba_odBoxOk 2
      ⟨4485, 4493, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_98 :
    m9aab_07ba_odBoxOk 2
      ⟨4493, 4501, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_99 :
    m9aab_07ba_odBoxOk 2
      ⟨4501, 4509, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_100 :
    m9aab_07ba_odBoxOk 2
      ⟨4509, 4517, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_101 :
    m9aab_07ba_odBoxOk 2
      ⟨4517, 4525, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_102 :
    m9aab_07ba_odBoxOk 2
      ⟨4525, 4533, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_103 :
    m9aab_07ba_odBoxOk 2
      ⟨4533, 4541, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_104 :
    m9aab_07ba_odBoxOk 2
      ⟨4541, 4549, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_105 :
    m9aab_07ba_odBoxOk 2
      ⟨4549, 4557, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_106 :
    m9aab_07ba_odBoxOk 2
      ⟨4557, 4565, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_107 :
    m9aab_07ba_odBoxOk 2
      ⟨4565, 4573, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_108 :
    m9aab_07ba_odBoxOk 2
      ⟨4573, 4581, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_109 :
    m9aab_07ba_odBoxOk 2
      ⟨4581, 4589, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_110 :
    m9aab_07ba_odBoxOk 2
      ⟨4589, 4597, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_111 :
    m9aab_07ba_odBoxOk 2
      ⟨4597, 4605, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_112 :
    m9aab_07ba_odBoxOk 2
      ⟨4605, 4613, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_113 :
    m9aab_07ba_odBoxOk 2
      ⟨4613, 4621, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_114 :
    m9aab_07ba_odBoxOk 2
      ⟨4621, 4629, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_115 :
    m9aab_07ba_odBoxOk 2
      ⟨4629, 4637, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_116 :
    m9aab_07ba_odBoxOk 2
      ⟨4637, 4645, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_117 :
    m9aab_07ba_odBoxOk 2
      ⟨4645, 4653, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_118 :
    m9aab_07ba_odBoxOk 2
      ⟨4653, 4661, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_119 :
    m9aab_07ba_odBoxOk 2
      ⟨4661, 4669, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_120 :
    m9aab_07ba_odBoxOk 2
      ⟨4669, 4677, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_121 :
    m9aab_07ba_odBoxOk 2
      ⟨4677, 4685, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_122 :
    m9aab_07ba_odBoxOk 2
      ⟨4685, 4693, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_123 :
    m9aab_07ba_odBoxOk 2
      ⟨4693, 4701, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_124 :
    m9aab_07ba_odBoxOk 2
      ⟨4701, 4717, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_125 :
    m9aab_07ba_odBoxOk 2
      ⟨4717, 4733, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_126 :
    m9aab_07ba_odBoxOk 2
      ⟨4733, 4749, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_127 :
    m9aab_07ba_odBoxOk 2
      ⟨4749, 4765, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_128 :
    m9aab_07ba_odBoxOk 2
      ⟨4765, 4781, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_129 :
    m9aab_07ba_odBoxOk 2
      ⟨4781, 4797, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_130 :
    m9aab_07ba_odBoxOk 2
      ⟨4797, 4813, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_131 :
    m9aab_07ba_odBoxOk 2
      ⟨4813, 4829, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_132 :
    m9aab_07ba_odBoxOk 2
      ⟨4829, 4845, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_133 :
    m9aab_07ba_odBoxOk 2
      ⟨4845, 4861, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_134 :
    m9aab_07ba_odBoxOk 2
      ⟨4861, 4877, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_135 :
    m9aab_07ba_odBoxOk 2
      ⟨4877, 4893, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_136 :
    m9aab_07ba_odBoxOk 2
      ⟨4893, 4909, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_137 :
    m9aab_07ba_odBoxOk 2
      ⟨4909, 4925, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_138 :
    m9aab_07ba_odBoxOk 2
      ⟨4925, 4941, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_139 :
    m9aab_07ba_odBoxOk 2
      ⟨4941, 4957, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_140 :
    m9aab_07ba_odBoxOk 2
      ⟨4957, 4973, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_141 :
    m9aab_07ba_odBoxOk 2
      ⟨4973, 4989, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_142 :
    m9aab_07ba_odBoxOk 2
      ⟨4989, 5005, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_143 :
    m9aab_07ba_odBoxOk 2
      ⟨5005, 5021, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_144 :
    m9aab_07ba_odBoxOk 2
      ⟨5021, 5037, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_145 :
    m9aab_07ba_odBoxOk 2
      ⟨5037, 5053, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_146 :
    m9aab_07ba_odBoxOk 2
      ⟨5053, 5069, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_147 :
    m9aab_07ba_odBoxOk 2
      ⟨5069, 5085, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_148 :
    m9aab_07ba_odBoxOk 2
      ⟨5085, 5117, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_149 :
    m9aab_07ba_odBoxOk 2
      ⟨5117, 5149, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_150 :
    m9aab_07ba_odBoxOk 2
      ⟨5149, 5181, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_151 :
    m9aab_07ba_odBoxOk 2
      ⟨5181, 5213, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_152 :
    m9aab_07ba_odBoxOk 2
      ⟨5213, 5245, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_153 :
    m9aab_07ba_odBoxOk 2
      ⟨5245, 5277, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_154 :
    m9aab_07ba_odBoxOk 2
      ⟨5277, 5309, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_155 :
    m9aab_07ba_odBoxOk 2
      ⟨5309, 5341, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_156 :
    m9aab_07ba_odBoxOk 2
      ⟨5341, 5373, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_157 :
    m9aab_07ba_odBoxOk 2
      ⟨5373, 5405, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_158 :
    m9aab_07ba_odBoxOk 2
      ⟨5405, 5437, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_159 :
    m9aab_07ba_odBoxOk 2
      ⟨5437, 5469, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_160 :
    m9aab_07ba_odBoxOk 2
      ⟨5469, 5501, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_161 :
    m9aab_07ba_odBoxOk 2
      ⟨5501, 5533, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od2_g0_162 :
    m9aab_07ba_odBoxOk 2
      ⟨5533, 5565, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private def m9aab_07ba_od2_g0_boxes_c0 : List OddFastBox :=
  [⟨3549, 3581, 1024, 45, 11, 1, true⟩, ⟨3581, 3613, 1024, 45, 12, 1, true⟩,
   ⟨3613, 3629, 1024, 45, 11, 1, false⟩, ⟨3629, 3645, 1024, 45, 12, 1, false⟩,
   ⟨3645, 3661, 1024, 45, 12, 1, false⟩, ⟨3661, 3677, 1024, 45, 12, 1, false⟩,
   ⟨3677, 3693, 1024, 45, 12, 1, false⟩, ⟨3693, 3709, 1024, 45, 12, 1, false⟩,
   ⟨3709, 3725, 1024, 45, 12, 1, false⟩, ⟨3725, 3741, 1024, 45, 13, 1, false⟩,
   ⟨3741, 3757, 1024, 45, 13, 1, false⟩, ⟨3757, 3773, 1024, 45, 13, 1, false⟩,
   ⟨3773, 3789, 1024, 45, 13, 1, false⟩, ⟨3789, 3805, 1024, 45, 14, 1, false⟩,
   ⟨3805, 3821, 1024, 45, 14, 1, false⟩, ⟨3821, 3837, 1024, 45, 15, 1, false⟩,
   ⟨3837, 3845, 1024, 45, 13, 1, false⟩, ⟨3845, 3853, 1024, 45, 13, 1, false⟩,
   ⟨3853, 3861, 1024, 45, 14, 1, false⟩, ⟨3861, 3869, 1024, 45, 14, 1, false⟩,
   ⟨3869, 3877, 1024, 45, 14, 1, false⟩, ⟨3877, 3885, 1024, 45, 14, 1, false⟩,
   ⟨3885, 3893, 1024, 45, 14, 1, false⟩, ⟨3893, 3901, 1024, 45, 14, 1, false⟩,
   ⟨3901, 3909, 1024, 45, 15, 1, false⟩, ⟨3909, 3917, 1024, 45, 15, 1, false⟩,
   ⟨3917, 3925, 1024, 45, 15, 1, false⟩, ⟨3925, 3933, 1024, 45, 15, 1, false⟩,
   ⟨3933, 3941, 1024, 45, 15, 1, false⟩, ⟨3941, 3949, 1024, 45, 15, 1, false⟩,
   ⟨3949, 3957, 1024, 45, 16, 1, false⟩, ⟨3957, 3965, 1024, 45, 16, 1, false⟩,
   ⟨3965, 3973, 1024, 45, 16, 1, false⟩, ⟨3973, 3981, 1024, 45, 16, 1, false⟩,
   ⟨3981, 3989, 1024, 45, 16, 1, false⟩, ⟨3989, 3997, 1024, 45, 15, 1, false⟩,
   ⟨3997, 4005, 1024, 45, 15, 1, false⟩, ⟨4005, 4013, 1024, 45, 15, 1, false⟩,
   ⟨4013, 4021, 1024, 45, 15, 1, false⟩, ⟨4021, 4029, 1024, 45, 15, 1, false⟩,
   ⟨4029, 4037, 1024, 45, 15, 1, false⟩, ⟨4037, 4045, 1024, 45, 15, 1, false⟩,
   ⟨4045, 4053, 1024, 45, 15, 1, false⟩, ⟨4053, 4061, 1024, 45, 15, 1, false⟩,
   ⟨4061, 4069, 1024, 45, 15, 1, false⟩, ⟨4069, 4077, 1024, 45, 14, 1, false⟩,
   ⟨4077, 4085, 1024, 45, 14, 1, false⟩, ⟨4085, 4093, 1024, 45, 14, 1, false⟩,
   ⟨4093, 4101, 1024, 45, 14, 1, false⟩, ⟨4101, 4109, 1024, 44, 14, 1, false⟩,
   ⟨4109, 4117, 1024, 44, 14, 1, false⟩, ⟨4117, 4125, 1024, 44, 14, 1, false⟩,
   ⟨4125, 4133, 1024, 44, 14, 1, false⟩, ⟨4133, 4141, 1024, 44, 14, 1, false⟩,
   ⟨4141, 4149, 1024, 44, 14, 1, false⟩, ⟨4149, 4157, 1024, 44, 14, 1, false⟩,
   ⟨4157, 4165, 1024, 44, 14, 1, false⟩, ⟨4165, 4173, 1024, 44, 14, 1, false⟩,
   ⟨4173, 4181, 1024, 44, 14, 1, false⟩, ⟨4181, 4189, 1024, 44, 14, 1, false⟩]
private def m9aab_07ba_od2_g0_boxes_c1 : List OddFastBox :=
  [⟨4189, 4197, 1024, 44, 14, 1, false⟩, ⟨4197, 4205, 1024, 44, 14, 1, false⟩,
   ⟨4205, 4213, 1024, 44, 14, 1, false⟩, ⟨4213, 4221, 1024, 44, 14, 1, false⟩,
   ⟨4221, 4229, 1024, 44, 14, 1, false⟩, ⟨4229, 4237, 1024, 44, 14, 1, false⟩,
   ⟨4237, 4245, 1024, 44, 14, 1, false⟩, ⟨4245, 4253, 1024, 44, 14, 1, false⟩,
   ⟨4253, 4261, 1024, 44, 14, 1, false⟩, ⟨4261, 4269, 1024, 44, 14, 1, false⟩,
   ⟨4269, 4277, 1024, 44, 14, 1, false⟩, ⟨4277, 4285, 1024, 44, 14, 1, false⟩,
   ⟨4285, 4293, 1024, 44, 14, 1, false⟩, ⟨4293, 4301, 1024, 44, 14, 1, false⟩,
   ⟨4301, 4309, 1024, 44, 14, 1, false⟩, ⟨4309, 4317, 1024, 44, 14, 1, false⟩,
   ⟨4317, 4325, 1024, 44, 14, 1, false⟩, ⟨4325, 4333, 1024, 44, 14, 1, false⟩,
   ⟨4333, 4341, 1024, 44, 14, 1, false⟩, ⟨4341, 4349, 1024, 44, 14, 1, false⟩,
   ⟨4349, 4357, 1024, 44, 14, 1, false⟩, ⟨4357, 4365, 1024, 44, 14, 1, false⟩,
   ⟨4365, 4373, 1024, 44, 14, 1, false⟩, ⟨4373, 4381, 1024, 44, 14, 1, false⟩,
   ⟨4381, 4389, 1024, 44, 14, 1, false⟩, ⟨4389, 4397, 1024, 44, 14, 1, false⟩,
   ⟨4397, 4405, 1024, 44, 14, 1, false⟩, ⟨4405, 4413, 1024, 44, 14, 1, false⟩,
   ⟨4413, 4421, 1024, 44, 14, 1, false⟩, ⟨4421, 4429, 1024, 44, 14, 1, false⟩,
   ⟨4429, 4437, 1024, 44, 14, 1, false⟩, ⟨4437, 4445, 1024, 44, 14, 1, false⟩,
   ⟨4445, 4453, 1024, 44, 14, 1, false⟩, ⟨4453, 4461, 1024, 44, 14, 1, false⟩,
   ⟨4461, 4469, 1024, 44, 14, 1, false⟩, ⟨4469, 4477, 1024, 44, 14, 1, false⟩,
   ⟨4477, 4485, 1024, 44, 14, 1, false⟩, ⟨4485, 4493, 1024, 44, 14, 1, false⟩,
   ⟨4493, 4501, 1024, 44, 14, 1, false⟩, ⟨4501, 4509, 1024, 44, 14, 1, false⟩,
   ⟨4509, 4517, 1024, 44, 15, 1, false⟩, ⟨4517, 4525, 1024, 44, 14, 1, false⟩,
   ⟨4525, 4533, 1024, 44, 14, 1, false⟩, ⟨4533, 4541, 1024, 44, 14, 1, false⟩,
   ⟨4541, 4549, 1024, 44, 14, 1, false⟩, ⟨4549, 4557, 1024, 44, 14, 1, false⟩,
   ⟨4557, 4565, 1024, 44, 14, 1, false⟩, ⟨4565, 4573, 1024, 44, 14, 1, false⟩,
   ⟨4573, 4581, 1024, 44, 14, 1, false⟩, ⟨4581, 4589, 1024, 44, 14, 1, false⟩,
   ⟨4589, 4597, 1024, 44, 14, 1, false⟩, ⟨4597, 4605, 1024, 44, 14, 1, false⟩,
   ⟨4605, 4613, 1024, 44, 14, 1, false⟩, ⟨4613, 4621, 1024, 44, 14, 1, false⟩,
   ⟨4621, 4629, 1024, 44, 14, 1, false⟩, ⟨4629, 4637, 1024, 44, 14, 1, false⟩,
   ⟨4637, 4645, 1024, 44, 13, 1, false⟩, ⟨4645, 4653, 1024, 44, 13, 1, false⟩,
   ⟨4653, 4661, 1024, 44, 13, 1, false⟩, ⟨4661, 4669, 1024, 44, 13, 1, false⟩]
private def m9aab_07ba_od2_g0_boxes_c2 : List OddFastBox :=
  [⟨4669, 4677, 1024, 44, 13, 1, false⟩, ⟨4677, 4685, 1024, 44, 13, 1, false⟩,
   ⟨4685, 4693, 1024, 44, 13, 1, false⟩, ⟨4693, 4701, 1024, 44, 13, 1, false⟩,
   ⟨4701, 4717, 1024, 44, 16, 1, false⟩, ⟨4717, 4733, 1024, 44, 15, 1, false⟩,
   ⟨4733, 4749, 1024, 44, 14, 1, false⟩, ⟨4749, 4765, 1024, 44, 14, 1, false⟩,
   ⟨4765, 4781, 1024, 44, 13, 1, false⟩, ⟨4781, 4797, 1024, 44, 13, 1, false⟩,
   ⟨4797, 4813, 1024, 44, 13, 1, false⟩, ⟨4813, 4829, 1024, 44, 13, 1, false⟩,
   ⟨4829, 4845, 1024, 44, 13, 1, false⟩, ⟨4845, 4861, 1024, 44, 13, 1, false⟩,
   ⟨4861, 4877, 1024, 44, 12, 1, false⟩, ⟨4877, 4893, 1024, 44, 12, 1, false⟩,
   ⟨4893, 4909, 1024, 44, 12, 1, false⟩, ⟨4909, 4925, 1024, 44, 12, 1, false⟩,
   ⟨4925, 4941, 1024, 44, 12, 1, false⟩, ⟨4941, 4957, 1024, 44, 12, 1, false⟩,
   ⟨4957, 4973, 1024, 44, 12, 1, false⟩, ⟨4973, 4989, 1024, 44, 12, 1, false⟩,
   ⟨4989, 5005, 1024, 44, 11, 1, false⟩, ⟨5005, 5021, 1024, 44, 11, 1, false⟩,
   ⟨5021, 5037, 1024, 44, 11, 1, false⟩, ⟨5037, 5053, 1024, 44, 11, 1, false⟩,
   ⟨5053, 5069, 1024, 44, 11, 1, false⟩, ⟨5069, 5085, 1024, 44, 11, 1, false⟩,
   ⟨5085, 5117, 1024, 44, 14, 1, false⟩, ⟨5117, 5149, 1024, 44, 13, 1, false⟩,
   ⟨5149, 5181, 1024, 43, 13, 1, false⟩, ⟨5181, 5213, 1024, 43, 12, 1, false⟩,
   ⟨5213, 5245, 1024, 43, 12, 1, false⟩, ⟨5245, 5277, 1024, 43, 12, 1, false⟩,
   ⟨5277, 5309, 1024, 43, 12, 1, false⟩, ⟨5309, 5341, 1024, 43, 11, 1, false⟩,
   ⟨5341, 5373, 1024, 43, 11, 1, false⟩, ⟨5373, 5405, 1024, 43, 11, 1, false⟩,
   ⟨5405, 5437, 1024, 43, 11, 1, false⟩, ⟨5437, 5469, 1024, 43, 11, 1, false⟩,
   ⟨5469, 5501, 1024, 43, 11, 1, false⟩, ⟨5501, 5533, 1024, 43, 11, 1, false⟩,
   ⟨5533, 5565, 1024, 43, 11, 1, false⟩]
private def m9aab_07ba_od2_g0_boxes : List OddFastBox :=
  m9aab_07ba_od2_g0_boxes_c0 ++ m9aab_07ba_od2_g0_boxes_c1 ++ m9aab_07ba_od2_g0_boxes_c2
private theorem m9aab_07ba_od2_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07ba_pPos m9aab_07ba_pNeg m9aab_07ba_pPosCol m9aab_07ba_pNegCol
      16528 16544 43870 43895 32000 2 48 1 5565 1024
      4189 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07ba_pPos m9aab_07ba_pNeg m9aab_07ba_pPosCol m9aab_07ba_pNegCol
      16528 16544 43870 43895 32000 2 48 1 5565 1024
      3549 1024 (m9aab_07ba_od2_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_59 <|
  hr
private theorem m9aab_07ba_od2_g0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07ba_pPos m9aab_07ba_pNeg m9aab_07ba_pPosCol m9aab_07ba_pNegCol
      16528 16544 43870 43895 32000 2 48 1 5565 1024
      4669 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07ba_pPos m9aab_07ba_pNeg m9aab_07ba_pPosCol m9aab_07ba_pNegCol
      16528 16544 43870 43895 32000 2 48 1 5565 1024
      4189 1024 (m9aab_07ba_od2_g0_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_83 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_84 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_85 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_86 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_87 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_88 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_89 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_90 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_91 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_92 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_93 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_94 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_95 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_96 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_97 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_98 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_99 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_100 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_101 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_102 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_103 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_104 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_105 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_106 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_107 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_108 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_109 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_110 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_111 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_112 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_113 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_114 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_115 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_116 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_117 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_118 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_119 <|
  hr
private theorem m9aab_07ba_od2_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07ba_pPos m9aab_07ba_pNeg m9aab_07ba_pPosCol m9aab_07ba_pNegCol
      16528 16544 43870 43895 32000 2 48 1 5565 1024
      4669 1024 m9aab_07ba_od2_g0_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_120 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_121 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_122 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_123 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_124 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_125 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_126 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_127 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_128 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_129 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_130 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_131 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_132 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_133 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_134 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_135 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_136 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_137 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_138 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_139 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_140 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_141 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_142 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_143 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_144 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_145 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_146 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_147 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_148 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_149 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_150 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_151 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_152 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_153 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_154 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_155 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_156 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_157 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_158 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_159 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_160 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_161 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od2_g0_162 <|
  checkOddSegFast_nil (by decide)
private theorem m9aab_07ba_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07ba_pPos m9aab_07ba_pNeg m9aab_07ba_pPosCol m9aab_07ba_pNegCol
      16528 16544 43870 43895 32000 2 48 1 5565 1024
      3549 1024 m9aab_07ba_od2_g0_boxes = true :=
  m9aab_07ba_od2_g0_ok_s0 <|
  m9aab_07ba_od2_g0_ok_s1 <|
  m9aab_07ba_od2_g0_ok_last

private theorem m9aab_07ba_od2_g0 :
    OnRect 16528 16544 43870 43895 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aab_07ba_alpha 48 1 2
        3549 1024 5565 1024) :=
  m9aab_07ba_gOddSeg 2 3549 1024 (by decide) 5565 1024 (by decide)
    m9aab_07ba_od2_g0_boxes rfl m9aab_07ba_od2_g0_ok

private theorem m9aab_07ba_od3_g0_0 :
    m9aab_07ba_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_1 :
    m9aab_07ba_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_2 :
    m9aab_07ba_odBoxOk 3
      ⟨130, 131, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_3 :
    m9aab_07ba_odBoxOk 3
      ⟨131, 132, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_4 :
    m9aab_07ba_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_5 :
    m9aab_07ba_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_6 :
    m9aab_07ba_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_7 :
    m9aab_07ba_odBoxOk 3
      ⟨135, 136, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_8 :
    m9aab_07ba_odBoxOk 3
      ⟨136, 137, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_9 :
    m9aab_07ba_odBoxOk 3
      ⟨137, 138, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_10 :
    m9aab_07ba_odBoxOk 3
      ⟨138, 139, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_11 :
    m9aab_07ba_odBoxOk 3
      ⟨278, 279, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_12 :
    m9aab_07ba_odBoxOk 3
      ⟨279, 280, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_13 :
    m9aab_07ba_odBoxOk 3
      ⟨280, 281, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_14 :
    m9aab_07ba_odBoxOk 3
      ⟨281, 282, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_15 :
    m9aab_07ba_odBoxOk 3
      ⟨282, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_16 :
    m9aab_07ba_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_17 :
    m9aab_07ba_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_18 :
    m9aab_07ba_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_19 :
    m9aab_07ba_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_20 :
    m9aab_07ba_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_21 :
    m9aab_07ba_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_22 :
    m9aab_07ba_odBoxOk 3
      ⟨577, 578, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_23 :
    m9aab_07ba_odBoxOk 3
      ⟨578, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_24 :
    m9aab_07ba_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_25 :
    m9aab_07ba_odBoxOk 3
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_26 :
    m9aab_07ba_odBoxOk 3
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_27 :
    m9aab_07ba_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_28 :
    m9aab_07ba_odBoxOk 3
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_29 :
    m9aab_07ba_odBoxOk 3
      ⟨584, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_30 :
    m9aab_07ba_odBoxOk 3
      ⟨585, 586, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_31 :
    m9aab_07ba_odBoxOk 3
      ⟨586, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_32 :
    m9aab_07ba_odBoxOk 3
      ⟨587, 588, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_33 :
    m9aab_07ba_odBoxOk 3
      ⟨588, 589, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_34 :
    m9aab_07ba_odBoxOk 3
      ⟨589, 590, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_35 :
    m9aab_07ba_odBoxOk 3
      ⟨590, 591, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_36 :
    m9aab_07ba_odBoxOk 3
      ⟨591, 592, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_37 :
    m9aab_07ba_odBoxOk 3
      ⟨592, 593, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_38 :
    m9aab_07ba_odBoxOk 3
      ⟨593, 594, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_39 :
    m9aab_07ba_odBoxOk 3
      ⟨594, 595, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_40 :
    m9aab_07ba_odBoxOk 3
      ⟨595, 596, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_41 :
    m9aab_07ba_odBoxOk 3
      ⟨596, 597, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_42 :
    m9aab_07ba_odBoxOk 3
      ⟨597, 598, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_43 :
    m9aab_07ba_odBoxOk 3
      ⟨598, 599, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_44 :
    m9aab_07ba_odBoxOk 3
      ⟨599, 600, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_45 :
    m9aab_07ba_odBoxOk 3
      ⟨300, 301, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_46 :
    m9aab_07ba_odBoxOk 3
      ⟨301, 302, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_47 :
    m9aab_07ba_odBoxOk 3
      ⟨302, 303, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_48 :
    m9aab_07ba_odBoxOk 3
      ⟨303, 304, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_49 :
    m9aab_07ba_odBoxOk 3
      ⟨304, 305, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_50 :
    m9aab_07ba_odBoxOk 3
      ⟨305, 306, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_51 :
    m9aab_07ba_odBoxOk 3
      ⟨306, 307, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_52 :
    m9aab_07ba_odBoxOk 3
      ⟨307, 308, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_53 :
    m9aab_07ba_odBoxOk 3
      ⟨308, 309, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_54 :
    m9aab_07ba_odBoxOk 3
      ⟨309, 310, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_55 :
    m9aab_07ba_odBoxOk 3
      ⟨310, 311, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_56 :
    m9aab_07ba_odBoxOk 3
      ⟨311, 312, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_57 :
    m9aab_07ba_odBoxOk 3
      ⟨312, 313, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_58 :
    m9aab_07ba_odBoxOk 3
      ⟨313, 314, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_59 :
    m9aab_07ba_odBoxOk 3
      ⟨314, 315, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_60 :
    m9aab_07ba_odBoxOk 3
      ⟨315, 316, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_61 :
    m9aab_07ba_odBoxOk 3
      ⟨316, 317, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_62 :
    m9aab_07ba_odBoxOk 3
      ⟨317, 318, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_63 :
    m9aab_07ba_odBoxOk 3
      ⟨318, 319, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_64 :
    m9aab_07ba_odBoxOk 3
      ⟨319, 320, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_65 :
    m9aab_07ba_odBoxOk 3
      ⟨320, 321, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_66 :
    m9aab_07ba_odBoxOk 3
      ⟨321, 322, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_67 :
    m9aab_07ba_odBoxOk 3
      ⟨322, 323, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_68 :
    m9aab_07ba_odBoxOk 3
      ⟨323, 324, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_69 :
    m9aab_07ba_odBoxOk 3
      ⟨324, 325, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_70 :
    m9aab_07ba_odBoxOk 3
      ⟨325, 326, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_71 :
    m9aab_07ba_odBoxOk 3
      ⟨326, 327, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_72 :
    m9aab_07ba_odBoxOk 3
      ⟨327, 328, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_73 :
    m9aab_07ba_odBoxOk 3
      ⟨328, 329, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_74 :
    m9aab_07ba_odBoxOk 3
      ⟨329, 330, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_75 :
    m9aab_07ba_odBoxOk 3
      ⟨330, 331, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_76 :
    m9aab_07ba_odBoxOk 3
      ⟨331, 332, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_77 :
    m9aab_07ba_odBoxOk 3
      ⟨332, 333, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_78 :
    m9aab_07ba_odBoxOk 3
      ⟨333, 334, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_79 :
    m9aab_07ba_odBoxOk 3
      ⟨334, 335, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_80 :
    m9aab_07ba_odBoxOk 3
      ⟨335, 336, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_81 :
    m9aab_07ba_odBoxOk 3
      ⟨336, 337, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_82 :
    m9aab_07ba_odBoxOk 3
      ⟨337, 338, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_83 :
    m9aab_07ba_odBoxOk 3
      ⟨169, 170, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_84 :
    m9aab_07ba_odBoxOk 3
      ⟨170, 171, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_85 :
    m9aab_07ba_odBoxOk 3
      ⟨171, 172, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_86 :
    m9aab_07ba_odBoxOk 3
      ⟨172, 173, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_87 :
    m9aab_07ba_odBoxOk 3
      ⟨173, 174, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od3_g0_88 :
    m9aab_07ba_odBoxOk 3
      ⟨174, 175, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private def m9aab_07ba_od3_g0_boxes_c0 : List OddFastBox :=
  [⟨128, 129, 32, 44, 14, 4, true⟩, ⟨129, 130, 32, 44, 13, 1, true⟩,
   ⟨130, 131, 32, 44, 13, 1, true⟩, ⟨131, 132, 32, 44, 13, 1, true⟩,
   ⟨132, 133, 32, 44, 12, 1, true⟩, ⟨133, 134, 32, 44, 12, 1, true⟩,
   ⟨134, 135, 32, 44, 13, 1, true⟩, ⟨135, 136, 32, 44, 13, 1, true⟩,
   ⟨136, 137, 32, 44, 13, 1, true⟩, ⟨137, 138, 32, 44, 14, 1, true⟩,
   ⟨138, 139, 32, 44, 15, 1, true⟩, ⟨278, 279, 64, 44, 12, 1, true⟩,
   ⟨279, 280, 64, 44, 12, 1, true⟩, ⟨280, 281, 64, 44, 13, 1, true⟩,
   ⟨281, 282, 64, 44, 13, 1, true⟩, ⟨282, 283, 64, 44, 13, 1, true⟩,
   ⟨283, 284, 64, 44, 13, 1, true⟩, ⟨284, 285, 64, 44, 13, 1, true⟩,
   ⟨285, 286, 64, 44, 13, 1, true⟩, ⟨286, 287, 64, 44, 13, 1, true⟩,
   ⟨287, 288, 64, 44, 14, 1, true⟩, ⟨576, 577, 128, 44, 13, 1, false⟩,
   ⟨577, 578, 128, 44, 13, 1, false⟩, ⟨578, 579, 128, 44, 13, 1, false⟩,
   ⟨579, 580, 128, 44, 13, 1, false⟩, ⟨580, 581, 128, 44, 13, 1, false⟩,
   ⟨581, 582, 128, 44, 13, 1, false⟩, ⟨582, 583, 128, 44, 13, 1, false⟩,
   ⟨583, 584, 128, 44, 13, 1, false⟩, ⟨584, 585, 128, 44, 13, 1, false⟩,
   ⟨585, 586, 128, 44, 13, 1, false⟩, ⟨586, 587, 128, 44, 13, 1, false⟩,
   ⟨587, 588, 128, 44, 13, 1, false⟩, ⟨588, 589, 128, 44, 13, 1, false⟩,
   ⟨589, 590, 128, 44, 13, 1, false⟩, ⟨590, 591, 128, 44, 13, 1, false⟩,
   ⟨591, 592, 128, 44, 13, 1, false⟩, ⟨592, 593, 128, 44, 13, 1, false⟩,
   ⟨593, 594, 128, 44, 13, 1, false⟩, ⟨594, 595, 128, 44, 13, 1, false⟩,
   ⟨595, 596, 128, 44, 13, 1, false⟩, ⟨596, 597, 128, 44, 13, 1, false⟩,
   ⟨597, 598, 128, 44, 13, 1, false⟩, ⟨598, 599, 128, 44, 13, 1, false⟩,
   ⟨599, 600, 128, 44, 13, 1, false⟩, ⟨300, 301, 64, 44, 16, 1, false⟩,
   ⟨301, 302, 64, 44, 15, 1, false⟩, ⟨302, 303, 64, 44, 15, 1, false⟩,
   ⟨303, 304, 64, 44, 14, 1, false⟩, ⟨304, 305, 64, 44, 14, 1, false⟩,
   ⟨305, 306, 64, 44, 14, 1, false⟩, ⟨306, 307, 64, 44, 14, 1, false⟩,
   ⟨307, 308, 64, 44, 14, 1, false⟩, ⟨308, 309, 64, 44, 14, 1, false⟩,
   ⟨309, 310, 64, 44, 14, 1, false⟩, ⟨310, 311, 64, 44, 14, 1, false⟩,
   ⟨311, 312, 64, 44, 14, 1, false⟩, ⟨312, 313, 64, 44, 14, 1, false⟩,
   ⟨313, 314, 64, 44, 14, 1, false⟩, ⟨314, 315, 64, 44, 14, 1, false⟩]
private def m9aab_07ba_od3_g0_boxes_c1 : List OddFastBox :=
  [⟨315, 316, 64, 44, 14, 1, false⟩, ⟨316, 317, 64, 44, 13, 1, false⟩,
   ⟨317, 318, 64, 44, 13, 1, false⟩, ⟨318, 319, 64, 44, 13, 1, false⟩,
   ⟨319, 320, 64, 44, 13, 1, false⟩, ⟨320, 321, 64, 43, 13, 1, false⟩,
   ⟨321, 322, 64, 43, 13, 1, false⟩, ⟨322, 323, 64, 43, 13, 1, false⟩,
   ⟨323, 324, 64, 43, 13, 1, false⟩, ⟨324, 325, 64, 43, 13, 1, false⟩,
   ⟨325, 326, 64, 43, 13, 1, false⟩, ⟨326, 327, 64, 43, 13, 1, false⟩,
   ⟨327, 328, 64, 43, 13, 1, false⟩, ⟨328, 329, 64, 43, 12, 1, false⟩,
   ⟨329, 330, 64, 43, 12, 1, false⟩, ⟨330, 331, 64, 43, 12, 1, false⟩,
   ⟨331, 332, 64, 43, 12, 1, false⟩, ⟨332, 333, 64, 43, 12, 1, false⟩,
   ⟨333, 334, 64, 43, 12, 1, false⟩, ⟨334, 335, 64, 43, 12, 1, false⟩,
   ⟨335, 336, 64, 43, 12, 1, false⟩, ⟨336, 337, 64, 43, 12, 1, false⟩,
   ⟨337, 338, 64, 43, 11, 1, false⟩, ⟨169, 170, 32, 43, 14, 1, false⟩,
   ⟨170, 171, 32, 43, 13, 1, false⟩, ⟨171, 172, 32, 43, 12, 1, false⟩,
   ⟨172, 173, 32, 43, 12, 1, false⟩, ⟨173, 174, 32, 43, 11, 1, false⟩,
   ⟨174, 175, 32, 43, 11, 1, false⟩]
private def m9aab_07ba_od3_g0_boxes : List OddFastBox :=
  m9aab_07ba_od3_g0_boxes_c0 ++ m9aab_07ba_od3_g0_boxes_c1
private theorem m9aab_07ba_od3_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07ba_pPos m9aab_07ba_pNeg m9aab_07ba_pPosCol m9aab_07ba_pNegCol
      16528 16544 43870 43895 32000 3 48 1 175 32
      315 64 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07ba_pPos m9aab_07ba_pNeg m9aab_07ba_pPosCol m9aab_07ba_pNegCol
      16528 16544 43870 43895 32000 3 48 1 175 32
      128 32 (m9aab_07ba_od3_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_59 <|
  hr
private theorem m9aab_07ba_od3_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07ba_pPos m9aab_07ba_pNeg m9aab_07ba_pPosCol m9aab_07ba_pNegCol
      16528 16544 43870 43895 32000 3 48 1 175 32
      315 64 m9aab_07ba_od3_g0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_83 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_84 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_85 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_86 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_87 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od3_g0_88 <|
  checkOddSegFast_nil (by decide)
private theorem m9aab_07ba_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07ba_pPos m9aab_07ba_pNeg m9aab_07ba_pPosCol m9aab_07ba_pNegCol
      16528 16544 43870 43895 32000 3 48 1 175 32
      128 32 m9aab_07ba_od3_g0_boxes = true :=
  m9aab_07ba_od3_g0_ok_s0 <|
  m9aab_07ba_od3_g0_ok_last

private theorem m9aab_07ba_od3_g0 :
    OnRect 16528 16544 43870 43895 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aab_07ba_alpha 48 1 3
        128 32 175 32) :=
  m9aab_07ba_gOddSeg 3 128 32 (by decide) 175 32 (by decide)
    m9aab_07ba_od3_g0_boxes rfl m9aab_07ba_od3_g0_ok

private theorem m9aab_07ba_od4_g0_0 :
    m9aab_07ba_odBoxOk 4
      ⟨6119, 6136, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od4_g0_1 :
    m9aab_07ba_odBoxOk 4
      ⟨6136, 6153, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od4_g0_2 :
    m9aab_07ba_odBoxOk 4
      ⟨6153, 6170, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od4_g0_3 :
    m9aab_07ba_odBoxOk 4
      ⟨6170, 6187, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od4_g0_4 :
    m9aab_07ba_odBoxOk 4
      ⟨6187, 6204, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od4_g0_5 :
    m9aab_07ba_odBoxOk 4
      ⟨12408, 12425, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od4_g0_6 :
    m9aab_07ba_odBoxOk 4
      ⟨12425, 12442, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od4_g0_7 :
    m9aab_07ba_odBoxOk 4
      ⟨12442, 12459, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od4_g0_8 :
    m9aab_07ba_odBoxOk 4
      ⟨12459, 12476, 2048, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od4_g0_9 :
    m9aab_07ba_odBoxOk 4
      ⟨24952, 24969, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od4_g0_10 :
    m9aab_07ba_odBoxOk 4
      ⟨24969, 24986, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od4_g0_11 :
    m9aab_07ba_odBoxOk 4
      ⟨24986, 25003, 4096, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od4_g0_12 :
    m9aab_07ba_odBoxOk 4
      ⟨25003, 25020, 4096, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od4_g0_13 :
    m9aab_07ba_odBoxOk 4
      ⟨25020, 25037, 4096, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od4_g0_14 :
    m9aab_07ba_odBoxOk 4
      ⟨25037, 25054, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od4_g0_15 :
    m9aab_07ba_odBoxOk 4
      ⟨25054, 25071, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od4_g0_16 :
    m9aab_07ba_odBoxOk 4
      ⟨25071, 25105, 4096, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od4_g0_17 :
    m9aab_07ba_odBoxOk 4
      ⟨25105, 25139, 4096, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od4_g0_18 :
    m9aab_07ba_odBoxOk 4
      ⟨25139, 25173, 4096, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od4_g0_19 :
    m9aab_07ba_odBoxOk 4
      ⟨25173, 25207, 4096, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od4_g0_20 :
    m9aab_07ba_odBoxOk 4
      ⟨25207, 25275, 4096, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od4_g0_21 :
    m9aab_07ba_odBoxOk 4
      ⟨25275, 25343, 4096, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od4_g0_22 :
    m9aab_07ba_odBoxOk 4
      ⟨25343, 25411, 4096, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od4_g0_23 :
    m9aab_07ba_odBoxOk 4
      ⟨25411, 25479, 4096, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od4_g0_24 :
    m9aab_07ba_odBoxOk 4
      ⟨25479, 25564, 4096, 42, 11, 1, false⟩ = true := by
  decide +kernel
private def m9aab_07ba_od4_g0_boxes : List OddFastBox :=
  [⟨6119, 6136, 1024, 43, 11, 1, false⟩, ⟨6136, 6153, 1024, 43, 11, 1, false⟩,
   ⟨6153, 6170, 1024, 42, 11, 1, false⟩, ⟨6170, 6187, 1024, 42, 12, 1, false⟩,
   ⟨6187, 6204, 1024, 42, 13, 1, false⟩, ⟨12408, 12425, 2048, 42, 12, 1, false⟩,
   ⟨12425, 12442, 2048, 42, 13, 1, false⟩, ⟨12442, 12459, 2048, 42, 13, 1, false⟩,
   ⟨12459, 12476, 2048, 42, 15, 1, false⟩, ⟨24952, 24969, 4096, 48, 14, 1, false⟩,
   ⟨24969, 24986, 4096, 48, 14, 1, false⟩, ⟨24986, 25003, 4096, 48, 15, 1, false⟩,
   ⟨25003, 25020, 4096, 48, 15, 1, false⟩, ⟨25020, 25037, 4096, 48, 15, 1, false⟩,
   ⟨25037, 25054, 4096, 48, 14, 1, false⟩, ⟨25054, 25071, 4096, 48, 14, 1, false⟩,
   ⟨25071, 25105, 4096, 42, 15, 1, false⟩, ⟨25105, 25139, 4096, 42, 13, 1, false⟩,
   ⟨25139, 25173, 4096, 42, 13, 1, false⟩, ⟨25173, 25207, 4096, 42, 12, 1, false⟩,
   ⟨25207, 25275, 4096, 42, 13, 1, false⟩, ⟨25275, 25343, 4096, 42, 12, 1, false⟩,
   ⟨25343, 25411, 4096, 42, 11, 1, false⟩, ⟨25411, 25479, 4096, 42, 11, 1, false⟩,
   ⟨25479, 25564, 4096, 42, 11, 1, false⟩]
private theorem m9aab_07ba_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07ba_pPos m9aab_07ba_pNeg m9aab_07ba_pPosCol m9aab_07ba_pNegCol
      16528 16544 43870 43895 32000 4 48 1 25564 4096 6119 1024 m9aab_07ba_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od4_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od4_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od4_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od4_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od4_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od4_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od4_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od4_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od4_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od4_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od4_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od4_g0_24 <|
  checkOddSegFast_nil (by decide)

private theorem m9aab_07ba_od4_g0 :
    OnRect 16528 16544 43870 43895 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aab_07ba_alpha 48 1 4
        6119 1024 25564 4096) :=
  m9aab_07ba_gOddSeg 4 6119 1024 (by decide) 25564 4096 (by decide)
    m9aab_07ba_od4_g0_boxes rfl m9aab_07ba_od4_g0_ok

private theorem m9aab_07ba_od5_g0_0 :
    m9aab_07ba_odBoxOk 5
      ⟨6403, 6435, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_1 :
    m9aab_07ba_odBoxOk 5
      ⟨6435, 6451, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_2 :
    m9aab_07ba_odBoxOk 5
      ⟨6451, 6467, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_3 :
    m9aab_07ba_odBoxOk 5
      ⟨6467, 6483, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_4 :
    m9aab_07ba_odBoxOk 5
      ⟨6483, 6499, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_5 :
    m9aab_07ba_odBoxOk 5
      ⟨6499, 6515, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_6 :
    m9aab_07ba_odBoxOk 5
      ⟨6515, 6531, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_7 :
    m9aab_07ba_odBoxOk 5
      ⟨6531, 6547, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_8 :
    m9aab_07ba_odBoxOk 5
      ⟨6547, 6563, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_9 :
    m9aab_07ba_odBoxOk 5
      ⟨6563, 6579, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_10 :
    m9aab_07ba_odBoxOk 5
      ⟨6579, 6595, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_11 :
    m9aab_07ba_odBoxOk 5
      ⟨6595, 6611, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_12 :
    m9aab_07ba_odBoxOk 5
      ⟨6611, 6627, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_13 :
    m9aab_07ba_odBoxOk 5
      ⟨6627, 6643, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_14 :
    m9aab_07ba_odBoxOk 5
      ⟨6643, 6659, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_15 :
    m9aab_07ba_odBoxOk 5
      ⟨6659, 6675, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_16 :
    m9aab_07ba_odBoxOk 5
      ⟨6675, 6691, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_17 :
    m9aab_07ba_odBoxOk 5
      ⟨6691, 6707, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_18 :
    m9aab_07ba_odBoxOk 5
      ⟨6707, 6723, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_19 :
    m9aab_07ba_odBoxOk 5
      ⟨6723, 6739, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_20 :
    m9aab_07ba_odBoxOk 5
      ⟨6739, 6755, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_21 :
    m9aab_07ba_odBoxOk 5
      ⟨6755, 6771, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_22 :
    m9aab_07ba_odBoxOk 5
      ⟨6771, 6787, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_23 :
    m9aab_07ba_odBoxOk 5
      ⟨6787, 6819, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_24 :
    m9aab_07ba_odBoxOk 5
      ⟨6819, 6851, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_25 :
    m9aab_07ba_odBoxOk 5
      ⟨6851, 6883, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_26 :
    m9aab_07ba_odBoxOk 5
      ⟨6883, 6915, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_27 :
    m9aab_07ba_odBoxOk 5
      ⟨6915, 6931, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_28 :
    m9aab_07ba_odBoxOk 5
      ⟨6931, 6947, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_29 :
    m9aab_07ba_odBoxOk 5
      ⟨6947, 6963, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_30 :
    m9aab_07ba_odBoxOk 5
      ⟨6963, 6979, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_31 :
    m9aab_07ba_odBoxOk 5
      ⟨6979, 6995, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_32 :
    m9aab_07ba_odBoxOk 5
      ⟨6995, 7011, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_33 :
    m9aab_07ba_odBoxOk 5
      ⟨7011, 7027, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_34 :
    m9aab_07ba_odBoxOk 5
      ⟨7027, 7043, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_35 :
    m9aab_07ba_odBoxOk 5
      ⟨7043, 7059, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_36 :
    m9aab_07ba_odBoxOk 5
      ⟨7059, 7075, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_37 :
    m9aab_07ba_odBoxOk 5
      ⟨7075, 7091, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_38 :
    m9aab_07ba_odBoxOk 5
      ⟨7091, 7107, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_39 :
    m9aab_07ba_odBoxOk 5
      ⟨7107, 7123, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_40 :
    m9aab_07ba_odBoxOk 5
      ⟨7123, 7139, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_41 :
    m9aab_07ba_odBoxOk 5
      ⟨7139, 7155, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_42 :
    m9aab_07ba_odBoxOk 5
      ⟨7155, 7163, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_43 :
    m9aab_07ba_odBoxOk 5
      ⟨7163, 7171, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_44 :
    m9aab_07ba_odBoxOk 5
      ⟨7171, 7179, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_45 :
    m9aab_07ba_odBoxOk 5
      ⟨7179, 7187, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_46 :
    m9aab_07ba_odBoxOk 5
      ⟨7187, 7195, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_47 :
    m9aab_07ba_odBoxOk 5
      ⟨7195, 7203, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_48 :
    m9aab_07ba_odBoxOk 5
      ⟨7203, 7211, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_49 :
    m9aab_07ba_odBoxOk 5
      ⟨7211, 7219, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_50 :
    m9aab_07ba_odBoxOk 5
      ⟨7219, 7227, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_51 :
    m9aab_07ba_odBoxOk 5
      ⟨7227, 7235, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_52 :
    m9aab_07ba_odBoxOk 5
      ⟨7235, 7243, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_53 :
    m9aab_07ba_odBoxOk 5
      ⟨7243, 7251, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_54 :
    m9aab_07ba_odBoxOk 5
      ⟨7251, 7259, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_55 :
    m9aab_07ba_odBoxOk 5
      ⟨7259, 7267, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_56 :
    m9aab_07ba_odBoxOk 5
      ⟨7267, 7275, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_57 :
    m9aab_07ba_odBoxOk 5
      ⟨7275, 7291, 1024, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_58 :
    m9aab_07ba_odBoxOk 5
      ⟨7291, 7307, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_59 :
    m9aab_07ba_odBoxOk 5
      ⟨7307, 7323, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_60 :
    m9aab_07ba_odBoxOk 5
      ⟨7323, 7339, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_61 :
    m9aab_07ba_odBoxOk 5
      ⟨7339, 7355, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_62 :
    m9aab_07ba_odBoxOk 5
      ⟨7355, 7371, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_63 :
    m9aab_07ba_odBoxOk 5
      ⟨7371, 7387, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od5_g0_64 :
    m9aab_07ba_odBoxOk 5
      ⟨7387, 7411, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private def m9aab_07ba_od5_g0_boxes : List OddFastBox :=
  [⟨6403, 6435, 1024, 42, 14, 1, true⟩, ⟨6435, 6451, 1024, 42, 12, 1, true⟩,
   ⟨6451, 6467, 1024, 42, 12, 1, true⟩, ⟨6467, 6483, 1024, 42, 12, 1, true⟩,
   ⟨6483, 6499, 1024, 42, 12, 1, true⟩, ⟨6499, 6515, 1024, 42, 12, 1, true⟩,
   ⟨6515, 6531, 1024, 42, 13, 1, true⟩, ⟨6531, 6547, 1024, 42, 12, 1, true⟩,
   ⟨6547, 6563, 1024, 42, 12, 1, true⟩, ⟨6563, 6579, 1024, 42, 12, 1, true⟩,
   ⟨6579, 6595, 1024, 42, 12, 1, true⟩, ⟨6595, 6611, 1024, 42, 12, 1, true⟩,
   ⟨6611, 6627, 1024, 42, 12, 1, true⟩, ⟨6627, 6643, 1024, 42, 11, 1, true⟩,
   ⟨6643, 6659, 1024, 42, 11, 1, true⟩, ⟨6659, 6675, 1024, 42, 12, 1, false⟩,
   ⟨6675, 6691, 1024, 42, 11, 1, false⟩, ⟨6691, 6707, 1024, 42, 11, 1, false⟩,
   ⟨6707, 6723, 1024, 42, 11, 1, false⟩, ⟨6723, 6739, 1024, 42, 11, 1, false⟩,
   ⟨6739, 6755, 1024, 42, 11, 1, false⟩, ⟨6755, 6771, 1024, 42, 11, 1, false⟩,
   ⟨6771, 6787, 1024, 42, 11, 1, false⟩, ⟨6787, 6819, 1024, 42, 14, 1, false⟩,
   ⟨6819, 6851, 1024, 42, 13, 1, false⟩, ⟨6851, 6883, 1024, 42, 13, 1, false⟩,
   ⟨6883, 6915, 1024, 42, 13, 1, false⟩, ⟨6915, 6931, 1024, 42, 11, 1, false⟩,
   ⟨6931, 6947, 1024, 42, 11, 1, false⟩, ⟨6947, 6963, 1024, 42, 11, 1, false⟩,
   ⟨6963, 6979, 1024, 42, 11, 1, false⟩, ⟨6979, 6995, 1024, 42, 11, 1, false⟩,
   ⟨6995, 7011, 1024, 42, 11, 1, false⟩, ⟨7011, 7027, 1024, 42, 11, 1, false⟩,
   ⟨7027, 7043, 1024, 42, 11, 1, false⟩, ⟨7043, 7059, 1024, 42, 11, 1, false⟩,
   ⟨7059, 7075, 1024, 42, 12, 1, false⟩, ⟨7075, 7091, 1024, 42, 12, 1, false⟩,
   ⟨7091, 7107, 1024, 42, 12, 1, false⟩, ⟨7107, 7123, 1024, 42, 12, 1, false⟩,
   ⟨7123, 7139, 1024, 42, 13, 1, false⟩, ⟨7139, 7155, 1024, 42, 14, 1, false⟩,
   ⟨7155, 7163, 1024, 42, 12, 1, false⟩, ⟨7163, 7171, 1024, 42, 12, 1, false⟩,
   ⟨7171, 7179, 1024, 41, 12, 1, false⟩, ⟨7179, 7187, 1024, 41, 13, 1, false⟩,
   ⟨7187, 7195, 1024, 41, 13, 1, false⟩, ⟨7195, 7203, 1024, 41, 13, 1, false⟩,
   ⟨7203, 7211, 1024, 41, 14, 1, false⟩, ⟨7211, 7219, 1024, 41, 14, 1, false⟩,
   ⟨7219, 7227, 1024, 41, 14, 1, false⟩, ⟨7227, 7235, 1024, 41, 14, 1, false⟩,
   ⟨7235, 7243, 1024, 41, 13, 1, false⟩, ⟨7243, 7251, 1024, 41, 13, 1, false⟩,
   ⟨7251, 7259, 1024, 41, 13, 1, false⟩, ⟨7259, 7267, 1024, 41, 12, 1, false⟩,
   ⟨7267, 7275, 1024, 41, 12, 1, false⟩, ⟨7275, 7291, 1024, 41, 15, 1, false⟩,
   ⟨7291, 7307, 1024, 41, 13, 1, false⟩, ⟨7307, 7323, 1024, 41, 12, 1, false⟩,
   ⟨7323, 7339, 1024, 41, 12, 1, false⟩, ⟨7339, 7355, 1024, 41, 11, 1, false⟩,
   ⟨7355, 7371, 1024, 41, 11, 1, false⟩, ⟨7371, 7387, 1024, 41, 11, 1, false⟩,
   ⟨7387, 7411, 1024, 41, 11, 1, false⟩]
private theorem m9aab_07ba_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07ba_pPos m9aab_07ba_pNeg m9aab_07ba_pPosCol m9aab_07ba_pNegCol
      16528 16544 43870 43895 32000 5 48 1 7411 1024 6403 1024 m9aab_07ba_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od5_g0_64 <|
  checkOddSegFast_nil (by decide)

private theorem m9aab_07ba_od5_g0 :
    OnRect 16528 16544 43870 43895 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aab_07ba_alpha 48 1 5
        6403 1024 7411 1024) :=
  m9aab_07ba_gOddSeg 5 6403 1024 (by decide) 7411 1024 (by decide)
    m9aab_07ba_od5_g0_boxes rfl m9aab_07ba_od5_g0_ok

private theorem m9aab_07ba_od6_g0_0 :
    m9aab_07ba_odBoxOk 6
      ⟨7789, 7801, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od6_g0_1 :
    m9aab_07ba_odBoxOk 6
      ⟨7801, 7813, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od6_g0_2 :
    m9aab_07ba_odBoxOk 6
      ⟨7813, 7825, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od6_g0_3 :
    m9aab_07ba_odBoxOk 6
      ⟨7825, 7837, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od6_g0_4 :
    m9aab_07ba_odBoxOk 6
      ⟨7837, 7849, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od6_g0_5 :
    m9aab_07ba_odBoxOk 6
      ⟨7849, 7855, 1024, 47, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od6_g0_6 :
    m9aab_07ba_odBoxOk 6
      ⟨7855, 7861, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od6_g0_7 :
    m9aab_07ba_odBoxOk 6
      ⟨7861, 7867, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od6_g0_8 :
    m9aab_07ba_odBoxOk 6
      ⟨7867, 7873, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od6_g0_9 :
    m9aab_07ba_odBoxOk 6
      ⟨7873, 7879, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od6_g0_10 :
    m9aab_07ba_odBoxOk 6
      ⟨7879, 7885, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od6_g0_11 :
    m9aab_07ba_odBoxOk 6
      ⟨7885, 7891, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od6_g0_12 :
    m9aab_07ba_odBoxOk 6
      ⟨7891, 7897, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od6_g0_13 :
    m9aab_07ba_odBoxOk 6
      ⟨7897, 7903, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od6_g0_14 :
    m9aab_07ba_odBoxOk 6
      ⟨7903, 7909, 1024, 47, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od6_g0_15 :
    m9aab_07ba_odBoxOk 6
      ⟨7909, 7921, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od6_g0_16 :
    m9aab_07ba_odBoxOk 6
      ⟨7921, 7933, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od6_g0_17 :
    m9aab_07ba_odBoxOk 6
      ⟨7933, 7945, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od6_g0_18 :
    m9aab_07ba_odBoxOk 6
      ⟨7945, 7957, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od6_g0_19 :
    m9aab_07ba_odBoxOk 6
      ⟨7957, 7969, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od6_g0_20 :
    m9aab_07ba_odBoxOk 6
      ⟨7969, 7981, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private def m9aab_07ba_od6_g0_boxes : List OddFastBox :=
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
   ⟨7969, 7981, 1024, 41, 11, 1, false⟩]
private theorem m9aab_07ba_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07ba_pPos m9aab_07ba_pNeg m9aab_07ba_pPosCol m9aab_07ba_pNegCol
      16528 16544 43870 43895 32000 6 48 1 7981 1024 7789 1024 m9aab_07ba_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od6_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od6_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od6_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od6_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od6_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od6_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od6_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od6_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od6_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od6_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od6_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od6_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od6_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od6_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od6_g0_20 <|
  checkOddSegFast_nil (by decide)

private theorem m9aab_07ba_od6_g0 :
    OnRect 16528 16544 43870 43895 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aab_07ba_alpha 48 1 6
        7789 1024 7981 1024) :=
  m9aab_07ba_gOddSeg 6 7789 1024 (by decide) 7981 1024 (by decide)
    m9aab_07ba_od6_g0_boxes rfl m9aab_07ba_od6_g0_ok

private theorem m9aab_07ba_od7_g0_0 :
    m9aab_07ba_odBoxOk 7
      ⟨8981, 9001, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od7_g0_1 :
    m9aab_07ba_odBoxOk 7
      ⟨9001, 9021, 1024, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od7_g0_2 :
    m9aab_07ba_odBoxOk 7
      ⟨9021, 9031, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od7_g0_3 :
    m9aab_07ba_odBoxOk 7
      ⟨9031, 9041, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od7_g0_4 :
    m9aab_07ba_odBoxOk 7
      ⟨9041, 9051, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od7_g0_5 :
    m9aab_07ba_odBoxOk 7
      ⟨9051, 9061, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od7_g0_6 :
    m9aab_07ba_odBoxOk 7
      ⟨9061, 9071, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od7_g0_7 :
    m9aab_07ba_odBoxOk 7
      ⟨9071, 9081, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od7_g0_8 :
    m9aab_07ba_odBoxOk 7
      ⟨9081, 9091, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od7_g0_9 :
    m9aab_07ba_odBoxOk 7
      ⟨9091, 9111, 1024, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od7_g0_10 :
    m9aab_07ba_odBoxOk 7
      ⟨9111, 9126, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od7_g0_11 :
    m9aab_07ba_odBoxOk 7
      ⟨9126, 9141, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private def m9aab_07ba_od7_g0_boxes : List OddFastBox :=
  [⟨8981, 9001, 1024, 40, 12, 1, false⟩, ⟨9001, 9021, 1024, 40, 14, 1, false⟩,
   ⟨9021, 9031, 1024, 40, 11, 1, false⟩, ⟨9031, 9041, 1024, 40, 12, 1, false⟩,
   ⟨9041, 9051, 1024, 40, 12, 1, false⟩, ⟨9051, 9061, 1024, 40, 12, 1, false⟩,
   ⟨9061, 9071, 1024, 40, 12, 1, false⟩, ⟨9071, 9081, 1024, 40, 12, 1, false⟩,
   ⟨9081, 9091, 1024, 40, 11, 1, false⟩, ⟨9091, 9111, 1024, 40, 13, 1, false⟩,
   ⟨9111, 9126, 1024, 40, 11, 1, false⟩, ⟨9126, 9141, 1024, 40, 10, 1, false⟩]
private theorem m9aab_07ba_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07ba_pPos m9aab_07ba_pNeg m9aab_07ba_pPosCol m9aab_07ba_pNegCol
      16528 16544 43870 43895 32000 7 48 1 9141 1024 8981 1024 m9aab_07ba_od7_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od7_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od7_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od7_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od7_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od7_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od7_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od7_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od7_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od7_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od7_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od7_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od7_g0_11 <|
  checkOddSegFast_nil (by decide)

private theorem m9aab_07ba_od7_g0 :
    OnRect 16528 16544 43870 43895 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aab_07ba_alpha 48 1 7
        8981 1024 9141 1024) :=
  m9aab_07ba_gOddSeg 7 8981 1024 (by decide) 9141 1024 (by decide)
    m9aab_07ba_od7_g0_boxes rfl m9aab_07ba_od7_g0_ok

private theorem m9aab_07ba_od8_g0_0 :
    m9aab_07ba_odBoxOk 8
      ⟨10383, 10397, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od8_g0_1 :
    m9aab_07ba_odBoxOk 8
      ⟨10397, 10411, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od8_g0_2 :
    m9aab_07ba_odBoxOk 8
      ⟨10411, 10425, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od8_g0_3 :
    m9aab_07ba_odBoxOk 8
      ⟨10425, 10439, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od8_g0_4 :
    m9aab_07ba_odBoxOk 8
      ⟨10439, 10453, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od8_g0_5 :
    m9aab_07ba_odBoxOk 8
      ⟨10453, 10467, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od8_g0_6 :
    m9aab_07ba_odBoxOk 8
      ⟨10467, 10481, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07ba_od8_g0_7 :
    m9aab_07ba_odBoxOk 8
      ⟨10481, 10495, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private def m9aab_07ba_od8_g0_boxes : List OddFastBox :=
  [⟨10383, 10397, 1024, 38, 10, 1, false⟩, ⟨10397, 10411, 1024, 38, 10, 1, false⟩,
   ⟨10411, 10425, 1024, 38, 10, 1, false⟩, ⟨10425, 10439, 1024, 38, 10, 1, false⟩,
   ⟨10439, 10453, 1024, 38, 10, 1, false⟩, ⟨10453, 10467, 1024, 38, 10, 1, false⟩,
   ⟨10467, 10481, 1024, 38, 10, 1, false⟩, ⟨10481, 10495, 1024, 38, 9, 1, false⟩]
private theorem m9aab_07ba_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_07ba_pPos m9aab_07ba_pNeg m9aab_07ba_pPosCol m9aab_07ba_pNegCol
      16528 16544 43870 43895 32000 8 48 1 10495 1024 10383 1024 m9aab_07ba_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od8_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od8_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od8_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od8_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od8_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od8_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_07ba_od8_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9aab_07ba_od8_g0 :
    OnRect 16528 16544 43870 43895 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aab_07ba_alpha 48 1 8
        10383 1024 10495 1024) :=
  m9aab_07ba_gOddSeg 8 10383 1024 (by decide) 10495 1024 (by decide)
    m9aab_07ba_od8_g0_boxes rfl m9aab_07ba_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
