/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAB00aCore

/-!
# Tile-level gap boxes for `m9aab_00a` (windows the parent `pcp029` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m9aab_00a_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m9aab_00a_m11 m9aab_00a_m12 m9aab_00a_m22
      m9aab_00a_m11Col m9aab_00a_m12Col m9aab_00a_m22Col
      m9aab_00a_hsI m9aab_00a_hσI m9aab_00a_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 8240 8248 21860 21885 16000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aab_00a_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9aab_00a_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m9aab_00a_m11 m9aab_00a_m12 m9aab_00a_m22
    m9aab_00a_m11Col m9aab_00a_m12Col m9aab_00a_m22Col
    (by decide) (by decide) (by decide) m9aab_00a_mat_ok
    m9aab_00a_m11Col_ok m9aab_00a_m12Col_ok m9aab_00a_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m9aab_00a_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m9aab_00a_pPos m9aab_00a_pNeg
      m9aab_00a_pPosCol m9aab_00a_pNegCol
      8240 8248 21860 21885 16000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 8240 8248 21860 21885 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aab_00a_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m9aab_00a_δ0I.Mem s35_scale
      (((21860 + 21885 - (8240 + 8248) : ℤ) : ℝ) / ((2 * 16000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m9aab_00a_hδI.Mem s35_scale
      (((21885 - 21860 + (8248 - 8240) : ℤ) : ℝ) / ((2 * 16000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9aab_00a_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9aab_00a_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m9aab_00a_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m9aab_00a_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9aab_00a_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m9aab_00a_psi_ok
    m9aab_00a_pPosCol_ok m9aab_00a_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m9aab_00a_ev0_g0_0 :
    m9aab_00a_evBoxOk 0
      ⟨192, 193, 64, 23, 7, 1⟩ = true := by
  decide +kernel
private def m9aab_00a_ev0_g0_boxes : List EvenFastBox :=
  [⟨192, 193, 64, 23, 7, 1⟩]
private theorem m9aab_00a_ev0_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9aab_00a_m11 m9aab_00a_m12 m9aab_00a_m22
      m9aab_00a_m11Col m9aab_00a_m12Col m9aab_00a_m22Col
      m9aab_00a_hsI m9aab_00a_hσI m9aab_00a_heI
      0 48 1 193 64 192 64 m9aab_00a_ev0_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9aab_00a_ev0_g0_0 <|
  checkEvenSegFast_nil (by decide)

private theorem m9aab_00a_ev0_g0 :
    OnRect 8240 8248 21860 21885 16000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aab_00a_alpha 48 1 0
        192 64 193 64) :=
  m9aab_00a_gEvenSeg 0 192 64 (by decide) 193 64 (by decide)
    m9aab_00a_ev0_g0_boxes rfl m9aab_00a_ev0_g0_ok

private theorem m9aab_00a_ev2_g0_0 :
    m9aab_00a_evBoxOk 2
      ⟨384, 385, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_00a_ev2_g0_1 :
    m9aab_00a_evBoxOk 2
      ⟨385, 386, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private def m9aab_00a_ev2_g0_boxes : List EvenFastBox :=
  [⟨384, 385, 128, 23, 7, 1⟩, ⟨385, 386, 128, 23, 7, 1⟩]
private theorem m9aab_00a_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9aab_00a_m11 m9aab_00a_m12 m9aab_00a_m22
      m9aab_00a_m11Col m9aab_00a_m12Col m9aab_00a_m22Col
      m9aab_00a_hsI m9aab_00a_hσI m9aab_00a_heI
      2 48 1 386 128 384 128 m9aab_00a_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9aab_00a_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_00a_ev2_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem m9aab_00a_ev2_g0 :
    OnRect 8240 8248 21860 21885 16000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aab_00a_alpha 48 1 2
        384 128 386 128) :=
  m9aab_00a_gEvenSeg 2 384 128 (by decide) 386 128 (by decide)
    m9aab_00a_ev2_g0_boxes rfl m9aab_00a_ev2_g0_ok

private theorem m9aab_00a_ev2_g1_0 :
    m9aab_00a_evBoxOk 2
      ⟨5643, 5651, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_00a_ev2_g1_1 :
    m9aab_00a_evBoxOk 2
      ⟨5651, 5659, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_00a_ev2_g1_2 :
    m9aab_00a_evBoxOk 2
      ⟨5659, 5667, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_00a_ev2_g1_3 :
    m9aab_00a_evBoxOk 2
      ⟨5667, 5675, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_00a_ev2_g1_4 :
    m9aab_00a_evBoxOk 2
      ⟨5675, 5683, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_00a_ev2_g1_5 :
    m9aab_00a_evBoxOk 2
      ⟨5683, 5691, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_00a_ev2_g1_6 :
    m9aab_00a_evBoxOk 2
      ⟨5691, 5699, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_00a_ev2_g1_7 :
    m9aab_00a_evBoxOk 2
      ⟨5699, 5707, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_00a_ev2_g1_8 :
    m9aab_00a_evBoxOk 2
      ⟨5707, 5715, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_00a_ev2_g1_9 :
    m9aab_00a_evBoxOk 2
      ⟨5715, 5723, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_00a_ev2_g1_10 :
    m9aab_00a_evBoxOk 2
      ⟨5723, 5731, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_00a_ev2_g1_11 :
    m9aab_00a_evBoxOk 2
      ⟨5731, 5739, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_00a_ev2_g1_12 :
    m9aab_00a_evBoxOk 2
      ⟨5739, 5747, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_00a_ev2_g1_13 :
    m9aab_00a_evBoxOk 2
      ⟨5747, 5755, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_00a_ev2_g1_14 :
    m9aab_00a_evBoxOk 2
      ⟨5755, 5763, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aab_00a_ev2_g1_15 :
    m9aab_00a_evBoxOk 2
      ⟨5763, 5771, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private def m9aab_00a_ev2_g1_boxes : List EvenFastBox :=
  [⟨5643, 5651, 1024, 22, 7, 1⟩, ⟨5651, 5659, 1024, 22, 7, 1⟩, ⟨5659, 5667, 1024, 22, 7, 1⟩,
   ⟨5667, 5675, 1024, 22, 7, 1⟩, ⟨5675, 5683, 1024, 22, 7, 1⟩, ⟨5683, 5691, 1024, 22, 7, 1⟩,
   ⟨5691, 5699, 1024, 22, 7, 1⟩, ⟨5699, 5707, 1024, 22, 7, 1⟩, ⟨5707, 5715, 1024, 22, 7, 1⟩,
   ⟨5715, 5723, 1024, 22, 7, 1⟩, ⟨5723, 5731, 1024, 22, 7, 1⟩, ⟨5731, 5739, 1024, 22, 7, 1⟩,
   ⟨5739, 5747, 1024, 22, 7, 1⟩, ⟨5747, 5755, 1024, 22, 7, 1⟩, ⟨5755, 5763, 1024, 22, 7, 1⟩,
   ⟨5763, 5771, 1024, 22, 7, 1⟩]
private theorem m9aab_00a_ev2_g1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9aab_00a_m11 m9aab_00a_m12 m9aab_00a_m22
      m9aab_00a_m11Col m9aab_00a_m12Col m9aab_00a_m22Col
      m9aab_00a_hsI m9aab_00a_hσI m9aab_00a_heI
      2 48 1 5771 1024 5643 1024 m9aab_00a_ev2_g1_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9aab_00a_ev2_g1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_00a_ev2_g1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_00a_ev2_g1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_00a_ev2_g1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_00a_ev2_g1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_00a_ev2_g1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_00a_ev2_g1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_00a_ev2_g1_7 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_00a_ev2_g1_8 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_00a_ev2_g1_9 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_00a_ev2_g1_10 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_00a_ev2_g1_11 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_00a_ev2_g1_12 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_00a_ev2_g1_13 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_00a_ev2_g1_14 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_00a_ev2_g1_15 <|
  checkEvenSegFast_nil (by decide)

private theorem m9aab_00a_ev2_g1 :
    OnRect 8240 8248 21860 21885 16000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aab_00a_alpha 48 1 2
        5643 1024 5771 1024) :=
  m9aab_00a_gEvenSeg 2 5643 1024 (by decide) 5771 1024 (by decide)
    m9aab_00a_ev2_g1_boxes rfl m9aab_00a_ev2_g1_ok

private theorem m9aab_00a_ev4_g0_0 :
    m9aab_00a_evBoxOk 4
      ⟨640, 641, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aab_00a_ev4_g0_1 :
    m9aab_00a_evBoxOk 4
      ⟨641, 642, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private def m9aab_00a_ev4_g0_boxes : List EvenFastBox :=
  [⟨640, 641, 128, 22, 6, 1⟩, ⟨641, 642, 128, 22, 5, 1⟩]
private theorem m9aab_00a_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9aab_00a_m11 m9aab_00a_m12 m9aab_00a_m22
      m9aab_00a_m11Col m9aab_00a_m12Col m9aab_00a_m22Col
      m9aab_00a_hsI m9aab_00a_hσI m9aab_00a_heI
      4 48 1 642 128 640 128 m9aab_00a_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9aab_00a_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_00a_ev4_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem m9aab_00a_ev4_g0 :
    OnRect 8240 8248 21860 21885 16000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aab_00a_alpha 48 1 4
        640 128 642 128) :=
  m9aab_00a_gEvenSeg 4 640 128 (by decide) 642 128 (by decide)
    m9aab_00a_ev4_g0_boxes rfl m9aab_00a_ev4_g0_ok

private theorem m9aab_00a_ev4_g1_0 :
    m9aab_00a_evBoxOk 4
      ⟨5533, 5541, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aab_00a_ev4_g1_1 :
    m9aab_00a_evBoxOk 4
      ⟨5541, 5549, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aab_00a_ev4_g1_2 :
    m9aab_00a_evBoxOk 4
      ⟨5549, 5557, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aab_00a_ev4_g1_3 :
    m9aab_00a_evBoxOk 4
      ⟨5557, 5565, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private def m9aab_00a_ev4_g1_boxes : List EvenFastBox :=
  [⟨5533, 5541, 1024, 22, 6, 1⟩, ⟨5541, 5549, 1024, 22, 6, 1⟩, ⟨5549, 5557, 1024, 22, 6, 1⟩,
   ⟨5557, 5565, 1024, 22, 6, 1⟩]
private theorem m9aab_00a_ev4_g1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9aab_00a_m11 m9aab_00a_m12 m9aab_00a_m22
      m9aab_00a_m11Col m9aab_00a_m12Col m9aab_00a_m22Col
      m9aab_00a_hsI m9aab_00a_hσI m9aab_00a_heI
      4 48 1 5565 1024 5533 1024 m9aab_00a_ev4_g1_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9aab_00a_ev4_g1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_00a_ev4_g1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_00a_ev4_g1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_00a_ev4_g1_3 <|
  checkEvenSegFast_nil (by decide)

private theorem m9aab_00a_ev4_g1 :
    OnRect 8240 8248 21860 21885 16000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aab_00a_alpha 48 1 4
        5533 1024 5565 1024) :=
  m9aab_00a_gEvenSeg 4 5533 1024 (by decide) 5565 1024 (by decide)
    m9aab_00a_ev4_g1_boxes rfl m9aab_00a_ev4_g1_ok

private theorem m9aab_00a_ev6_g0_0 :
    m9aab_00a_evBoxOk 6
      ⟨896, 897, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aab_00a_ev6_g0_1 :
    m9aab_00a_evBoxOk 6
      ⟨897, 898, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private def m9aab_00a_ev6_g0_boxes : List EvenFastBox :=
  [⟨896, 897, 128, 21, 6, 1⟩, ⟨897, 898, 128, 21, 6, 1⟩]
private theorem m9aab_00a_ev6_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9aab_00a_m11 m9aab_00a_m12 m9aab_00a_m22
      m9aab_00a_m11Col m9aab_00a_m12Col m9aab_00a_m22Col
      m9aab_00a_hsI m9aab_00a_hσI m9aab_00a_heI
      6 48 1 898 128 896 128 m9aab_00a_ev6_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9aab_00a_ev6_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aab_00a_ev6_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem m9aab_00a_ev6_g0 :
    OnRect 8240 8248 21860 21885 16000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aab_00a_alpha 48 1 6
        896 128 898 128) :=
  m9aab_00a_gEvenSeg 6 896 128 (by decide) 898 128 (by decide)
    m9aab_00a_ev6_g0_boxes rfl m9aab_00a_ev6_g0_ok

private theorem m9aab_00a_od0_g0_0 :
    m9aab_00a_odBoxOk 0
      ⟨7275, 7303, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od0_g0_1 :
    m9aab_00a_odBoxOk 0
      ⟨7303, 7331, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od0_g0_2 :
    m9aab_00a_odBoxOk 0
      ⟨7331, 7359, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od0_g0_3 :
    m9aab_00a_odBoxOk 0
      ⟨7359, 7387, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od0_g0_4 :
    m9aab_00a_odBoxOk 0
      ⟨7387, 7415, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od0_g0_5 :
    m9aab_00a_odBoxOk 0
      ⟨7415, 7443, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od0_g0_6 :
    m9aab_00a_odBoxOk 0
      ⟨7443, 7471, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od0_g0_7 :
    m9aab_00a_odBoxOk 0
      ⟨7471, 7499, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private def m9aab_00a_od0_g0_boxes : List OddFastBox :=
  [⟨7275, 7303, 1024, 41, 11, 1, false⟩, ⟨7303, 7331, 1024, 41, 12, 1, false⟩,
   ⟨7331, 7359, 1024, 41, 13, 1, false⟩, ⟨7359, 7387, 1024, 41, 13, 1, false⟩,
   ⟨7387, 7415, 1024, 41, 13, 1, false⟩, ⟨7415, 7443, 1024, 41, 12, 1, false⟩,
   ⟨7443, 7471, 1024, 41, 11, 1, false⟩, ⟨7471, 7499, 1024, 41, 11, 1, false⟩]
private theorem m9aab_00a_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_00a_pPos m9aab_00a_pNeg m9aab_00a_pPosCol m9aab_00a_pNegCol
      8240 8248 21860 21885 16000 0 48 1 7499 1024 7275 1024 m9aab_00a_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od0_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od0_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od0_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od0_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od0_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od0_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od0_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9aab_00a_od0_g0 :
    OnRect 8240 8248 21860 21885 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aab_00a_alpha 48 1 0
        7275 1024 7499 1024) :=
  m9aab_00a_gOddSeg 0 7275 1024 (by decide) 7499 1024 (by decide)
    m9aab_00a_od0_g0_boxes rfl m9aab_00a_od0_g0_ok

private theorem m9aab_00a_od2_g0_0 :
    m9aab_00a_odBoxOk 2
      ⟨3549, 3581, 1024, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_1 :
    m9aab_00a_odBoxOk 2
      ⟨3581, 3613, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_2 :
    m9aab_00a_odBoxOk 2
      ⟨3613, 3645, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_3 :
    m9aab_00a_odBoxOk 2
      ⟨3645, 3661, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_4 :
    m9aab_00a_odBoxOk 2
      ⟨3661, 3677, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_5 :
    m9aab_00a_odBoxOk 2
      ⟨3677, 3693, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_6 :
    m9aab_00a_odBoxOk 2
      ⟨3693, 3709, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_7 :
    m9aab_00a_odBoxOk 2
      ⟨3709, 3725, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_8 :
    m9aab_00a_odBoxOk 2
      ⟨3725, 3741, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_9 :
    m9aab_00a_odBoxOk 2
      ⟨3741, 3757, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_10 :
    m9aab_00a_odBoxOk 2
      ⟨3757, 3773, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_11 :
    m9aab_00a_odBoxOk 2
      ⟨3773, 3789, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_12 :
    m9aab_00a_odBoxOk 2
      ⟨3789, 3805, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_13 :
    m9aab_00a_odBoxOk 2
      ⟨3805, 3821, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_14 :
    m9aab_00a_odBoxOk 2
      ⟨3821, 3837, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_15 :
    m9aab_00a_odBoxOk 2
      ⟨3837, 3853, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_16 :
    m9aab_00a_odBoxOk 2
      ⟨3853, 3869, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_17 :
    m9aab_00a_odBoxOk 2
      ⟨3869, 3885, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_18 :
    m9aab_00a_odBoxOk 2
      ⟨3885, 3901, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_19 :
    m9aab_00a_odBoxOk 2
      ⟨3901, 3917, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_20 :
    m9aab_00a_odBoxOk 2
      ⟨3917, 3933, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_21 :
    m9aab_00a_odBoxOk 2
      ⟨3933, 3949, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_22 :
    m9aab_00a_odBoxOk 2
      ⟨3949, 3965, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_23 :
    m9aab_00a_odBoxOk 2
      ⟨3965, 3981, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_24 :
    m9aab_00a_odBoxOk 2
      ⟨3981, 3997, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_25 :
    m9aab_00a_odBoxOk 2
      ⟨3997, 4013, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_26 :
    m9aab_00a_odBoxOk 2
      ⟨4013, 4029, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_27 :
    m9aab_00a_odBoxOk 2
      ⟨4029, 4045, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_28 :
    m9aab_00a_odBoxOk 2
      ⟨4045, 4061, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_29 :
    m9aab_00a_odBoxOk 2
      ⟨4061, 4077, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_30 :
    m9aab_00a_odBoxOk 2
      ⟨4077, 4093, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_31 :
    m9aab_00a_odBoxOk 2
      ⟨4093, 4109, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_32 :
    m9aab_00a_odBoxOk 2
      ⟨4109, 4125, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_33 :
    m9aab_00a_odBoxOk 2
      ⟨4125, 4141, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_34 :
    m9aab_00a_odBoxOk 2
      ⟨4141, 4157, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_35 :
    m9aab_00a_odBoxOk 2
      ⟨4157, 4173, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_36 :
    m9aab_00a_odBoxOk 2
      ⟨4173, 4189, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_37 :
    m9aab_00a_odBoxOk 2
      ⟨4189, 4205, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_38 :
    m9aab_00a_odBoxOk 2
      ⟨4205, 4221, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_39 :
    m9aab_00a_odBoxOk 2
      ⟨4221, 4237, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_40 :
    m9aab_00a_odBoxOk 2
      ⟨4237, 4253, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_41 :
    m9aab_00a_odBoxOk 2
      ⟨4253, 4269, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_42 :
    m9aab_00a_odBoxOk 2
      ⟨4269, 4285, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_43 :
    m9aab_00a_odBoxOk 2
      ⟨4285, 4301, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_44 :
    m9aab_00a_odBoxOk 2
      ⟨4301, 4317, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_45 :
    m9aab_00a_odBoxOk 2
      ⟨4317, 4333, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_46 :
    m9aab_00a_odBoxOk 2
      ⟨4333, 4349, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_47 :
    m9aab_00a_odBoxOk 2
      ⟨4349, 4365, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_48 :
    m9aab_00a_odBoxOk 2
      ⟨4365, 4381, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_49 :
    m9aab_00a_odBoxOk 2
      ⟨4381, 4397, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_50 :
    m9aab_00a_odBoxOk 2
      ⟨4397, 4413, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_51 :
    m9aab_00a_odBoxOk 2
      ⟨4413, 4429, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_52 :
    m9aab_00a_odBoxOk 2
      ⟨4429, 4445, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_53 :
    m9aab_00a_odBoxOk 2
      ⟨4445, 4461, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_54 :
    m9aab_00a_odBoxOk 2
      ⟨4461, 4477, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_55 :
    m9aab_00a_odBoxOk 2
      ⟨4477, 4493, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_56 :
    m9aab_00a_odBoxOk 2
      ⟨4493, 4509, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_57 :
    m9aab_00a_odBoxOk 2
      ⟨4509, 4525, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_58 :
    m9aab_00a_odBoxOk 2
      ⟨4525, 4541, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_59 :
    m9aab_00a_odBoxOk 2
      ⟨4541, 4557, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_60 :
    m9aab_00a_odBoxOk 2
      ⟨4557, 4573, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_61 :
    m9aab_00a_odBoxOk 2
      ⟨4573, 4589, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_62 :
    m9aab_00a_odBoxOk 2
      ⟨4589, 4605, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_63 :
    m9aab_00a_odBoxOk 2
      ⟨4605, 4621, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_64 :
    m9aab_00a_odBoxOk 2
      ⟨4621, 4637, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_65 :
    m9aab_00a_odBoxOk 2
      ⟨4637, 4653, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_66 :
    m9aab_00a_odBoxOk 2
      ⟨4653, 4669, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_67 :
    m9aab_00a_odBoxOk 2
      ⟨4669, 4685, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_68 :
    m9aab_00a_odBoxOk 2
      ⟨4685, 4701, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_69 :
    m9aab_00a_odBoxOk 2
      ⟨4701, 4717, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_70 :
    m9aab_00a_odBoxOk 2
      ⟨4717, 4733, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_71 :
    m9aab_00a_odBoxOk 2
      ⟨4733, 4749, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_72 :
    m9aab_00a_odBoxOk 2
      ⟨4749, 4765, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_73 :
    m9aab_00a_odBoxOk 2
      ⟨4765, 4781, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_74 :
    m9aab_00a_odBoxOk 2
      ⟨4781, 4797, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_75 :
    m9aab_00a_odBoxOk 2
      ⟨4797, 4813, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_76 :
    m9aab_00a_odBoxOk 2
      ⟨4813, 4829, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_77 :
    m9aab_00a_odBoxOk 2
      ⟨4829, 4845, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_78 :
    m9aab_00a_odBoxOk 2
      ⟨4845, 4861, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_79 :
    m9aab_00a_odBoxOk 2
      ⟨4861, 4877, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_80 :
    m9aab_00a_odBoxOk 2
      ⟨4877, 4893, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_81 :
    m9aab_00a_odBoxOk 2
      ⟨4893, 4909, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_82 :
    m9aab_00a_odBoxOk 2
      ⟨4909, 4925, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_83 :
    m9aab_00a_odBoxOk 2
      ⟨4925, 4941, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_84 :
    m9aab_00a_odBoxOk 2
      ⟨4941, 4957, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_85 :
    m9aab_00a_odBoxOk 2
      ⟨4957, 4973, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_86 :
    m9aab_00a_odBoxOk 2
      ⟨4973, 4989, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_87 :
    m9aab_00a_odBoxOk 2
      ⟨4989, 5005, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_88 :
    m9aab_00a_odBoxOk 2
      ⟨5005, 5021, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_89 :
    m9aab_00a_odBoxOk 2
      ⟨5021, 5037, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_90 :
    m9aab_00a_odBoxOk 2
      ⟨5037, 5053, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_91 :
    m9aab_00a_odBoxOk 2
      ⟨5053, 5069, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_92 :
    m9aab_00a_odBoxOk 2
      ⟨5069, 5085, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_93 :
    m9aab_00a_odBoxOk 2
      ⟨5085, 5117, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_94 :
    m9aab_00a_odBoxOk 2
      ⟨5117, 5149, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_95 :
    m9aab_00a_odBoxOk 2
      ⟨5149, 5181, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_96 :
    m9aab_00a_odBoxOk 2
      ⟨5181, 5213, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_97 :
    m9aab_00a_odBoxOk 2
      ⟨5213, 5245, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_98 :
    m9aab_00a_odBoxOk 2
      ⟨5245, 5277, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_99 :
    m9aab_00a_odBoxOk 2
      ⟨5277, 5309, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_100 :
    m9aab_00a_odBoxOk 2
      ⟨5309, 5341, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_101 :
    m9aab_00a_odBoxOk 2
      ⟨5341, 5373, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_102 :
    m9aab_00a_odBoxOk 2
      ⟨5373, 5405, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_103 :
    m9aab_00a_odBoxOk 2
      ⟨5405, 5437, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_104 :
    m9aab_00a_odBoxOk 2
      ⟨5437, 5469, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_105 :
    m9aab_00a_odBoxOk 2
      ⟨5469, 5501, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_106 :
    m9aab_00a_odBoxOk 2
      ⟨5501, 5533, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od2_g0_107 :
    m9aab_00a_odBoxOk 2
      ⟨5533, 5565, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private def m9aab_00a_od2_g0_boxes_c0 : List OddFastBox :=
  [⟨3549, 3581, 1024, 45, 11, 1, true⟩, ⟨3581, 3613, 1024, 45, 12, 1, true⟩,
   ⟨3613, 3645, 1024, 45, 14, 1, false⟩, ⟨3645, 3661, 1024, 45, 11, 1, false⟩,
   ⟨3661, 3677, 1024, 45, 12, 1, false⟩, ⟨3677, 3693, 1024, 45, 12, 1, false⟩,
   ⟨3693, 3709, 1024, 45, 12, 1, false⟩, ⟨3709, 3725, 1024, 45, 12, 1, false⟩,
   ⟨3725, 3741, 1024, 45, 12, 1, false⟩, ⟨3741, 3757, 1024, 45, 12, 1, false⟩,
   ⟨3757, 3773, 1024, 45, 12, 1, false⟩, ⟨3773, 3789, 1024, 45, 12, 1, false⟩,
   ⟨3789, 3805, 1024, 45, 12, 1, false⟩, ⟨3805, 3821, 1024, 45, 13, 1, false⟩,
   ⟨3821, 3837, 1024, 45, 13, 1, false⟩, ⟨3837, 3853, 1024, 45, 13, 1, false⟩,
   ⟨3853, 3869, 1024, 45, 13, 1, false⟩, ⟨3869, 3885, 1024, 45, 13, 1, false⟩,
   ⟨3885, 3901, 1024, 45, 13, 1, false⟩, ⟨3901, 3917, 1024, 45, 13, 1, false⟩,
   ⟨3917, 3933, 1024, 45, 13, 1, false⟩, ⟨3933, 3949, 1024, 45, 13, 1, false⟩,
   ⟨3949, 3965, 1024, 45, 13, 1, false⟩, ⟨3965, 3981, 1024, 45, 13, 1, false⟩,
   ⟨3981, 3997, 1024, 45, 13, 1, false⟩, ⟨3997, 4013, 1024, 45, 13, 1, false⟩,
   ⟨4013, 4029, 1024, 45, 13, 1, false⟩, ⟨4029, 4045, 1024, 45, 13, 1, false⟩,
   ⟨4045, 4061, 1024, 45, 13, 1, false⟩, ⟨4061, 4077, 1024, 45, 13, 1, false⟩,
   ⟨4077, 4093, 1024, 45, 13, 1, false⟩, ⟨4093, 4109, 1024, 45, 13, 1, false⟩,
   ⟨4109, 4125, 1024, 44, 13, 1, false⟩, ⟨4125, 4141, 1024, 44, 13, 1, false⟩,
   ⟨4141, 4157, 1024, 44, 13, 1, false⟩, ⟨4157, 4173, 1024, 44, 13, 1, false⟩,
   ⟨4173, 4189, 1024, 44, 13, 1, false⟩, ⟨4189, 4205, 1024, 44, 13, 1, false⟩,
   ⟨4205, 4221, 1024, 44, 13, 1, false⟩, ⟨4221, 4237, 1024, 44, 13, 1, false⟩,
   ⟨4237, 4253, 1024, 44, 13, 1, false⟩, ⟨4253, 4269, 1024, 44, 13, 1, false⟩,
   ⟨4269, 4285, 1024, 44, 13, 1, false⟩, ⟨4285, 4301, 1024, 44, 13, 1, false⟩,
   ⟨4301, 4317, 1024, 44, 13, 1, false⟩, ⟨4317, 4333, 1024, 44, 13, 1, false⟩,
   ⟨4333, 4349, 1024, 44, 13, 1, false⟩, ⟨4349, 4365, 1024, 44, 13, 1, false⟩,
   ⟨4365, 4381, 1024, 44, 13, 1, false⟩, ⟨4381, 4397, 1024, 44, 13, 1, false⟩,
   ⟨4397, 4413, 1024, 44, 13, 1, false⟩, ⟨4413, 4429, 1024, 44, 13, 1, false⟩,
   ⟨4429, 4445, 1024, 44, 13, 1, false⟩, ⟨4445, 4461, 1024, 44, 13, 1, false⟩,
   ⟨4461, 4477, 1024, 44, 13, 1, false⟩, ⟨4477, 4493, 1024, 44, 14, 1, false⟩,
   ⟨4493, 4509, 1024, 44, 14, 1, false⟩, ⟨4509, 4525, 1024, 44, 14, 1, false⟩,
   ⟨4525, 4541, 1024, 44, 14, 1, false⟩, ⟨4541, 4557, 1024, 44, 14, 1, false⟩]
private def m9aab_00a_od2_g0_boxes_c1 : List OddFastBox :=
  [⟨4557, 4573, 1024, 44, 14, 1, false⟩, ⟨4573, 4589, 1024, 44, 14, 1, false⟩,
   ⟨4589, 4605, 1024, 44, 14, 1, false⟩, ⟨4605, 4621, 1024, 44, 14, 1, false⟩,
   ⟨4621, 4637, 1024, 44, 14, 1, false⟩, ⟨4637, 4653, 1024, 44, 14, 1, false⟩,
   ⟨4653, 4669, 1024, 44, 14, 1, false⟩, ⟨4669, 4685, 1024, 44, 14, 1, false⟩,
   ⟨4685, 4701, 1024, 44, 14, 1, false⟩, ⟨4701, 4717, 1024, 44, 13, 1, false⟩,
   ⟨4717, 4733, 1024, 44, 13, 1, false⟩, ⟨4733, 4749, 1024, 44, 13, 1, false⟩,
   ⟨4749, 4765, 1024, 44, 13, 1, false⟩, ⟨4765, 4781, 1024, 44, 13, 1, false⟩,
   ⟨4781, 4797, 1024, 44, 13, 1, false⟩, ⟨4797, 4813, 1024, 44, 13, 1, false⟩,
   ⟨4813, 4829, 1024, 44, 13, 1, false⟩, ⟨4829, 4845, 1024, 44, 13, 1, false⟩,
   ⟨4845, 4861, 1024, 44, 12, 1, false⟩, ⟨4861, 4877, 1024, 44, 12, 1, false⟩,
   ⟨4877, 4893, 1024, 44, 12, 1, false⟩, ⟨4893, 4909, 1024, 44, 12, 1, false⟩,
   ⟨4909, 4925, 1024, 44, 12, 1, false⟩, ⟨4925, 4941, 1024, 44, 12, 1, false⟩,
   ⟨4941, 4957, 1024, 44, 12, 1, false⟩, ⟨4957, 4973, 1024, 44, 12, 1, false⟩,
   ⟨4973, 4989, 1024, 44, 12, 1, false⟩, ⟨4989, 5005, 1024, 44, 12, 1, false⟩,
   ⟨5005, 5021, 1024, 44, 11, 1, false⟩, ⟨5021, 5037, 1024, 44, 11, 1, false⟩,
   ⟨5037, 5053, 1024, 44, 11, 1, false⟩, ⟨5053, 5069, 1024, 44, 11, 1, false⟩,
   ⟨5069, 5085, 1024, 44, 11, 1, false⟩, ⟨5085, 5117, 1024, 44, 14, 1, false⟩,
   ⟨5117, 5149, 1024, 44, 13, 1, false⟩, ⟨5149, 5181, 1024, 43, 13, 1, false⟩,
   ⟨5181, 5213, 1024, 43, 12, 1, false⟩, ⟨5213, 5245, 1024, 43, 12, 1, false⟩,
   ⟨5245, 5277, 1024, 43, 12, 1, false⟩, ⟨5277, 5309, 1024, 43, 12, 1, false⟩,
   ⟨5309, 5341, 1024, 43, 11, 1, false⟩, ⟨5341, 5373, 1024, 43, 11, 1, false⟩,
   ⟨5373, 5405, 1024, 43, 11, 1, false⟩, ⟨5405, 5437, 1024, 43, 11, 1, false⟩,
   ⟨5437, 5469, 1024, 43, 11, 1, false⟩, ⟨5469, 5501, 1024, 43, 11, 1, false⟩,
   ⟨5501, 5533, 1024, 43, 11, 1, false⟩, ⟨5533, 5565, 1024, 43, 11, 1, false⟩]
private def m9aab_00a_od2_g0_boxes : List OddFastBox :=
  m9aab_00a_od2_g0_boxes_c0 ++ m9aab_00a_od2_g0_boxes_c1
private theorem m9aab_00a_od2_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_00a_pPos m9aab_00a_pNeg m9aab_00a_pPosCol m9aab_00a_pNegCol
      8240 8248 21860 21885 16000 2 48 1 5565 1024
      4557 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_00a_pPos m9aab_00a_pNeg m9aab_00a_pPosCol m9aab_00a_pNegCol
      8240 8248 21860 21885 16000 2 48 1 5565 1024
      3549 1024 (m9aab_00a_od2_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_59 <|
  hr
private theorem m9aab_00a_od2_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_00a_pPos m9aab_00a_pNeg m9aab_00a_pPosCol m9aab_00a_pNegCol
      8240 8248 21860 21885 16000 2 48 1 5565 1024
      4557 1024 m9aab_00a_od2_g0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_83 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_84 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_85 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_86 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_87 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_88 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_89 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_90 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_91 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_92 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_93 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_94 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_95 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_96 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_97 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_98 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_99 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_100 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_101 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_102 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_103 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_104 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_105 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_106 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od2_g0_107 <|
  checkOddSegFast_nil (by decide)
private theorem m9aab_00a_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_00a_pPos m9aab_00a_pNeg m9aab_00a_pPosCol m9aab_00a_pNegCol
      8240 8248 21860 21885 16000 2 48 1 5565 1024
      3549 1024 m9aab_00a_od2_g0_boxes = true :=
  m9aab_00a_od2_g0_ok_s0 <|
  m9aab_00a_od2_g0_ok_last

private theorem m9aab_00a_od2_g0 :
    OnRect 8240 8248 21860 21885 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aab_00a_alpha 48 1 2
        3549 1024 5565 1024) :=
  m9aab_00a_gOddSeg 2 3549 1024 (by decide) 5565 1024 (by decide)
    m9aab_00a_od2_g0_boxes rfl m9aab_00a_od2_g0_ok

private theorem m9aab_00a_od3_g0_0 :
    m9aab_00a_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_1 :
    m9aab_00a_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_2 :
    m9aab_00a_odBoxOk 3
      ⟨130, 131, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_3 :
    m9aab_00a_odBoxOk 3
      ⟨131, 132, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_4 :
    m9aab_00a_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_5 :
    m9aab_00a_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_6 :
    m9aab_00a_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_7 :
    m9aab_00a_odBoxOk 3
      ⟨135, 136, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_8 :
    m9aab_00a_odBoxOk 3
      ⟨136, 137, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_9 :
    m9aab_00a_odBoxOk 3
      ⟨137, 138, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_10 :
    m9aab_00a_odBoxOk 3
      ⟨276, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_11 :
    m9aab_00a_odBoxOk 3
      ⟨277, 278, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_12 :
    m9aab_00a_odBoxOk 3
      ⟨278, 279, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_13 :
    m9aab_00a_odBoxOk 3
      ⟨279, 280, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_14 :
    m9aab_00a_odBoxOk 3
      ⟨280, 281, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_15 :
    m9aab_00a_odBoxOk 3
      ⟨281, 282, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_16 :
    m9aab_00a_odBoxOk 3
      ⟨282, 283, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_17 :
    m9aab_00a_odBoxOk 3
      ⟨283, 284, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_18 :
    m9aab_00a_odBoxOk 3
      ⟨284, 285, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_19 :
    m9aab_00a_odBoxOk 3
      ⟨285, 286, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_20 :
    m9aab_00a_odBoxOk 3
      ⟨286, 287, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_21 :
    m9aab_00a_odBoxOk 3
      ⟨287, 288, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_22 :
    m9aab_00a_odBoxOk 3
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_23 :
    m9aab_00a_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_24 :
    m9aab_00a_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_25 :
    m9aab_00a_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_26 :
    m9aab_00a_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_27 :
    m9aab_00a_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_28 :
    m9aab_00a_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_29 :
    m9aab_00a_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_30 :
    m9aab_00a_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_31 :
    m9aab_00a_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_32 :
    m9aab_00a_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_33 :
    m9aab_00a_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_34 :
    m9aab_00a_odBoxOk 3
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_35 :
    m9aab_00a_odBoxOk 3
      ⟨589, 590, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_36 :
    m9aab_00a_odBoxOk 3
      ⟨590, 591, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_37 :
    m9aab_00a_odBoxOk 3
      ⟨591, 592, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_38 :
    m9aab_00a_odBoxOk 3
      ⟨592, 593, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_39 :
    m9aab_00a_odBoxOk 3
      ⟨593, 594, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_40 :
    m9aab_00a_odBoxOk 3
      ⟨594, 595, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_41 :
    m9aab_00a_odBoxOk 3
      ⟨595, 596, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_42 :
    m9aab_00a_odBoxOk 3
      ⟨596, 597, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_43 :
    m9aab_00a_odBoxOk 3
      ⟨597, 598, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_44 :
    m9aab_00a_odBoxOk 3
      ⟨299, 300, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_45 :
    m9aab_00a_odBoxOk 3
      ⟨300, 301, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_46 :
    m9aab_00a_odBoxOk 3
      ⟨301, 302, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_47 :
    m9aab_00a_odBoxOk 3
      ⟨302, 303, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_48 :
    m9aab_00a_odBoxOk 3
      ⟨303, 304, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_49 :
    m9aab_00a_odBoxOk 3
      ⟨304, 305, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_50 :
    m9aab_00a_odBoxOk 3
      ⟨305, 306, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_51 :
    m9aab_00a_odBoxOk 3
      ⟨306, 307, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_52 :
    m9aab_00a_odBoxOk 3
      ⟨307, 308, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_53 :
    m9aab_00a_odBoxOk 3
      ⟨308, 309, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_54 :
    m9aab_00a_odBoxOk 3
      ⟨309, 310, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_55 :
    m9aab_00a_odBoxOk 3
      ⟨310, 311, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_56 :
    m9aab_00a_odBoxOk 3
      ⟨311, 312, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_57 :
    m9aab_00a_odBoxOk 3
      ⟨312, 313, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_58 :
    m9aab_00a_odBoxOk 3
      ⟨313, 314, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_59 :
    m9aab_00a_odBoxOk 3
      ⟨314, 315, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_60 :
    m9aab_00a_odBoxOk 3
      ⟨315, 316, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_61 :
    m9aab_00a_odBoxOk 3
      ⟨316, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_62 :
    m9aab_00a_odBoxOk 3
      ⟨317, 318, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_63 :
    m9aab_00a_odBoxOk 3
      ⟨318, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_64 :
    m9aab_00a_odBoxOk 3
      ⟨319, 320, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_65 :
    m9aab_00a_odBoxOk 3
      ⟨320, 321, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_66 :
    m9aab_00a_odBoxOk 3
      ⟨321, 322, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_67 :
    m9aab_00a_odBoxOk 3
      ⟨322, 323, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_68 :
    m9aab_00a_odBoxOk 3
      ⟨323, 324, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_69 :
    m9aab_00a_odBoxOk 3
      ⟨324, 325, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_70 :
    m9aab_00a_odBoxOk 3
      ⟨325, 326, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_71 :
    m9aab_00a_odBoxOk 3
      ⟨326, 327, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_72 :
    m9aab_00a_odBoxOk 3
      ⟨327, 328, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_73 :
    m9aab_00a_odBoxOk 3
      ⟨328, 329, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_74 :
    m9aab_00a_odBoxOk 3
      ⟨329, 330, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_75 :
    m9aab_00a_odBoxOk 3
      ⟨330, 331, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_76 :
    m9aab_00a_odBoxOk 3
      ⟨331, 332, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_77 :
    m9aab_00a_odBoxOk 3
      ⟨166, 167, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_78 :
    m9aab_00a_odBoxOk 3
      ⟨167, 168, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_79 :
    m9aab_00a_odBoxOk 3
      ⟨168, 169, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_80 :
    m9aab_00a_odBoxOk 3
      ⟨169, 170, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_81 :
    m9aab_00a_odBoxOk 3
      ⟨170, 171, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_82 :
    m9aab_00a_odBoxOk 3
      ⟨171, 172, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_83 :
    m9aab_00a_odBoxOk 3
      ⟨172, 173, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_84 :
    m9aab_00a_odBoxOk 3
      ⟨173, 174, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od3_g0_85 :
    m9aab_00a_odBoxOk 3
      ⟨174, 175, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private def m9aab_00a_od3_g0_boxes_c0 : List OddFastBox :=
  [⟨128, 129, 32, 44, 14, 4, true⟩, ⟨129, 130, 32, 44, 13, 1, true⟩,
   ⟨130, 131, 32, 44, 13, 1, true⟩, ⟨131, 132, 32, 44, 13, 1, true⟩,
   ⟨132, 133, 32, 44, 13, 1, true⟩, ⟨133, 134, 32, 44, 13, 1, true⟩,
   ⟨134, 135, 32, 44, 13, 1, true⟩, ⟨135, 136, 32, 44, 14, 1, true⟩,
   ⟨136, 137, 32, 44, 14, 1, true⟩, ⟨137, 138, 32, 44, 15, 4, true⟩,
   ⟨276, 277, 64, 44, 13, 1, true⟩, ⟨277, 278, 64, 44, 13, 1, true⟩,
   ⟨278, 279, 64, 44, 13, 1, true⟩, ⟨279, 280, 64, 44, 13, 1, true⟩,
   ⟨280, 281, 64, 44, 13, 1, true⟩, ⟨281, 282, 64, 44, 14, 1, true⟩,
   ⟨282, 283, 64, 44, 14, 1, true⟩, ⟨283, 284, 64, 44, 14, 1, true⟩,
   ⟨284, 285, 64, 44, 14, 1, true⟩, ⟨285, 286, 64, 44, 15, 1, true⟩,
   ⟨286, 287, 64, 44, 15, 1, true⟩, ⟨287, 288, 64, 44, 16, 1, true⟩,
   ⟨576, 577, 128, 44, 14, 1, false⟩, ⟨577, 578, 128, 44, 14, 1, false⟩,
   ⟨578, 579, 128, 44, 14, 1, false⟩, ⟨579, 580, 128, 44, 14, 1, false⟩,
   ⟨580, 581, 128, 44, 14, 1, false⟩, ⟨581, 582, 128, 44, 14, 1, false⟩,
   ⟨582, 583, 128, 44, 14, 1, false⟩, ⟨583, 584, 128, 44, 14, 1, false⟩,
   ⟨584, 585, 128, 44, 14, 1, false⟩, ⟨585, 586, 128, 44, 14, 1, false⟩,
   ⟨586, 587, 128, 44, 14, 1, false⟩, ⟨587, 588, 128, 44, 14, 1, false⟩,
   ⟨588, 589, 128, 44, 14, 1, false⟩, ⟨589, 590, 128, 44, 14, 1, false⟩,
   ⟨590, 591, 128, 44, 14, 1, false⟩, ⟨591, 592, 128, 44, 14, 1, false⟩,
   ⟨592, 593, 128, 44, 14, 1, false⟩, ⟨593, 594, 128, 44, 13, 1, false⟩,
   ⟨594, 595, 128, 44, 13, 1, false⟩, ⟨595, 596, 128, 44, 13, 1, false⟩,
   ⟨596, 597, 128, 44, 13, 1, false⟩, ⟨597, 598, 128, 44, 13, 1, false⟩,
   ⟨299, 300, 64, 44, 16, 1, false⟩, ⟨300, 301, 64, 44, 15, 1, false⟩,
   ⟨301, 302, 64, 44, 14, 1, false⟩, ⟨302, 303, 64, 44, 14, 1, false⟩,
   ⟨303, 304, 64, 44, 14, 1, false⟩, ⟨304, 305, 64, 44, 14, 1, false⟩,
   ⟨305, 306, 64, 44, 13, 1, false⟩, ⟨306, 307, 64, 44, 13, 1, false⟩,
   ⟨307, 308, 64, 44, 13, 1, false⟩, ⟨308, 309, 64, 44, 13, 1, false⟩,
   ⟨309, 310, 64, 44, 13, 1, false⟩, ⟨310, 311, 64, 44, 13, 1, false⟩,
   ⟨311, 312, 64, 44, 13, 1, false⟩, ⟨312, 313, 64, 44, 13, 1, false⟩,
   ⟨313, 314, 64, 44, 13, 1, false⟩, ⟨314, 315, 64, 44, 13, 1, false⟩]
private def m9aab_00a_od3_g0_boxes_c1 : List OddFastBox :=
  [⟨315, 316, 64, 44, 12, 1, false⟩, ⟨316, 317, 64, 44, 12, 1, false⟩,
   ⟨317, 318, 64, 44, 12, 1, false⟩, ⟨318, 319, 64, 44, 12, 1, false⟩,
   ⟨319, 320, 64, 44, 12, 1, false⟩, ⟨320, 321, 64, 43, 12, 1, false⟩,
   ⟨321, 322, 64, 43, 12, 1, false⟩, ⟨322, 323, 64, 43, 12, 1, false⟩,
   ⟨323, 324, 64, 43, 12, 1, false⟩, ⟨324, 325, 64, 43, 12, 1, false⟩,
   ⟨325, 326, 64, 43, 12, 1, false⟩, ⟨326, 327, 64, 43, 12, 1, false⟩,
   ⟨327, 328, 64, 43, 12, 1, false⟩, ⟨328, 329, 64, 43, 12, 1, false⟩,
   ⟨329, 330, 64, 43, 12, 1, false⟩, ⟨330, 331, 64, 43, 12, 1, false⟩,
   ⟨331, 332, 64, 43, 12, 1, false⟩, ⟨166, 167, 32, 43, 14, 1, false⟩,
   ⟨167, 168, 32, 43, 13, 1, false⟩, ⟨168, 169, 32, 43, 12, 1, false⟩,
   ⟨169, 170, 32, 43, 12, 1, false⟩, ⟨170, 171, 32, 43, 12, 1, false⟩,
   ⟨171, 172, 32, 43, 11, 1, false⟩, ⟨172, 173, 32, 43, 11, 1, false⟩,
   ⟨173, 174, 32, 43, 11, 1, false⟩, ⟨174, 175, 32, 43, 11, 1, false⟩]
private def m9aab_00a_od3_g0_boxes : List OddFastBox :=
  m9aab_00a_od3_g0_boxes_c0 ++ m9aab_00a_od3_g0_boxes_c1
private theorem m9aab_00a_od3_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_00a_pPos m9aab_00a_pNeg m9aab_00a_pPosCol m9aab_00a_pNegCol
      8240 8248 21860 21885 16000 3 48 1 175 32
      315 64 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_00a_pPos m9aab_00a_pNeg m9aab_00a_pPosCol m9aab_00a_pNegCol
      8240 8248 21860 21885 16000 3 48 1 175 32
      128 32 (m9aab_00a_od3_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_59 <|
  hr
private theorem m9aab_00a_od3_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_00a_pPos m9aab_00a_pNeg m9aab_00a_pPosCol m9aab_00a_pNegCol
      8240 8248 21860 21885 16000 3 48 1 175 32
      315 64 m9aab_00a_od3_g0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_83 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_84 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od3_g0_85 <|
  checkOddSegFast_nil (by decide)
private theorem m9aab_00a_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_00a_pPos m9aab_00a_pNeg m9aab_00a_pPosCol m9aab_00a_pNegCol
      8240 8248 21860 21885 16000 3 48 1 175 32
      128 32 m9aab_00a_od3_g0_boxes = true :=
  m9aab_00a_od3_g0_ok_s0 <|
  m9aab_00a_od3_g0_ok_last

private theorem m9aab_00a_od3_g0 :
    OnRect 8240 8248 21860 21885 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aab_00a_alpha 48 1 3
        128 32 175 32) :=
  m9aab_00a_gOddSeg 3 128 32 (by decide) 175 32 (by decide)
    m9aab_00a_od3_g0_boxes rfl m9aab_00a_od3_g0_ok

private theorem m9aab_00a_od4_g0_0 :
    m9aab_00a_odBoxOk 4
      ⟨6119, 6136, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od4_g0_1 :
    m9aab_00a_odBoxOk 4
      ⟨6136, 6153, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od4_g0_2 :
    m9aab_00a_odBoxOk 4
      ⟨6153, 6170, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od4_g0_3 :
    m9aab_00a_odBoxOk 4
      ⟨6170, 6187, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od4_g0_4 :
    m9aab_00a_odBoxOk 4
      ⟨6187, 6204, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od4_g0_5 :
    m9aab_00a_odBoxOk 4
      ⟨6204, 6221, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od4_g0_6 :
    m9aab_00a_odBoxOk 4
      ⟨6221, 6238, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od4_g0_7 :
    m9aab_00a_odBoxOk 4
      ⟨6238, 6255, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od4_g0_8 :
    m9aab_00a_odBoxOk 4
      ⟨6255, 6272, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od4_g0_9 :
    m9aab_00a_odBoxOk 4
      ⟨6272, 6289, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od4_g0_10 :
    m9aab_00a_odBoxOk 4
      ⟨6289, 6306, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od4_g0_11 :
    m9aab_00a_odBoxOk 4
      ⟨6306, 6323, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od4_g0_12 :
    m9aab_00a_odBoxOk 4
      ⟨6323, 6340, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od4_g0_13 :
    m9aab_00a_odBoxOk 4
      ⟨6340, 6357, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od4_g0_14 :
    m9aab_00a_odBoxOk 4
      ⟨6357, 6374, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od4_g0_15 :
    m9aab_00a_odBoxOk 4
      ⟨6374, 6391, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private def m9aab_00a_od4_g0_boxes : List OddFastBox :=
  [⟨6119, 6136, 1024, 43, 11, 1, false⟩, ⟨6136, 6153, 1024, 43, 11, 1, false⟩,
   ⟨6153, 6170, 1024, 42, 11, 1, false⟩, ⟨6170, 6187, 1024, 42, 11, 1, false⟩,
   ⟨6187, 6204, 1024, 42, 12, 1, false⟩, ⟨6204, 6221, 1024, 42, 13, 1, false⟩,
   ⟨6221, 6238, 1024, 42, 13, 1, false⟩, ⟨6238, 6255, 1024, 42, 13, 1, false⟩,
   ⟨6255, 6272, 1024, 42, 13, 1, false⟩, ⟨6272, 6289, 1024, 42, 13, 1, false⟩,
   ⟨6289, 6306, 1024, 42, 12, 1, false⟩, ⟨6306, 6323, 1024, 42, 12, 1, false⟩,
   ⟨6323, 6340, 1024, 42, 11, 1, false⟩, ⟨6340, 6357, 1024, 42, 11, 1, false⟩,
   ⟨6357, 6374, 1024, 42, 11, 1, false⟩, ⟨6374, 6391, 1024, 42, 10, 1, false⟩]
private theorem m9aab_00a_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_00a_pPos m9aab_00a_pNeg m9aab_00a_pPosCol m9aab_00a_pNegCol
      8240 8248 21860 21885 16000 4 48 1 6391 1024 6119 1024 m9aab_00a_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od4_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od4_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od4_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem m9aab_00a_od4_g0 :
    OnRect 8240 8248 21860 21885 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aab_00a_alpha 48 1 4
        6119 1024 6391 1024) :=
  m9aab_00a_gOddSeg 4 6119 1024 (by decide) 6391 1024 (by decide)
    m9aab_00a_od4_g0_boxes rfl m9aab_00a_od4_g0_ok

private theorem m9aab_00a_od5_g0_0 :
    m9aab_00a_odBoxOk 5
      ⟨6403, 6435, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_1 :
    m9aab_00a_odBoxOk 5
      ⟨6435, 6451, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_2 :
    m9aab_00a_odBoxOk 5
      ⟨6451, 6467, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_3 :
    m9aab_00a_odBoxOk 5
      ⟨6467, 6483, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_4 :
    m9aab_00a_odBoxOk 5
      ⟨6483, 6499, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_5 :
    m9aab_00a_odBoxOk 5
      ⟨6499, 6515, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_6 :
    m9aab_00a_odBoxOk 5
      ⟨6515, 6531, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_7 :
    m9aab_00a_odBoxOk 5
      ⟨6531, 6547, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_8 :
    m9aab_00a_odBoxOk 5
      ⟨6547, 6563, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_9 :
    m9aab_00a_odBoxOk 5
      ⟨6563, 6579, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_10 :
    m9aab_00a_odBoxOk 5
      ⟨6579, 6595, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_11 :
    m9aab_00a_odBoxOk 5
      ⟨6595, 6611, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_12 :
    m9aab_00a_odBoxOk 5
      ⟨6611, 6627, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_13 :
    m9aab_00a_odBoxOk 5
      ⟨6627, 6643, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_14 :
    m9aab_00a_odBoxOk 5
      ⟨6643, 6675, 1024, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_15 :
    m9aab_00a_odBoxOk 5
      ⟨6675, 6691, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_16 :
    m9aab_00a_odBoxOk 5
      ⟨6691, 6707, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_17 :
    m9aab_00a_odBoxOk 5
      ⟨6707, 6723, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_18 :
    m9aab_00a_odBoxOk 5
      ⟨6723, 6739, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_19 :
    m9aab_00a_odBoxOk 5
      ⟨6739, 6755, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_20 :
    m9aab_00a_odBoxOk 5
      ⟨6755, 6787, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_21 :
    m9aab_00a_odBoxOk 5
      ⟨6787, 6819, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_22 :
    m9aab_00a_odBoxOk 5
      ⟨6819, 6851, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_23 :
    m9aab_00a_odBoxOk 5
      ⟨6851, 6883, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_24 :
    m9aab_00a_odBoxOk 5
      ⟨6883, 6915, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_25 :
    m9aab_00a_odBoxOk 5
      ⟨6915, 6947, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_26 :
    m9aab_00a_odBoxOk 5
      ⟨6947, 6979, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_27 :
    m9aab_00a_odBoxOk 5
      ⟨6979, 7011, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_28 :
    m9aab_00a_odBoxOk 5
      ⟨7011, 7043, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_29 :
    m9aab_00a_odBoxOk 5
      ⟨7043, 7059, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_30 :
    m9aab_00a_odBoxOk 5
      ⟨7059, 7075, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_31 :
    m9aab_00a_odBoxOk 5
      ⟨7075, 7091, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_32 :
    m9aab_00a_odBoxOk 5
      ⟨7091, 7107, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_33 :
    m9aab_00a_odBoxOk 5
      ⟨7107, 7123, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_34 :
    m9aab_00a_odBoxOk 5
      ⟨7123, 7139, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_35 :
    m9aab_00a_odBoxOk 5
      ⟨7139, 7155, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_36 :
    m9aab_00a_odBoxOk 5
      ⟨7155, 7171, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_37 :
    m9aab_00a_odBoxOk 5
      ⟨7171, 7187, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_38 :
    m9aab_00a_odBoxOk 5
      ⟨7187, 7203, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_39 :
    m9aab_00a_odBoxOk 5
      ⟨7203, 7219, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_40 :
    m9aab_00a_odBoxOk 5
      ⟨7219, 7235, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_41 :
    m9aab_00a_odBoxOk 5
      ⟨7235, 7251, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_42 :
    m9aab_00a_odBoxOk 5
      ⟨7251, 7267, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_43 :
    m9aab_00a_odBoxOk 5
      ⟨7267, 7283, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_44 :
    m9aab_00a_odBoxOk 5
      ⟨7283, 7299, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_45 :
    m9aab_00a_odBoxOk 5
      ⟨7299, 7315, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_46 :
    m9aab_00a_odBoxOk 5
      ⟨7315, 7347, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_47 :
    m9aab_00a_odBoxOk 5
      ⟨7347, 7379, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od5_g0_48 :
    m9aab_00a_odBoxOk 5
      ⟨7379, 7411, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private def m9aab_00a_od5_g0_boxes : List OddFastBox :=
  [⟨6403, 6435, 1024, 42, 14, 1, true⟩, ⟨6435, 6451, 1024, 42, 12, 1, true⟩,
   ⟨6451, 6467, 1024, 42, 12, 1, true⟩, ⟨6467, 6483, 1024, 42, 12, 1, true⟩,
   ⟨6483, 6499, 1024, 42, 12, 1, true⟩, ⟨6499, 6515, 1024, 42, 12, 1, true⟩,
   ⟨6515, 6531, 1024, 42, 12, 1, true⟩, ⟨6531, 6547, 1024, 42, 12, 1, true⟩,
   ⟨6547, 6563, 1024, 42, 12, 1, true⟩, ⟨6563, 6579, 1024, 42, 12, 1, true⟩,
   ⟨6579, 6595, 1024, 42, 12, 1, true⟩, ⟨6595, 6611, 1024, 42, 12, 1, true⟩,
   ⟨6611, 6627, 1024, 42, 12, 1, true⟩, ⟨6627, 6643, 1024, 42, 11, 1, true⟩,
   ⟨6643, 6675, 1024, 42, 15, 1, true⟩, ⟨6675, 6691, 1024, 42, 11, 1, false⟩,
   ⟨6691, 6707, 1024, 42, 11, 1, false⟩, ⟨6707, 6723, 1024, 42, 11, 1, false⟩,
   ⟨6723, 6739, 1024, 42, 11, 1, false⟩, ⟨6739, 6755, 1024, 42, 11, 1, false⟩,
   ⟨6755, 6787, 1024, 42, 14, 1, false⟩, ⟨6787, 6819, 1024, 42, 13, 1, false⟩,
   ⟨6819, 6851, 1024, 42, 12, 1, false⟩, ⟨6851, 6883, 1024, 42, 12, 1, false⟩,
   ⟨6883, 6915, 1024, 42, 12, 1, false⟩, ⟨6915, 6947, 1024, 42, 12, 1, false⟩,
   ⟨6947, 6979, 1024, 42, 12, 1, false⟩, ⟨6979, 7011, 1024, 42, 13, 1, false⟩,
   ⟨7011, 7043, 1024, 42, 14, 1, false⟩, ⟨7043, 7059, 1024, 42, 11, 1, false⟩,
   ⟨7059, 7075, 1024, 42, 11, 1, false⟩, ⟨7075, 7091, 1024, 42, 11, 1, false⟩,
   ⟨7091, 7107, 1024, 42, 11, 1, false⟩, ⟨7107, 7123, 1024, 42, 11, 1, false⟩,
   ⟨7123, 7139, 1024, 42, 11, 1, false⟩, ⟨7139, 7155, 1024, 42, 11, 1, false⟩,
   ⟨7155, 7171, 1024, 42, 11, 1, false⟩, ⟨7171, 7187, 1024, 41, 11, 1, false⟩,
   ⟨7187, 7203, 1024, 41, 11, 1, false⟩, ⟨7203, 7219, 1024, 41, 11, 1, false⟩,
   ⟨7219, 7235, 1024, 41, 11, 1, false⟩, ⟨7235, 7251, 1024, 41, 11, 1, false⟩,
   ⟨7251, 7267, 1024, 41, 11, 1, false⟩, ⟨7267, 7283, 1024, 41, 11, 1, false⟩,
   ⟨7283, 7299, 1024, 41, 11, 1, false⟩, ⟨7299, 7315, 1024, 41, 11, 1, false⟩,
   ⟨7315, 7347, 1024, 41, 13, 1, false⟩, ⟨7347, 7379, 1024, 41, 12, 1, false⟩,
   ⟨7379, 7411, 1024, 41, 11, 1, false⟩]
private theorem m9aab_00a_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_00a_pPos m9aab_00a_pNeg m9aab_00a_pPosCol m9aab_00a_pNegCol
      8240 8248 21860 21885 16000 5 48 1 7411 1024 6403 1024 m9aab_00a_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od5_g0_48 <|
  checkOddSegFast_nil (by decide)

private theorem m9aab_00a_od5_g0 :
    OnRect 8240 8248 21860 21885 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aab_00a_alpha 48 1 5
        6403 1024 7411 1024) :=
  m9aab_00a_gOddSeg 5 6403 1024 (by decide) 7411 1024 (by decide)
    m9aab_00a_od5_g0_boxes rfl m9aab_00a_od5_g0_ok

private theorem m9aab_00a_od6_g0_0 :
    m9aab_00a_odBoxOk 6
      ⟨7789, 7813, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od6_g0_1 :
    m9aab_00a_odBoxOk 6
      ⟨7813, 7837, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od6_g0_2 :
    m9aab_00a_odBoxOk 6
      ⟨7837, 7849, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od6_g0_3 :
    m9aab_00a_odBoxOk 6
      ⟨7849, 7861, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od6_g0_4 :
    m9aab_00a_odBoxOk 6
      ⟨7861, 7873, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od6_g0_5 :
    m9aab_00a_odBoxOk 6
      ⟨7873, 7885, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od6_g0_6 :
    m9aab_00a_odBoxOk 6
      ⟨7885, 7897, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od6_g0_7 :
    m9aab_00a_odBoxOk 6
      ⟨7897, 7909, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od6_g0_8 :
    m9aab_00a_odBoxOk 6
      ⟨7909, 7921, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od6_g0_9 :
    m9aab_00a_odBoxOk 6
      ⟨7921, 7945, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od6_g0_10 :
    m9aab_00a_odBoxOk 6
      ⟨7945, 7963, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od6_g0_11 :
    m9aab_00a_odBoxOk 6
      ⟨7963, 7981, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private def m9aab_00a_od6_g0_boxes : List OddFastBox :=
  [⟨7789, 7813, 1024, 41, 12, 1, false⟩, ⟨7813, 7837, 1024, 41, 13, 1, false⟩,
   ⟨7837, 7849, 1024, 41, 11, 1, false⟩, ⟨7849, 7861, 1024, 41, 11, 1, false⟩,
   ⟨7861, 7873, 1024, 41, 11, 1, false⟩, ⟨7873, 7885, 1024, 41, 11, 1, false⟩,
   ⟨7885, 7897, 1024, 41, 11, 1, false⟩, ⟨7897, 7909, 1024, 41, 11, 1, false⟩,
   ⟨7909, 7921, 1024, 41, 11, 1, false⟩, ⟨7921, 7945, 1024, 41, 14, 1, false⟩,
   ⟨7945, 7963, 1024, 41, 11, 1, false⟩, ⟨7963, 7981, 1024, 41, 11, 1, false⟩]
private theorem m9aab_00a_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_00a_pPos m9aab_00a_pNeg m9aab_00a_pPosCol m9aab_00a_pNegCol
      8240 8248 21860 21885 16000 6 48 1 7981 1024 7789 1024 m9aab_00a_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od6_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od6_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od6_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od6_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od6_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od6_g0_11 <|
  checkOddSegFast_nil (by decide)

private theorem m9aab_00a_od6_g0 :
    OnRect 8240 8248 21860 21885 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aab_00a_alpha 48 1 6
        7789 1024 7981 1024) :=
  m9aab_00a_gOddSeg 6 7789 1024 (by decide) 7981 1024 (by decide)
    m9aab_00a_od6_g0_boxes rfl m9aab_00a_od6_g0_ok

private theorem m9aab_00a_od7_g0_0 :
    m9aab_00a_odBoxOk 7
      ⟨8981, 9001, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od7_g0_1 :
    m9aab_00a_odBoxOk 7
      ⟨9001, 9021, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od7_g0_2 :
    m9aab_00a_odBoxOk 7
      ⟨9021, 9041, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od7_g0_3 :
    m9aab_00a_odBoxOk 7
      ⟨9041, 9061, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od7_g0_4 :
    m9aab_00a_odBoxOk 7
      ⟨9061, 9081, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od7_g0_5 :
    m9aab_00a_odBoxOk 7
      ⟨9081, 9101, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od7_g0_6 :
    m9aab_00a_odBoxOk 7
      ⟨9101, 9121, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od7_g0_7 :
    m9aab_00a_odBoxOk 7
      ⟨9121, 9141, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private def m9aab_00a_od7_g0_boxes : List OddFastBox :=
  [⟨8981, 9001, 1024, 40, 10, 1, false⟩, ⟨9001, 9021, 1024, 40, 10, 1, false⟩,
   ⟨9021, 9041, 1024, 40, 10, 1, false⟩, ⟨9041, 9061, 1024, 40, 10, 1, false⟩,
   ⟨9061, 9081, 1024, 40, 10, 1, false⟩, ⟨9081, 9101, 1024, 40, 10, 1, false⟩,
   ⟨9101, 9121, 1024, 40, 10, 1, false⟩, ⟨9121, 9141, 1024, 40, 10, 1, false⟩]
private theorem m9aab_00a_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_00a_pPos m9aab_00a_pNeg m9aab_00a_pPosCol m9aab_00a_pNegCol
      8240 8248 21860 21885 16000 7 48 1 9141 1024 8981 1024 m9aab_00a_od7_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od7_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od7_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od7_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od7_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od7_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od7_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od7_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od7_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9aab_00a_od7_g0 :
    OnRect 8240 8248 21860 21885 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aab_00a_alpha 48 1 7
        8981 1024 9141 1024) :=
  m9aab_00a_gOddSeg 7 8981 1024 (by decide) 9141 1024 (by decide)
    m9aab_00a_od7_g0_boxes rfl m9aab_00a_od7_g0_ok

private theorem m9aab_00a_od8_g0_0 :
    m9aab_00a_odBoxOk 8
      ⟨10383, 10397, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od8_g0_1 :
    m9aab_00a_odBoxOk 8
      ⟨10397, 10411, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od8_g0_2 :
    m9aab_00a_odBoxOk 8
      ⟨10411, 10425, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od8_g0_3 :
    m9aab_00a_odBoxOk 8
      ⟨10425, 10439, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od8_g0_4 :
    m9aab_00a_odBoxOk 8
      ⟨10439, 10453, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od8_g0_5 :
    m9aab_00a_odBoxOk 8
      ⟨10453, 10467, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od8_g0_6 :
    m9aab_00a_odBoxOk 8
      ⟨10467, 10481, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_00a_od8_g0_7 :
    m9aab_00a_odBoxOk 8
      ⟨10481, 10495, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
private def m9aab_00a_od8_g0_boxes : List OddFastBox :=
  [⟨10383, 10397, 1024, 38, 9, 1, false⟩, ⟨10397, 10411, 1024, 38, 9, 1, false⟩,
   ⟨10411, 10425, 1024, 38, 10, 1, false⟩, ⟨10425, 10439, 1024, 38, 10, 1, false⟩,
   ⟨10439, 10453, 1024, 38, 10, 1, false⟩, ⟨10453, 10467, 1024, 38, 9, 1, false⟩,
   ⟨10467, 10481, 1024, 38, 9, 1, false⟩, ⟨10481, 10495, 1024, 38, 9, 1, false⟩]
private theorem m9aab_00a_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aab_00a_pPos m9aab_00a_pNeg m9aab_00a_pPosCol m9aab_00a_pNegCol
      8240 8248 21860 21885 16000 8 48 1 10495 1024 10383 1024 m9aab_00a_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od8_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od8_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od8_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od8_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od8_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od8_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aab_00a_od8_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9aab_00a_od8_g0 :
    OnRect 8240 8248 21860 21885 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aab_00a_alpha 48 1 8
        10383 1024 10495 1024) :=
  m9aab_00a_gOddSeg 8 10383 1024 (by decide) 10495 1024 (by decide)
    m9aab_00a_od8_g0_boxes rfl m9aab_00a_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
