/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAA04aCore

/-!
# Tile-level gap boxes for `m9aaa_04a` (windows the parent `pcp013` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m9aaa_04a_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m9aaa_04a_m11 m9aaa_04a_m12 m9aaa_04a_m22
      m9aaa_04a_m11Col m9aaa_04a_m12Col m9aaa_04a_m22Col
      m9aaa_04a_hsI m9aaa_04a_hσI m9aaa_04a_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 8256 8264 21760 21785 16000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aaa_04a_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9aaa_04a_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m9aaa_04a_m11 m9aaa_04a_m12 m9aaa_04a_m22
    m9aaa_04a_m11Col m9aaa_04a_m12Col m9aaa_04a_m22Col
    (by decide) (by decide) (by decide) m9aaa_04a_mat_ok
    m9aaa_04a_m11Col_ok m9aaa_04a_m12Col_ok m9aaa_04a_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m9aaa_04a_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m9aaa_04a_pPos m9aaa_04a_pNeg
      m9aaa_04a_pPosCol m9aaa_04a_pNegCol
      8256 8264 21760 21785 16000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 8256 8264 21760 21785 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aaa_04a_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m9aaa_04a_δ0I.Mem s35_scale
      (((21760 + 21785 - (8256 + 8264) : ℤ) : ℝ) / ((2 * 16000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m9aaa_04a_hδI.Mem s35_scale
      (((21785 - 21760 + (8264 - 8256) : ℤ) : ℝ) / ((2 * 16000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9aaa_04a_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9aaa_04a_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m9aaa_04a_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m9aaa_04a_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9aaa_04a_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m9aaa_04a_psi_ok
    m9aaa_04a_pPosCol_ok m9aaa_04a_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m9aaa_04a_ev0_g0_0 :
    m9aaa_04a_evBoxOk 0
      ⟨192, 193, 64, 23, 7, 1⟩ = true := by
  decide +kernel
private def m9aaa_04a_ev0_g0_boxes : List EvenFastBox :=
  [⟨192, 193, 64, 23, 7, 1⟩]
private theorem m9aaa_04a_ev0_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9aaa_04a_m11 m9aaa_04a_m12 m9aaa_04a_m22
      m9aaa_04a_m11Col m9aaa_04a_m12Col m9aaa_04a_m22Col
      m9aaa_04a_hsI m9aaa_04a_hσI m9aaa_04a_heI
      0 48 1 193 64 192 64 m9aaa_04a_ev0_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_04a_ev0_g0_0 <|
  checkEvenSegFast_nil (by decide)

private theorem m9aaa_04a_ev0_g0 :
    OnRect 8256 8264 21760 21785 16000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aaa_04a_alpha 48 1 0
        192 64 193 64) :=
  m9aaa_04a_gEvenSeg 0 192 64 (by decide) 193 64 (by decide)
    m9aaa_04a_ev0_g0_boxes rfl m9aaa_04a_ev0_g0_ok

private theorem m9aaa_04a_ev2_g0_0 :
    m9aaa_04a_evBoxOk 2
      ⟨384, 385, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_ev2_g0_1 :
    m9aaa_04a_evBoxOk 2
      ⟨385, 386, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private def m9aaa_04a_ev2_g0_boxes : List EvenFastBox :=
  [⟨384, 385, 128, 23, 7, 1⟩, ⟨385, 386, 128, 23, 7, 1⟩]
private theorem m9aaa_04a_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9aaa_04a_m11 m9aaa_04a_m12 m9aaa_04a_m22
      m9aaa_04a_m11Col m9aaa_04a_m12Col m9aaa_04a_m22Col
      m9aaa_04a_hsI m9aaa_04a_hσI m9aaa_04a_heI
      2 48 1 386 128 384 128 m9aaa_04a_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_04a_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_04a_ev2_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem m9aaa_04a_ev2_g0 :
    OnRect 8256 8264 21760 21785 16000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aaa_04a_alpha 48 1 2
        384 128 386 128) :=
  m9aaa_04a_gEvenSeg 2 384 128 (by decide) 386 128 (by decide)
    m9aaa_04a_ev2_g0_boxes rfl m9aaa_04a_ev2_g0_ok

private theorem m9aaa_04a_ev2_g1_0 :
    m9aaa_04a_evBoxOk 2
      ⟨5601, 5610, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_ev2_g1_1 :
    m9aaa_04a_evBoxOk 2
      ⟨5610, 5619, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_ev2_g1_2 :
    m9aaa_04a_evBoxOk 2
      ⟨5619, 5628, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_ev2_g1_3 :
    m9aaa_04a_evBoxOk 2
      ⟨5628, 5637, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_ev2_g1_4 :
    m9aaa_04a_evBoxOk 2
      ⟨5637, 5646, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_ev2_g1_5 :
    m9aaa_04a_evBoxOk 2
      ⟨5646, 5655, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_ev2_g1_6 :
    m9aaa_04a_evBoxOk 2
      ⟨5655, 5664, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_ev2_g1_7 :
    m9aaa_04a_evBoxOk 2
      ⟨5664, 5673, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_ev2_g1_8 :
    m9aaa_04a_evBoxOk 2
      ⟨5673, 5682, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_ev2_g1_9 :
    m9aaa_04a_evBoxOk 2
      ⟨5682, 5691, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_ev2_g1_10 :
    m9aaa_04a_evBoxOk 2
      ⟨5691, 5700, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_ev2_g1_11 :
    m9aaa_04a_evBoxOk 2
      ⟨5700, 5709, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_ev2_g1_12 :
    m9aaa_04a_evBoxOk 2
      ⟨5709, 5718, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_ev2_g1_13 :
    m9aaa_04a_evBoxOk 2
      ⟨5718, 5727, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_ev2_g1_14 :
    m9aaa_04a_evBoxOk 2
      ⟨5727, 5736, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_ev2_g1_15 :
    m9aaa_04a_evBoxOk 2
      ⟨5736, 5745, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private def m9aaa_04a_ev2_g1_boxes : List EvenFastBox :=
  [⟨5601, 5610, 1024, 22, 7, 1⟩, ⟨5610, 5619, 1024, 22, 7, 1⟩, ⟨5619, 5628, 1024, 22, 7, 1⟩,
   ⟨5628, 5637, 1024, 22, 7, 1⟩, ⟨5637, 5646, 1024, 22, 7, 1⟩, ⟨5646, 5655, 1024, 22, 7, 1⟩,
   ⟨5655, 5664, 1024, 22, 7, 1⟩, ⟨5664, 5673, 1024, 22, 7, 1⟩, ⟨5673, 5682, 1024, 22, 7, 1⟩,
   ⟨5682, 5691, 1024, 22, 7, 1⟩, ⟨5691, 5700, 1024, 22, 7, 1⟩, ⟨5700, 5709, 1024, 22, 7, 1⟩,
   ⟨5709, 5718, 1024, 22, 7, 1⟩, ⟨5718, 5727, 1024, 22, 7, 1⟩, ⟨5727, 5736, 1024, 22, 7, 1⟩,
   ⟨5736, 5745, 1024, 22, 7, 1⟩]
private theorem m9aaa_04a_ev2_g1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9aaa_04a_m11 m9aaa_04a_m12 m9aaa_04a_m22
      m9aaa_04a_m11Col m9aaa_04a_m12Col m9aaa_04a_m22Col
      m9aaa_04a_hsI m9aaa_04a_hσI m9aaa_04a_heI
      2 48 1 5745 1024 5601 1024 m9aaa_04a_ev2_g1_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_04a_ev2_g1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_04a_ev2_g1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_04a_ev2_g1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_04a_ev2_g1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_04a_ev2_g1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_04a_ev2_g1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_04a_ev2_g1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_04a_ev2_g1_7 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_04a_ev2_g1_8 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_04a_ev2_g1_9 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_04a_ev2_g1_10 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_04a_ev2_g1_11 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_04a_ev2_g1_12 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_04a_ev2_g1_13 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_04a_ev2_g1_14 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_04a_ev2_g1_15 <|
  checkEvenSegFast_nil (by decide)

private theorem m9aaa_04a_ev2_g1 :
    OnRect 8256 8264 21760 21785 16000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aaa_04a_alpha 48 1 2
        5601 1024 5745 1024) :=
  m9aaa_04a_gEvenSeg 2 5601 1024 (by decide) 5745 1024 (by decide)
    m9aaa_04a_ev2_g1_boxes rfl m9aaa_04a_ev2_g1_ok

private theorem m9aaa_04a_ev4_g0_0 :
    m9aaa_04a_evBoxOk 4
      ⟨320, 321, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private def m9aaa_04a_ev4_g0_boxes : List EvenFastBox :=
  [⟨320, 321, 64, 22, 7, 1⟩]
private theorem m9aaa_04a_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9aaa_04a_m11 m9aaa_04a_m12 m9aaa_04a_m22
      m9aaa_04a_m11Col m9aaa_04a_m12Col m9aaa_04a_m22Col
      m9aaa_04a_hsI m9aaa_04a_hσI m9aaa_04a_heI
      4 48 1 321 64 320 64 m9aaa_04a_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_04a_ev4_g0_0 <|
  checkEvenSegFast_nil (by decide)

private theorem m9aaa_04a_ev4_g0 :
    OnRect 8256 8264 21760 21785 16000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aaa_04a_alpha 48 1 4
        320 64 321 64) :=
  m9aaa_04a_gEvenSeg 4 320 64 (by decide) 321 64 (by decide)
    m9aaa_04a_ev4_g0_boxes rfl m9aaa_04a_ev4_g0_ok

private theorem m9aaa_04a_ev4_g1_0 :
    m9aaa_04a_evBoxOk 4
      ⟨2743, 2747, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_ev4_g1_1 :
    m9aaa_04a_evBoxOk 4
      ⟨2747, 2751, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_ev4_g1_2 :
    m9aaa_04a_evBoxOk 4
      ⟨2751, 2755, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_ev4_g1_3 :
    m9aaa_04a_evBoxOk 4
      ⟨2755, 2759, 512, 22, 6, 1⟩ = true := by
  decide +kernel
private def m9aaa_04a_ev4_g1_boxes : List EvenFastBox :=
  [⟨2743, 2747, 512, 22, 6, 1⟩, ⟨2747, 2751, 512, 22, 6, 1⟩, ⟨2751, 2755, 512, 22, 6, 1⟩,
   ⟨2755, 2759, 512, 22, 6, 1⟩]
private theorem m9aaa_04a_ev4_g1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9aaa_04a_m11 m9aaa_04a_m12 m9aaa_04a_m22
      m9aaa_04a_m11Col m9aaa_04a_m12Col m9aaa_04a_m22Col
      m9aaa_04a_hsI m9aaa_04a_hσI m9aaa_04a_heI
      4 48 1 2759 512 2743 512 m9aaa_04a_ev4_g1_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_04a_ev4_g1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_04a_ev4_g1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_04a_ev4_g1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_04a_ev4_g1_3 <|
  checkEvenSegFast_nil (by decide)

private theorem m9aaa_04a_ev4_g1 :
    OnRect 8256 8264 21760 21785 16000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aaa_04a_alpha 48 1 4
        2743 512 2759 512) :=
  m9aaa_04a_gEvenSeg 4 2743 512 (by decide) 2759 512 (by decide)
    m9aaa_04a_ev4_g1_boxes rfl m9aaa_04a_ev4_g1_ok

private theorem m9aaa_04a_ev6_g0_0 :
    m9aaa_04a_evBoxOk 6
      ⟨896, 897, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_ev6_g0_1 :
    m9aaa_04a_evBoxOk 6
      ⟨897, 898, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private def m9aaa_04a_ev6_g0_boxes : List EvenFastBox :=
  [⟨896, 897, 128, 21, 6, 1⟩, ⟨897, 898, 128, 21, 6, 1⟩]
private theorem m9aaa_04a_ev6_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9aaa_04a_m11 m9aaa_04a_m12 m9aaa_04a_m22
      m9aaa_04a_m11Col m9aaa_04a_m12Col m9aaa_04a_m22Col
      m9aaa_04a_hsI m9aaa_04a_hσI m9aaa_04a_heI
      6 48 1 898 128 896 128 m9aaa_04a_ev6_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_04a_ev6_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_04a_ev6_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem m9aaa_04a_ev6_g0 :
    OnRect 8256 8264 21760 21785 16000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aaa_04a_alpha 48 1 6
        896 128 898 128) :=
  m9aaa_04a_gEvenSeg 6 896 128 (by decide) 898 128 (by decide)
    m9aaa_04a_ev6_g0_boxes rfl m9aaa_04a_ev6_g0_ok

private theorem m9aaa_04a_od0_g0_0 :
    m9aaa_04a_odBoxOk 0
      ⟨96, 97, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private def m9aaa_04a_od0_g0_boxes : List OddFastBox :=
  [⟨96, 97, 32, 45, 13, 1, false⟩]
private theorem m9aaa_04a_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aaa_04a_pPos m9aaa_04a_pNeg m9aaa_04a_pPosCol m9aaa_04a_pNegCol
      8256 8264 21760 21785 16000 0 48 1 97 32 96 32 m9aaa_04a_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m9aaa_04a_od0_g0 :
    OnRect 8256 8264 21760 21785 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aaa_04a_alpha 48 1 0
        96 32 97 32) :=
  m9aaa_04a_gOddSeg 0 96 32 (by decide) 97 32 (by decide)
    m9aaa_04a_od0_g0_boxes rfl m9aaa_04a_od0_g0_ok

private theorem m9aaa_04a_od0_g1_0 :
    m9aaa_04a_odBoxOk 0
      ⟨7547, 7575, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od0_g1_1 :
    m9aaa_04a_odBoxOk 0
      ⟨7575, 7603, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od0_g1_2 :
    m9aaa_04a_odBoxOk 0
      ⟨7603, 7631, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od0_g1_3 :
    m9aaa_04a_odBoxOk 0
      ⟨7631, 7659, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private def m9aaa_04a_od0_g1_boxes : List OddFastBox :=
  [⟨7547, 7575, 1024, 41, 11, 1, false⟩, ⟨7575, 7603, 1024, 41, 11, 1, false⟩,
   ⟨7603, 7631, 1024, 41, 11, 1, false⟩, ⟨7631, 7659, 1024, 41, 11, 1, false⟩]
private theorem m9aaa_04a_od0_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aaa_04a_pPos m9aaa_04a_pNeg m9aaa_04a_pPosCol m9aaa_04a_pNegCol
      8256 8264 21760 21785 16000 0 48 1 7659 1024 7547 1024 m9aaa_04a_od0_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od0_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od0_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od0_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od0_g1_3 <|
  checkOddSegFast_nil (by decide)

private theorem m9aaa_04a_od0_g1 :
    OnRect 8256 8264 21760 21785 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aaa_04a_alpha 48 1 0
        7547 1024 7659 1024) :=
  m9aaa_04a_gOddSeg 0 7547 1024 (by decide) 7659 1024 (by decide)
    m9aaa_04a_od0_g1_boxes rfl m9aaa_04a_od0_g1_ok

private theorem m9aaa_04a_od1_g0_0 :
    m9aaa_04a_odBoxOk 1
      ⟨128, 129, 64, 46, 14, 1, true⟩ = true := by
  decide +kernel
private def m9aaa_04a_od1_g0_boxes : List OddFastBox :=
  [⟨128, 129, 64, 46, 14, 1, true⟩]
private theorem m9aaa_04a_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aaa_04a_pPos m9aaa_04a_pNeg m9aaa_04a_pPosCol m9aaa_04a_pNegCol
      8256 8264 21760 21785 16000 1 48 1 129 64 128 64 m9aaa_04a_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od1_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m9aaa_04a_od1_g0 :
    OnRect 8256 8264 21760 21785 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aaa_04a_alpha 48 1 1
        128 64 129 64) :=
  m9aaa_04a_gOddSeg 1 128 64 (by decide) 129 64 (by decide)
    m9aaa_04a_od1_g0_boxes rfl m9aaa_04a_od1_g0_ok

private theorem m9aaa_04a_od2_g0_0 :
    m9aaa_04a_odBoxOk 2
      ⟨1749, 1765, 512, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_1 :
    m9aaa_04a_odBoxOk 2
      ⟨1765, 1781, 512, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_2 :
    m9aaa_04a_odBoxOk 2
      ⟨1781, 1797, 512, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_3 :
    m9aaa_04a_odBoxOk 2
      ⟨1797, 1805, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_4 :
    m9aaa_04a_odBoxOk 2
      ⟨1805, 1813, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_5 :
    m9aaa_04a_odBoxOk 2
      ⟨1813, 1821, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_6 :
    m9aaa_04a_odBoxOk 2
      ⟨1821, 1829, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_7 :
    m9aaa_04a_odBoxOk 2
      ⟨1829, 1837, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_8 :
    m9aaa_04a_odBoxOk 2
      ⟨1837, 1845, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_9 :
    m9aaa_04a_odBoxOk 2
      ⟨1845, 1853, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_10 :
    m9aaa_04a_odBoxOk 2
      ⟨1853, 1861, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_11 :
    m9aaa_04a_odBoxOk 2
      ⟨1861, 1869, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_12 :
    m9aaa_04a_odBoxOk 2
      ⟨1869, 1877, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_13 :
    m9aaa_04a_odBoxOk 2
      ⟨1877, 1885, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_14 :
    m9aaa_04a_odBoxOk 2
      ⟨1885, 1893, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_15 :
    m9aaa_04a_odBoxOk 2
      ⟨1893, 1901, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_16 :
    m9aaa_04a_odBoxOk 2
      ⟨1901, 1909, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_17 :
    m9aaa_04a_odBoxOk 2
      ⟨1909, 1917, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_18 :
    m9aaa_04a_odBoxOk 2
      ⟨1917, 1925, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_19 :
    m9aaa_04a_odBoxOk 2
      ⟨1925, 1933, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_20 :
    m9aaa_04a_odBoxOk 2
      ⟨1933, 1941, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_21 :
    m9aaa_04a_odBoxOk 2
      ⟨1941, 1949, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_22 :
    m9aaa_04a_odBoxOk 2
      ⟨1949, 1957, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_23 :
    m9aaa_04a_odBoxOk 2
      ⟨1957, 1965, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_24 :
    m9aaa_04a_odBoxOk 2
      ⟨1965, 1973, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_25 :
    m9aaa_04a_odBoxOk 2
      ⟨1973, 1981, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_26 :
    m9aaa_04a_odBoxOk 2
      ⟨1981, 1989, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_27 :
    m9aaa_04a_odBoxOk 2
      ⟨1989, 1997, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_28 :
    m9aaa_04a_odBoxOk 2
      ⟨1997, 2005, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_29 :
    m9aaa_04a_odBoxOk 2
      ⟨2005, 2013, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_30 :
    m9aaa_04a_odBoxOk 2
      ⟨2013, 2021, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_31 :
    m9aaa_04a_odBoxOk 2
      ⟨2021, 2029, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_32 :
    m9aaa_04a_odBoxOk 2
      ⟨2029, 2037, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_33 :
    m9aaa_04a_odBoxOk 2
      ⟨2037, 2045, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_34 :
    m9aaa_04a_odBoxOk 2
      ⟨2045, 2053, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_35 :
    m9aaa_04a_odBoxOk 2
      ⟨2053, 2061, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_36 :
    m9aaa_04a_odBoxOk 2
      ⟨2061, 2069, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_37 :
    m9aaa_04a_odBoxOk 2
      ⟨2069, 2077, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_38 :
    m9aaa_04a_odBoxOk 2
      ⟨2077, 2085, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_39 :
    m9aaa_04a_odBoxOk 2
      ⟨2085, 2093, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_40 :
    m9aaa_04a_odBoxOk 2
      ⟨2093, 2101, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_41 :
    m9aaa_04a_odBoxOk 2
      ⟨2101, 2109, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_42 :
    m9aaa_04a_odBoxOk 2
      ⟨2109, 2117, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_43 :
    m9aaa_04a_odBoxOk 2
      ⟨2117, 2125, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_44 :
    m9aaa_04a_odBoxOk 2
      ⟨2125, 2133, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_45 :
    m9aaa_04a_odBoxOk 2
      ⟨2133, 2141, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_46 :
    m9aaa_04a_odBoxOk 2
      ⟨2141, 2149, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_47 :
    m9aaa_04a_odBoxOk 2
      ⟨2149, 2157, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_48 :
    m9aaa_04a_odBoxOk 2
      ⟨2157, 2165, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_49 :
    m9aaa_04a_odBoxOk 2
      ⟨2165, 2173, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_50 :
    m9aaa_04a_odBoxOk 2
      ⟨2173, 2181, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_51 :
    m9aaa_04a_odBoxOk 2
      ⟨2181, 2189, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_52 :
    m9aaa_04a_odBoxOk 2
      ⟨2189, 2197, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_53 :
    m9aaa_04a_odBoxOk 2
      ⟨2197, 2205, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_54 :
    m9aaa_04a_odBoxOk 2
      ⟨2205, 2213, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_55 :
    m9aaa_04a_odBoxOk 2
      ⟨2213, 2221, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_56 :
    m9aaa_04a_odBoxOk 2
      ⟨2221, 2229, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_57 :
    m9aaa_04a_odBoxOk 2
      ⟨2229, 2237, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_58 :
    m9aaa_04a_odBoxOk 2
      ⟨2237, 2245, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_59 :
    m9aaa_04a_odBoxOk 2
      ⟨2245, 2253, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_60 :
    m9aaa_04a_odBoxOk 2
      ⟨2253, 2261, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_61 :
    m9aaa_04a_odBoxOk 2
      ⟨2261, 2269, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_62 :
    m9aaa_04a_odBoxOk 2
      ⟨2269, 2277, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_63 :
    m9aaa_04a_odBoxOk 2
      ⟨2277, 2285, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_64 :
    m9aaa_04a_odBoxOk 2
      ⟨2285, 2293, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_65 :
    m9aaa_04a_odBoxOk 2
      ⟨2293, 2301, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_66 :
    m9aaa_04a_odBoxOk 2
      ⟨2301, 2309, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_67 :
    m9aaa_04a_odBoxOk 2
      ⟨2309, 2317, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_68 :
    m9aaa_04a_odBoxOk 2
      ⟨2317, 2325, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_69 :
    m9aaa_04a_odBoxOk 2
      ⟨2325, 2333, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_70 :
    m9aaa_04a_odBoxOk 2
      ⟨2333, 2341, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_71 :
    m9aaa_04a_odBoxOk 2
      ⟨2341, 2349, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_72 :
    m9aaa_04a_odBoxOk 2
      ⟨2349, 2357, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_73 :
    m9aaa_04a_odBoxOk 2
      ⟨2357, 2365, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_74 :
    m9aaa_04a_odBoxOk 2
      ⟨2365, 2373, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_75 :
    m9aaa_04a_odBoxOk 2
      ⟨2373, 2381, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_76 :
    m9aaa_04a_odBoxOk 2
      ⟨2381, 2389, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_77 :
    m9aaa_04a_odBoxOk 2
      ⟨2389, 2397, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_78 :
    m9aaa_04a_odBoxOk 2
      ⟨2397, 2405, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_79 :
    m9aaa_04a_odBoxOk 2
      ⟨2405, 2413, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_80 :
    m9aaa_04a_odBoxOk 2
      ⟨2413, 2421, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_81 :
    m9aaa_04a_odBoxOk 2
      ⟨2421, 2437, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_82 :
    m9aaa_04a_odBoxOk 2
      ⟨2437, 2453, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_83 :
    m9aaa_04a_odBoxOk 2
      ⟨2453, 2469, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_84 :
    m9aaa_04a_odBoxOk 2
      ⟨2469, 2485, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_85 :
    m9aaa_04a_odBoxOk 2
      ⟨2485, 2501, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_86 :
    m9aaa_04a_odBoxOk 2
      ⟨2501, 2517, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_87 :
    m9aaa_04a_odBoxOk 2
      ⟨2517, 2533, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_88 :
    m9aaa_04a_odBoxOk 2
      ⟨2533, 2549, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_89 :
    m9aaa_04a_odBoxOk 2
      ⟨2549, 2565, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_90 :
    m9aaa_04a_odBoxOk 2
      ⟨2565, 2581, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od2_g0_91 :
    m9aaa_04a_odBoxOk 2
      ⟨2581, 2597, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private def m9aaa_04a_od2_g0_boxes_c0 : List OddFastBox :=
  [⟨1749, 1765, 512, 45, 11, 1, true⟩, ⟨1765, 1781, 512, 45, 11, 1, true⟩,
   ⟨1781, 1797, 512, 45, 12, 1, true⟩, ⟨1797, 1805, 512, 45, 11, 1, false⟩,
   ⟨1805, 1813, 512, 45, 11, 1, false⟩, ⟨1813, 1821, 512, 45, 12, 1, false⟩,
   ⟨1821, 1829, 512, 45, 12, 1, false⟩, ⟨1829, 1837, 512, 45, 12, 1, false⟩,
   ⟨1837, 1845, 512, 45, 12, 1, false⟩, ⟨1845, 1853, 512, 45, 12, 1, false⟩,
   ⟨1853, 1861, 512, 45, 12, 1, false⟩, ⟨1861, 1869, 512, 45, 12, 1, false⟩,
   ⟨1869, 1877, 512, 45, 13, 1, false⟩, ⟨1877, 1885, 512, 45, 13, 1, false⟩,
   ⟨1885, 1893, 512, 45, 13, 1, false⟩, ⟨1893, 1901, 512, 45, 13, 1, false⟩,
   ⟨1901, 1909, 512, 45, 13, 1, false⟩, ⟨1909, 1917, 512, 45, 13, 1, false⟩,
   ⟨1917, 1925, 512, 45, 13, 1, false⟩, ⟨1925, 1933, 512, 45, 13, 1, false⟩,
   ⟨1933, 1941, 512, 45, 13, 1, false⟩, ⟨1941, 1949, 512, 45, 13, 1, false⟩,
   ⟨1949, 1957, 512, 45, 13, 1, false⟩, ⟨1957, 1965, 512, 45, 13, 1, false⟩,
   ⟨1965, 1973, 512, 45, 13, 1, false⟩, ⟨1973, 1981, 512, 45, 13, 1, false⟩,
   ⟨1981, 1989, 512, 45, 12, 1, false⟩, ⟨1989, 1997, 512, 45, 12, 1, false⟩,
   ⟨1997, 2005, 512, 45, 12, 1, false⟩, ⟨2005, 2013, 512, 45, 12, 1, false⟩,
   ⟨2013, 2021, 512, 45, 12, 1, false⟩, ⟨2021, 2029, 512, 45, 12, 1, false⟩,
   ⟨2029, 2037, 512, 45, 12, 1, false⟩, ⟨2037, 2045, 512, 45, 12, 1, false⟩,
   ⟨2045, 2053, 512, 45, 12, 1, false⟩, ⟨2053, 2061, 512, 44, 12, 1, false⟩,
   ⟨2061, 2069, 512, 44, 12, 1, false⟩, ⟨2069, 2077, 512, 44, 12, 1, false⟩,
   ⟨2077, 2085, 512, 44, 12, 1, false⟩, ⟨2085, 2093, 512, 44, 13, 1, false⟩,
   ⟨2093, 2101, 512, 44, 13, 1, false⟩, ⟨2101, 2109, 512, 44, 13, 1, false⟩,
   ⟨2109, 2117, 512, 44, 13, 1, false⟩, ⟨2117, 2125, 512, 44, 13, 1, false⟩,
   ⟨2125, 2133, 512, 44, 13, 1, false⟩, ⟨2133, 2141, 512, 44, 13, 1, false⟩,
   ⟨2141, 2149, 512, 44, 13, 1, false⟩, ⟨2149, 2157, 512, 44, 13, 1, false⟩,
   ⟨2157, 2165, 512, 44, 13, 1, false⟩, ⟨2165, 2173, 512, 44, 13, 1, false⟩,
   ⟨2173, 2181, 512, 44, 13, 1, false⟩, ⟨2181, 2189, 512, 44, 13, 1, false⟩,
   ⟨2189, 2197, 512, 44, 13, 1, false⟩, ⟨2197, 2205, 512, 44, 13, 1, false⟩,
   ⟨2205, 2213, 512, 44, 13, 1, false⟩, ⟨2213, 2221, 512, 44, 13, 1, false⟩,
   ⟨2221, 2229, 512, 44, 14, 1, false⟩, ⟨2229, 2237, 512, 44, 14, 1, false⟩,
   ⟨2237, 2245, 512, 44, 14, 1, false⟩, ⟨2245, 2253, 512, 44, 14, 1, false⟩]
private def m9aaa_04a_od2_g0_boxes_c1 : List OddFastBox :=
  [⟨2253, 2261, 512, 44, 14, 1, false⟩, ⟨2261, 2269, 512, 44, 14, 1, false⟩,
   ⟨2269, 2277, 512, 44, 14, 1, false⟩, ⟨2277, 2285, 512, 44, 13, 1, false⟩,
   ⟨2285, 2293, 512, 44, 13, 1, false⟩, ⟨2293, 2301, 512, 44, 13, 1, false⟩,
   ⟨2301, 2309, 512, 44, 13, 1, false⟩, ⟨2309, 2317, 512, 44, 13, 1, false⟩,
   ⟨2317, 2325, 512, 44, 13, 1, false⟩, ⟨2325, 2333, 512, 44, 13, 1, false⟩,
   ⟨2333, 2341, 512, 44, 13, 1, false⟩, ⟨2341, 2349, 512, 44, 13, 1, false⟩,
   ⟨2349, 2357, 512, 44, 12, 1, false⟩, ⟨2357, 2365, 512, 44, 12, 1, false⟩,
   ⟨2365, 2373, 512, 44, 12, 1, false⟩, ⟨2373, 2381, 512, 44, 12, 1, false⟩,
   ⟨2381, 2389, 512, 44, 12, 1, false⟩, ⟨2389, 2397, 512, 44, 11, 1, false⟩,
   ⟨2397, 2405, 512, 44, 11, 1, false⟩, ⟨2405, 2413, 512, 44, 11, 1, false⟩,
   ⟨2413, 2421, 512, 44, 11, 1, false⟩, ⟨2421, 2437, 512, 44, 14, 1, false⟩,
   ⟨2437, 2453, 512, 44, 13, 1, false⟩, ⟨2453, 2469, 512, 44, 13, 1, false⟩,
   ⟨2469, 2485, 512, 44, 12, 1, false⟩, ⟨2485, 2501, 512, 44, 12, 1, false⟩,
   ⟨2501, 2517, 512, 44, 11, 1, false⟩, ⟨2517, 2533, 512, 44, 11, 1, false⟩,
   ⟨2533, 2549, 512, 44, 11, 1, false⟩, ⟨2549, 2565, 512, 44, 11, 1, false⟩,
   ⟨2565, 2581, 512, 43, 11, 1, false⟩, ⟨2581, 2597, 512, 43, 11, 1, false⟩]
private def m9aaa_04a_od2_g0_boxes : List OddFastBox :=
  m9aaa_04a_od2_g0_boxes_c0 ++ m9aaa_04a_od2_g0_boxes_c1
private theorem m9aaa_04a_od2_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aaa_04a_pPos m9aaa_04a_pNeg m9aaa_04a_pPosCol m9aaa_04a_pNegCol
      8256 8264 21760 21785 16000 2 48 1 2597 512
      2253 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aaa_04a_pPos m9aaa_04a_pNeg m9aaa_04a_pPosCol m9aaa_04a_pNegCol
      8256 8264 21760 21785 16000 2 48 1 2597 512
      1749 512 (m9aaa_04a_od2_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_59 <|
  hr
private theorem m9aaa_04a_od2_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aaa_04a_pPos m9aaa_04a_pNeg m9aaa_04a_pPosCol m9aaa_04a_pNegCol
      8256 8264 21760 21785 16000 2 48 1 2597 512
      2253 512 m9aaa_04a_od2_g0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_83 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_84 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_85 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_86 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_87 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_88 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_89 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_90 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od2_g0_91 <|
  checkOddSegFast_nil (by decide)
private theorem m9aaa_04a_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aaa_04a_pPos m9aaa_04a_pNeg m9aaa_04a_pPosCol m9aaa_04a_pNegCol
      8256 8264 21760 21785 16000 2 48 1 2597 512
      1749 512 m9aaa_04a_od2_g0_boxes = true :=
  m9aaa_04a_od2_g0_ok_s0 <|
  m9aaa_04a_od2_g0_ok_last

private theorem m9aaa_04a_od2_g0 :
    OnRect 8256 8264 21760 21785 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aaa_04a_alpha 48 1 2
        1749 512 2597 512) :=
  m9aaa_04a_gOddSeg 2 1749 512 (by decide) 2597 512 (by decide)
    m9aaa_04a_od2_g0_boxes rfl m9aaa_04a_od2_g0_ok

private theorem m9aaa_04a_od3_g0_0 :
    m9aaa_04a_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_1 :
    m9aaa_04a_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_2 :
    m9aaa_04a_odBoxOk 3
      ⟨130, 131, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_3 :
    m9aaa_04a_odBoxOk 3
      ⟨131, 132, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_4 :
    m9aaa_04a_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_5 :
    m9aaa_04a_odBoxOk 3
      ⟨133, 134, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_6 :
    m9aaa_04a_odBoxOk 3
      ⟨134, 135, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_7 :
    m9aaa_04a_odBoxOk 3
      ⟨270, 271, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_8 :
    m9aaa_04a_odBoxOk 3
      ⟨271, 272, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_9 :
    m9aaa_04a_odBoxOk 3
      ⟨272, 273, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_10 :
    m9aaa_04a_odBoxOk 3
      ⟨273, 274, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_11 :
    m9aaa_04a_odBoxOk 3
      ⟨274, 275, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_12 :
    m9aaa_04a_odBoxOk 3
      ⟨275, 276, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_13 :
    m9aaa_04a_odBoxOk 3
      ⟨276, 277, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_14 :
    m9aaa_04a_odBoxOk 3
      ⟨277, 278, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_15 :
    m9aaa_04a_odBoxOk 3
      ⟨278, 279, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_16 :
    m9aaa_04a_odBoxOk 3
      ⟨279, 280, 64, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_17 :
    m9aaa_04a_odBoxOk 3
      ⟨560, 561, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_18 :
    m9aaa_04a_odBoxOk 3
      ⟨561, 562, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_19 :
    m9aaa_04a_odBoxOk 3
      ⟨562, 563, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_20 :
    m9aaa_04a_odBoxOk 3
      ⟨563, 564, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_21 :
    m9aaa_04a_odBoxOk 3
      ⟨564, 565, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_22 :
    m9aaa_04a_odBoxOk 3
      ⟨565, 566, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_23 :
    m9aaa_04a_odBoxOk 3
      ⟨566, 567, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_24 :
    m9aaa_04a_odBoxOk 3
      ⟨567, 568, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_25 :
    m9aaa_04a_odBoxOk 3
      ⟨568, 569, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_26 :
    m9aaa_04a_odBoxOk 3
      ⟨569, 570, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_27 :
    m9aaa_04a_odBoxOk 3
      ⟨570, 571, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_28 :
    m9aaa_04a_odBoxOk 3
      ⟨571, 572, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_29 :
    m9aaa_04a_odBoxOk 3
      ⟨572, 573, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_30 :
    m9aaa_04a_odBoxOk 3
      ⟨573, 575, 128, 44, 17, 5, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_31 :
    m9aaa_04a_odBoxOk 3
      ⟨575, 577, 128, 44, 18, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_32 :
    m9aaa_04a_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_33 :
    m9aaa_04a_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_34 :
    m9aaa_04a_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_35 :
    m9aaa_04a_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_36 :
    m9aaa_04a_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_37 :
    m9aaa_04a_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_38 :
    m9aaa_04a_odBoxOk 3
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_39 :
    m9aaa_04a_odBoxOk 3
      ⟨584, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_40 :
    m9aaa_04a_odBoxOk 3
      ⟨585, 587, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_41 :
    m9aaa_04a_odBoxOk 3
      ⟨587, 589, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_42 :
    m9aaa_04a_odBoxOk 3
      ⟨589, 591, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_43 :
    m9aaa_04a_odBoxOk 3
      ⟨591, 593, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_44 :
    m9aaa_04a_odBoxOk 3
      ⟨593, 595, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_45 :
    m9aaa_04a_odBoxOk 3
      ⟨595, 597, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_46 :
    m9aaa_04a_odBoxOk 3
      ⟨597, 599, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_47 :
    m9aaa_04a_odBoxOk 3
      ⟨599, 601, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_48 :
    m9aaa_04a_odBoxOk 3
      ⟨601, 603, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_49 :
    m9aaa_04a_odBoxOk 3
      ⟨603, 605, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_50 :
    m9aaa_04a_odBoxOk 3
      ⟨605, 607, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_51 :
    m9aaa_04a_odBoxOk 3
      ⟨607, 609, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_52 :
    m9aaa_04a_odBoxOk 3
      ⟨609, 611, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_53 :
    m9aaa_04a_odBoxOk 3
      ⟨611, 613, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_54 :
    m9aaa_04a_odBoxOk 3
      ⟨613, 615, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_55 :
    m9aaa_04a_odBoxOk 3
      ⟨615, 617, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_56 :
    m9aaa_04a_odBoxOk 3
      ⟨617, 619, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_57 :
    m9aaa_04a_odBoxOk 3
      ⟨619, 621, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_58 :
    m9aaa_04a_odBoxOk 3
      ⟨621, 623, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_59 :
    m9aaa_04a_odBoxOk 3
      ⟨623, 625, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_60 :
    m9aaa_04a_odBoxOk 3
      ⟨625, 627, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_61 :
    m9aaa_04a_odBoxOk 3
      ⟨627, 629, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_62 :
    m9aaa_04a_odBoxOk 3
      ⟨629, 631, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_63 :
    m9aaa_04a_odBoxOk 3
      ⟨631, 633, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_64 :
    m9aaa_04a_odBoxOk 3
      ⟨633, 635, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_65 :
    m9aaa_04a_odBoxOk 3
      ⟨635, 637, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_66 :
    m9aaa_04a_odBoxOk 3
      ⟨637, 639, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_67 :
    m9aaa_04a_odBoxOk 3
      ⟨639, 641, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_68 :
    m9aaa_04a_odBoxOk 3
      ⟨641, 643, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_69 :
    m9aaa_04a_odBoxOk 3
      ⟨643, 645, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_70 :
    m9aaa_04a_odBoxOk 3
      ⟨645, 647, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_71 :
    m9aaa_04a_odBoxOk 3
      ⟨647, 649, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_72 :
    m9aaa_04a_odBoxOk 3
      ⟨649, 651, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_73 :
    m9aaa_04a_odBoxOk 3
      ⟨651, 655, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_74 :
    m9aaa_04a_odBoxOk 3
      ⟨655, 659, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_75 :
    m9aaa_04a_odBoxOk 3
      ⟨659, 663, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_76 :
    m9aaa_04a_odBoxOk 3
      ⟨663, 667, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_77 :
    m9aaa_04a_odBoxOk 3
      ⟨667, 671, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_78 :
    m9aaa_04a_odBoxOk 3
      ⟨671, 675, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_79 :
    m9aaa_04a_odBoxOk 3
      ⟨675, 679, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_80 :
    m9aaa_04a_odBoxOk 3
      ⟨679, 683, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od3_g0_81 :
    m9aaa_04a_odBoxOk 3
      ⟨683, 690, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private def m9aaa_04a_od3_g0_boxes_c0 : List OddFastBox :=
  [⟨128, 129, 32, 44, 12, 1, true⟩, ⟨129, 130, 32, 44, 12, 1, true⟩,
   ⟨130, 131, 32, 44, 13, 1, true⟩, ⟨131, 132, 32, 44, 13, 1, true⟩,
   ⟨132, 133, 32, 44, 13, 1, true⟩, ⟨133, 134, 32, 44, 14, 1, true⟩,
   ⟨134, 135, 32, 44, 15, 1, true⟩, ⟨270, 271, 64, 44, 13, 1, true⟩,
   ⟨271, 272, 64, 44, 13, 1, true⟩, ⟨272, 273, 64, 44, 13, 1, true⟩,
   ⟨273, 274, 64, 44, 13, 1, true⟩, ⟨274, 275, 64, 44, 14, 1, true⟩,
   ⟨275, 276, 64, 44, 14, 1, true⟩, ⟨276, 277, 64, 44, 14, 1, true⟩,
   ⟨277, 278, 64, 44, 15, 1, true⟩, ⟨278, 279, 64, 44, 16, 1, true⟩,
   ⟨279, 280, 64, 44, 16, 4, true⟩, ⟨560, 561, 128, 44, 14, 1, true⟩,
   ⟨561, 562, 128, 44, 14, 1, true⟩, ⟨562, 563, 128, 44, 15, 1, true⟩,
   ⟨563, 564, 128, 44, 15, 1, true⟩, ⟨564, 565, 128, 44, 15, 1, true⟩,
   ⟨565, 566, 128, 44, 15, 1, true⟩, ⟨566, 567, 128, 44, 15, 1, true⟩,
   ⟨567, 568, 128, 44, 15, 1, true⟩, ⟨568, 569, 128, 44, 15, 1, true⟩,
   ⟨569, 570, 128, 44, 15, 1, true⟩, ⟨570, 571, 128, 44, 15, 1, true⟩,
   ⟨571, 572, 128, 44, 14, 1, true⟩, ⟨572, 573, 128, 44, 14, 1, true⟩,
   ⟨573, 575, 128, 44, 17, 5, true⟩, ⟨575, 577, 128, 44, 18, 1, true⟩,
   ⟨577, 578, 128, 44, 14, 1, false⟩, ⟨578, 579, 128, 44, 14, 1, false⟩,
   ⟨579, 580, 128, 44, 14, 1, false⟩, ⟨580, 581, 128, 44, 14, 1, false⟩,
   ⟨581, 582, 128, 44, 14, 1, false⟩, ⟨582, 583, 128, 44, 14, 1, false⟩,
   ⟨583, 584, 128, 44, 13, 1, false⟩, ⟨584, 585, 128, 44, 13, 1, false⟩,
   ⟨585, 587, 128, 44, 16, 1, false⟩, ⟨587, 589, 128, 44, 15, 1, false⟩,
   ⟨589, 591, 128, 44, 14, 1, false⟩, ⟨591, 593, 128, 44, 14, 1, false⟩,
   ⟨593, 595, 128, 44, 14, 1, false⟩, ⟨595, 597, 128, 44, 14, 1, false⟩,
   ⟨597, 599, 128, 44, 13, 1, false⟩, ⟨599, 601, 128, 44, 13, 1, false⟩,
   ⟨601, 603, 128, 44, 13, 1, false⟩, ⟨603, 605, 128, 44, 13, 1, false⟩,
   ⟨605, 607, 128, 44, 13, 1, false⟩, ⟨607, 609, 128, 44, 13, 1, false⟩,
   ⟨609, 611, 128, 44, 13, 1, false⟩, ⟨611, 613, 128, 44, 13, 1, false⟩,
   ⟨613, 615, 128, 44, 13, 1, false⟩, ⟨615, 617, 128, 44, 13, 1, false⟩,
   ⟨617, 619, 128, 44, 12, 1, false⟩, ⟨619, 621, 128, 44, 12, 1, false⟩,
   ⟨621, 623, 128, 44, 12, 1, false⟩, ⟨623, 625, 128, 44, 12, 1, false⟩]
private def m9aaa_04a_od3_g0_boxes_c1 : List OddFastBox :=
  [⟨625, 627, 128, 44, 12, 1, false⟩, ⟨627, 629, 128, 44, 12, 1, false⟩,
   ⟨629, 631, 128, 44, 12, 1, false⟩, ⟨631, 633, 128, 44, 12, 1, false⟩,
   ⟨633, 635, 128, 44, 12, 1, false⟩, ⟨635, 637, 128, 44, 12, 1, false⟩,
   ⟨637, 639, 128, 44, 12, 1, false⟩, ⟨639, 641, 128, 44, 12, 1, false⟩,
   ⟨641, 643, 128, 43, 12, 1, false⟩, ⟨643, 645, 128, 43, 12, 1, false⟩,
   ⟨645, 647, 128, 43, 12, 1, false⟩, ⟨647, 649, 128, 43, 12, 1, false⟩,
   ⟨649, 651, 128, 43, 12, 1, false⟩, ⟨651, 655, 128, 43, 14, 1, false⟩,
   ⟨655, 659, 128, 43, 13, 1, false⟩, ⟨659, 663, 128, 43, 12, 1, false⟩,
   ⟨663, 667, 128, 43, 12, 1, false⟩, ⟨667, 671, 128, 43, 12, 1, false⟩,
   ⟨671, 675, 128, 43, 12, 1, false⟩, ⟨675, 679, 128, 43, 11, 1, false⟩,
   ⟨679, 683, 128, 43, 11, 1, false⟩, ⟨683, 690, 128, 43, 14, 1, false⟩]
private def m9aaa_04a_od3_g0_boxes : List OddFastBox :=
  m9aaa_04a_od3_g0_boxes_c0 ++ m9aaa_04a_od3_g0_boxes_c1
private theorem m9aaa_04a_od3_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aaa_04a_pPos m9aaa_04a_pNeg m9aaa_04a_pPosCol m9aaa_04a_pNegCol
      8256 8264 21760 21785 16000 3 48 1 690 128
      625 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aaa_04a_pPos m9aaa_04a_pNeg m9aaa_04a_pPosCol m9aaa_04a_pNegCol
      8256 8264 21760 21785 16000 3 48 1 690 128
      128 32 (m9aaa_04a_od3_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_59 <|
  hr
private theorem m9aaa_04a_od3_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aaa_04a_pPos m9aaa_04a_pNeg m9aaa_04a_pPosCol m9aaa_04a_pNegCol
      8256 8264 21760 21785 16000 3 48 1 690 128
      625 128 m9aaa_04a_od3_g0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od3_g0_81 <|
  checkOddSegFast_nil (by decide)
private theorem m9aaa_04a_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aaa_04a_pPos m9aaa_04a_pNeg m9aaa_04a_pPosCol m9aaa_04a_pNegCol
      8256 8264 21760 21785 16000 3 48 1 690 128
      128 32 m9aaa_04a_od3_g0_boxes = true :=
  m9aaa_04a_od3_g0_ok_s0 <|
  m9aaa_04a_od3_g0_ok_last

private theorem m9aaa_04a_od3_g0 :
    OnRect 8256 8264 21760 21785 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aaa_04a_alpha 48 1 3
        128 32 690 128) :=
  m9aaa_04a_gOddSeg 3 128 32 (by decide) 690 128 (by decide)
    m9aaa_04a_od3_g0_boxes rfl m9aaa_04a_od3_g0_ok

private theorem m9aaa_04a_od4_g0_0 :
    m9aaa_04a_odBoxOk 4
      ⟨6128, 6145, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od4_g0_1 :
    m9aaa_04a_odBoxOk 4
      ⟨6145, 6162, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od4_g0_2 :
    m9aaa_04a_odBoxOk 4
      ⟨6162, 6179, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od4_g0_3 :
    m9aaa_04a_odBoxOk 4
      ⟨6179, 6196, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od4_g0_4 :
    m9aaa_04a_odBoxOk 4
      ⟨6196, 6213, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od4_g0_5 :
    m9aaa_04a_odBoxOk 4
      ⟨6213, 6230, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od4_g0_6 :
    m9aaa_04a_odBoxOk 4
      ⟨12460, 12477, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od4_g0_7 :
    m9aaa_04a_odBoxOk 4
      ⟨12477, 12494, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od4_g0_8 :
    m9aaa_04a_odBoxOk 4
      ⟨12494, 12511, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od4_g0_9 :
    m9aaa_04a_odBoxOk 4
      ⟨12511, 12528, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od4_g0_10 :
    m9aaa_04a_odBoxOk 4
      ⟨12528, 12545, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od4_g0_11 :
    m9aaa_04a_odBoxOk 4
      ⟨12545, 12562, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od4_g0_12 :
    m9aaa_04a_odBoxOk 4
      ⟨12562, 12579, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od4_g0_13 :
    m9aaa_04a_odBoxOk 4
      ⟨12579, 12613, 2048, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od4_g0_14 :
    m9aaa_04a_odBoxOk 4
      ⟨12613, 12647, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od4_g0_15 :
    m9aaa_04a_odBoxOk 4
      ⟨12647, 12681, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od4_g0_16 :
    m9aaa_04a_odBoxOk 4
      ⟨12681, 12715, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od4_g0_17 :
    m9aaa_04a_odBoxOk 4
      ⟨12715, 12749, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od4_g0_18 :
    m9aaa_04a_odBoxOk 4
      ⟨12749, 12800, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private def m9aaa_04a_od4_g0_boxes : List OddFastBox :=
  [⟨6128, 6145, 1024, 43, 11, 1, false⟩, ⟨6145, 6162, 1024, 42, 11, 1, false⟩,
   ⟨6162, 6179, 1024, 42, 11, 1, false⟩, ⟨6179, 6196, 1024, 42, 12, 1, false⟩,
   ⟨6196, 6213, 1024, 42, 13, 1, false⟩, ⟨6213, 6230, 1024, 42, 15, 1, false⟩,
   ⟨12460, 12477, 2048, 42, 12, 1, false⟩, ⟨12477, 12494, 2048, 42, 13, 1, false⟩,
   ⟨12494, 12511, 2048, 42, 13, 1, false⟩, ⟨12511, 12528, 2048, 42, 13, 1, false⟩,
   ⟨12528, 12545, 2048, 42, 13, 1, false⟩, ⟨12545, 12562, 2048, 42, 13, 1, false⟩,
   ⟨12562, 12579, 2048, 42, 12, 1, false⟩, ⟨12579, 12613, 2048, 42, 14, 1, false⟩,
   ⟨12613, 12647, 2048, 42, 12, 1, false⟩, ⟨12647, 12681, 2048, 42, 11, 1, false⟩,
   ⟨12681, 12715, 2048, 42, 11, 1, false⟩, ⟨12715, 12749, 2048, 42, 11, 1, false⟩,
   ⟨12749, 12800, 2048, 42, 11, 1, false⟩]
private theorem m9aaa_04a_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aaa_04a_pPos m9aaa_04a_pNeg m9aaa_04a_pPosCol m9aaa_04a_pNegCol
      8256 8264 21760 21785 16000 4 48 1 12800 2048 6128 1024 m9aaa_04a_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od4_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od4_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od4_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od4_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od4_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od4_g0_18 <|
  checkOddSegFast_nil (by decide)

private theorem m9aaa_04a_od4_g0 :
    OnRect 8256 8264 21760 21785 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aaa_04a_alpha 48 1 4
        6128 1024 12800 2048) :=
  m9aaa_04a_gOddSeg 4 6128 1024 (by decide) 12800 2048 (by decide)
    m9aaa_04a_od4_g0_boxes rfl m9aaa_04a_od4_g0_ok

private theorem m9aaa_04a_od5_g0_0 :
    m9aaa_04a_odBoxOk 5
      ⟨6421, 6449, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g0_1 :
    m9aaa_04a_odBoxOk 5
      ⟨6449, 6477, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g0_2 :
    m9aaa_04a_odBoxOk 5
      ⟨6477, 6491, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g0_3 :
    m9aaa_04a_odBoxOk 5
      ⟨6491, 6505, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g0_4 :
    m9aaa_04a_odBoxOk 5
      ⟨6505, 6519, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g0_5 :
    m9aaa_04a_odBoxOk 5
      ⟨6519, 6533, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g0_6 :
    m9aaa_04a_odBoxOk 5
      ⟨6533, 6547, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g0_7 :
    m9aaa_04a_odBoxOk 5
      ⟨6547, 6561, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g0_8 :
    m9aaa_04a_odBoxOk 5
      ⟨6561, 6575, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g0_9 :
    m9aaa_04a_odBoxOk 5
      ⟨6575, 6589, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g0_10 :
    m9aaa_04a_odBoxOk 5
      ⟨6589, 6603, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g0_11 :
    m9aaa_04a_odBoxOk 5
      ⟨6603, 6617, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g0_12 :
    m9aaa_04a_odBoxOk 5
      ⟨6617, 6645, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g0_13 :
    m9aaa_04a_odBoxOk 5
      ⟨6645, 6673, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g0_14 :
    m9aaa_04a_odBoxOk 5
      ⟨6673, 6701, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g0_15 :
    m9aaa_04a_odBoxOk 5
      ⟨6701, 6729, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g0_16 :
    m9aaa_04a_odBoxOk 5
      ⟨6729, 6757, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g0_17 :
    m9aaa_04a_odBoxOk 5
      ⟨6757, 6785, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g0_18 :
    m9aaa_04a_odBoxOk 5
      ⟨6785, 6813, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g0_19 :
    m9aaa_04a_odBoxOk 5
      ⟨6813, 6841, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g0_20 :
    m9aaa_04a_odBoxOk 5
      ⟨6841, 6869, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private def m9aaa_04a_od5_g0_boxes : List OddFastBox :=
  [⟨6421, 6449, 1024, 42, 12, 1, true⟩, ⟨6449, 6477, 1024, 42, 14, 1, true⟩,
   ⟨6477, 6491, 1024, 42, 12, 1, true⟩, ⟨6491, 6505, 1024, 42, 12, 1, true⟩,
   ⟨6505, 6519, 1024, 42, 12, 1, true⟩, ⟨6519, 6533, 1024, 42, 13, 1, true⟩,
   ⟨6533, 6547, 1024, 42, 13, 1, true⟩, ⟨6547, 6561, 1024, 42, 12, 1, true⟩,
   ⟨6561, 6575, 1024, 42, 12, 1, true⟩, ⟨6575, 6589, 1024, 42, 12, 1, true⟩,
   ⟨6589, 6603, 1024, 42, 12, 1, true⟩, ⟨6603, 6617, 1024, 42, 12, 1, true⟩,
   ⟨6617, 6645, 1024, 42, 14, 1, true⟩, ⟨6645, 6673, 1024, 42, 13, 1, true⟩,
   ⟨6673, 6701, 1024, 42, 15, 1, false⟩, ⟨6701, 6729, 1024, 42, 13, 1, false⟩,
   ⟨6729, 6757, 1024, 42, 12, 1, false⟩, ⟨6757, 6785, 1024, 42, 12, 1, false⟩,
   ⟨6785, 6813, 1024, 42, 12, 1, false⟩, ⟨6813, 6841, 1024, 42, 12, 1, false⟩,
   ⟨6841, 6869, 1024, 42, 11, 1, false⟩]
private theorem m9aaa_04a_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aaa_04a_pPos m9aaa_04a_pNeg m9aaa_04a_pPosCol m9aaa_04a_pNegCol
      8256 8264 21760 21785 16000 5 48 1 6869 1024 6421 1024 m9aaa_04a_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g0_20 <|
  checkOddSegFast_nil (by decide)

private theorem m9aaa_04a_od5_g0 :
    OnRect 8256 8264 21760 21785 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aaa_04a_alpha 48 1 5
        6421 1024 6869 1024) :=
  m9aaa_04a_gOddSeg 5 6421 1024 (by decide) 6869 1024 (by decide)
    m9aaa_04a_od5_g0_boxes rfl m9aaa_04a_od5_g0_ok

private theorem m9aaa_04a_od5_g1_0 :
    m9aaa_04a_odBoxOk 5
      ⟨6909, 6946, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g1_1 :
    m9aaa_04a_odBoxOk 5
      ⟨6946, 6983, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g1_2 :
    m9aaa_04a_odBoxOk 5
      ⟨6983, 7020, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g1_3 :
    m9aaa_04a_odBoxOk 5
      ⟨7020, 7057, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g1_4 :
    m9aaa_04a_odBoxOk 5
      ⟨14114, 14151, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g1_5 :
    m9aaa_04a_odBoxOk 5
      ⟨14151, 14188, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g1_6 :
    m9aaa_04a_odBoxOk 5
      ⟨14188, 14225, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g1_7 :
    m9aaa_04a_odBoxOk 5
      ⟨14225, 14262, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g1_8 :
    m9aaa_04a_odBoxOk 5
      ⟨14262, 14299, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g1_9 :
    m9aaa_04a_odBoxOk 5
      ⟨14299, 14336, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g1_10 :
    m9aaa_04a_odBoxOk 5
      ⟨14336, 14373, 2048, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g1_11 :
    m9aaa_04a_odBoxOk 5
      ⟨14373, 14410, 2048, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g1_12 :
    m9aaa_04a_odBoxOk 5
      ⟨14410, 14447, 2048, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g1_13 :
    m9aaa_04a_odBoxOk 5
      ⟨14447, 14484, 2048, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g1_14 :
    m9aaa_04a_odBoxOk 5
      ⟨14484, 14521, 2048, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g1_15 :
    m9aaa_04a_odBoxOk 5
      ⟨14521, 14558, 2048, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g1_16 :
    m9aaa_04a_odBoxOk 5
      ⟨14558, 14595, 2048, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g1_17 :
    m9aaa_04a_odBoxOk 5
      ⟨14595, 14632, 2048, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g1_18 :
    m9aaa_04a_odBoxOk 5
      ⟨14632, 14669, 2048, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g1_19 :
    m9aaa_04a_odBoxOk 5
      ⟨14669, 14706, 2048, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g1_20 :
    m9aaa_04a_odBoxOk 5
      ⟨14706, 14743, 2048, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g1_21 :
    m9aaa_04a_odBoxOk 5
      ⟨14743, 14780, 2048, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g1_22 :
    m9aaa_04a_odBoxOk 5
      ⟨14780, 14817, 2048, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g1_23 :
    m9aaa_04a_odBoxOk 5
      ⟨14817, 14854, 2048, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g1_24 :
    m9aaa_04a_odBoxOk 5
      ⟨7427, 7464, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od5_g1_25 :
    m9aaa_04a_odBoxOk 5
      ⟨7464, 7501, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private def m9aaa_04a_od5_g1_boxes : List OddFastBox :=
  [⟨6909, 6946, 1024, 42, 12, 1, false⟩, ⟨6946, 6983, 1024, 42, 12, 1, false⟩,
   ⟨6983, 7020, 1024, 42, 13, 1, false⟩, ⟨7020, 7057, 1024, 42, 14, 1, false⟩,
   ⟨14114, 14151, 2048, 42, 11, 1, false⟩, ⟨14151, 14188, 2048, 42, 11, 1, false⟩,
   ⟨14188, 14225, 2048, 42, 11, 1, false⟩, ⟨14225, 14262, 2048, 42, 11, 1, false⟩,
   ⟨14262, 14299, 2048, 42, 11, 1, false⟩, ⟨14299, 14336, 2048, 42, 11, 1, false⟩,
   ⟨14336, 14373, 2048, 41, 12, 1, false⟩, ⟨14373, 14410, 2048, 41, 12, 1, false⟩,
   ⟨14410, 14447, 2048, 41, 12, 1, false⟩, ⟨14447, 14484, 2048, 41, 12, 1, false⟩,
   ⟨14484, 14521, 2048, 41, 12, 1, false⟩, ⟨14521, 14558, 2048, 41, 12, 1, false⟩,
   ⟨14558, 14595, 2048, 41, 12, 1, false⟩, ⟨14595, 14632, 2048, 41, 12, 1, false⟩,
   ⟨14632, 14669, 2048, 41, 12, 1, false⟩, ⟨14669, 14706, 2048, 41, 12, 1, false⟩,
   ⟨14706, 14743, 2048, 41, 12, 1, false⟩, ⟨14743, 14780, 2048, 41, 11, 1, false⟩,
   ⟨14780, 14817, 2048, 41, 11, 1, false⟩, ⟨14817, 14854, 2048, 41, 11, 1, false⟩,
   ⟨7427, 7464, 1024, 41, 14, 1, false⟩, ⟨7464, 7501, 1024, 41, 12, 1, false⟩]
private theorem m9aaa_04a_od5_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aaa_04a_pPos m9aaa_04a_pNeg m9aaa_04a_pPosCol m9aaa_04a_pNegCol
      8256 8264 21760 21785 16000 5 48 1 7501 1024 6909 1024 m9aaa_04a_od5_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od5_g1_25 <|
  checkOddSegFast_nil (by decide)

private theorem m9aaa_04a_od5_g1 :
    OnRect 8256 8264 21760 21785 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aaa_04a_alpha 48 1 5
        6909 1024 7501 1024) :=
  m9aaa_04a_gOddSeg 5 6909 1024 (by decide) 7501 1024 (by decide)
    m9aaa_04a_od5_g1_boxes rfl m9aaa_04a_od5_g1_ok

private theorem m9aaa_04a_od6_g0_0 :
    m9aaa_04a_odBoxOk 6
      ⟨7713, 7739, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od6_g0_1 :
    m9aaa_04a_odBoxOk 6
      ⟨7739, 7752, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od6_g0_2 :
    m9aaa_04a_odBoxOk 6
      ⟨7752, 7765, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od6_g0_3 :
    m9aaa_04a_odBoxOk 6
      ⟨7765, 7778, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od6_g0_4 :
    m9aaa_04a_odBoxOk 6
      ⟨7778, 7791, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od6_g0_5 :
    m9aaa_04a_odBoxOk 6
      ⟨7791, 7804, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od6_g0_6 :
    m9aaa_04a_odBoxOk 6
      ⟨7804, 7817, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od6_g0_7 :
    m9aaa_04a_odBoxOk 6
      ⟨7817, 7830, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od6_g0_8 :
    m9aaa_04a_odBoxOk 6
      ⟨7830, 7843, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od6_g0_9 :
    m9aaa_04a_odBoxOk 6
      ⟨7843, 7856, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od6_g0_10 :
    m9aaa_04a_odBoxOk 6
      ⟨7856, 7869, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od6_g0_11 :
    m9aaa_04a_odBoxOk 6
      ⟨7869, 7882, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od6_g0_12 :
    m9aaa_04a_odBoxOk 6
      ⟨7882, 7895, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od6_g0_13 :
    m9aaa_04a_odBoxOk 6
      ⟨7895, 7921, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private def m9aaa_04a_od6_g0_boxes : List OddFastBox :=
  [⟨7713, 7739, 1024, 41, 14, 1, false⟩, ⟨7739, 7752, 1024, 41, 11, 1, false⟩,
   ⟨7752, 7765, 1024, 41, 11, 1, false⟩, ⟨7765, 7778, 1024, 41, 11, 1, false⟩,
   ⟨7778, 7791, 1024, 41, 11, 1, false⟩, ⟨7791, 7804, 1024, 41, 11, 1, false⟩,
   ⟨7804, 7817, 1024, 41, 11, 1, false⟩, ⟨7817, 7830, 1024, 41, 11, 1, false⟩,
   ⟨7830, 7843, 1024, 41, 11, 1, false⟩, ⟨7843, 7856, 1024, 41, 11, 1, false⟩,
   ⟨7856, 7869, 1024, 41, 11, 1, false⟩, ⟨7869, 7882, 1024, 41, 11, 1, false⟩,
   ⟨7882, 7895, 1024, 41, 11, 1, false⟩, ⟨7895, 7921, 1024, 41, 13, 1, false⟩]
private theorem m9aaa_04a_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aaa_04a_pPos m9aaa_04a_pNeg m9aaa_04a_pPosCol m9aaa_04a_pNegCol
      8256 8264 21760 21785 16000 6 48 1 7921 1024 7713 1024 m9aaa_04a_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od6_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od6_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od6_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od6_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od6_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od6_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od6_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od6_g0_13 <|
  checkOddSegFast_nil (by decide)

private theorem m9aaa_04a_od6_g0 :
    OnRect 8256 8264 21760 21785 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aaa_04a_alpha 48 1 6
        7713 1024 7921 1024) :=
  m9aaa_04a_gOddSeg 6 7713 1024 (by decide) 7921 1024 (by decide)
    m9aaa_04a_od6_g0_boxes rfl m9aaa_04a_od6_g0_ok

private theorem m9aaa_04a_od7_g0_0 :
    m9aaa_04a_odBoxOk 7
      ⟨8895, 8921, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od7_g0_1 :
    m9aaa_04a_odBoxOk 7
      ⟨8921, 8947, 1024, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od7_g0_2 :
    m9aaa_04a_odBoxOk 7
      ⟨8947, 8973, 1024, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od7_g0_3 :
    m9aaa_04a_odBoxOk 7
      ⟨8973, 8999, 1024, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od7_g0_4 :
    m9aaa_04a_odBoxOk 7
      ⟨8999, 9025, 1024, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od7_g0_5 :
    m9aaa_04a_odBoxOk 7
      ⟨9025, 9051, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od7_g0_6 :
    m9aaa_04a_odBoxOk 7
      ⟨9051, 9077, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od7_g0_7 :
    m9aaa_04a_odBoxOk 7
      ⟨9077, 9103, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private def m9aaa_04a_od7_g0_boxes : List OddFastBox :=
  [⟨8895, 8921, 1024, 40, 12, 1, false⟩, ⟨8921, 8947, 1024, 40, 13, 1, false⟩,
   ⟨8947, 8973, 1024, 40, 14, 1, false⟩, ⟨8973, 8999, 1024, 40, 14, 1, false⟩,
   ⟨8999, 9025, 1024, 40, 13, 1, false⟩, ⟨9025, 9051, 1024, 40, 12, 1, false⟩,
   ⟨9051, 9077, 1024, 40, 12, 1, false⟩, ⟨9077, 9103, 1024, 40, 11, 1, false⟩]
private theorem m9aaa_04a_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aaa_04a_pPos m9aaa_04a_pNeg m9aaa_04a_pPosCol m9aaa_04a_pNegCol
      8256 8264 21760 21785 16000 7 48 1 9103 1024 8895 1024 m9aaa_04a_od7_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od7_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od7_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od7_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od7_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od7_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od7_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od7_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od7_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9aaa_04a_od7_g0 :
    OnRect 8256 8264 21760 21785 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aaa_04a_alpha 48 1 7
        8895 1024 9103 1024) :=
  m9aaa_04a_gOddSeg 7 8895 1024 (by decide) 9103 1024 (by decide)
    m9aaa_04a_od7_g0_boxes rfl m9aaa_04a_od7_g0_ok

private theorem m9aaa_04a_od8_g0_0 :
    m9aaa_04a_odBoxOk 8
      ⟨1297, 1299, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od8_g0_1 :
    m9aaa_04a_odBoxOk 8
      ⟨1299, 1301, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od8_g0_2 :
    m9aaa_04a_odBoxOk 8
      ⟨1301, 1303, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od8_g0_3 :
    m9aaa_04a_odBoxOk 8
      ⟨1303, 1305, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od8_g0_4 :
    m9aaa_04a_odBoxOk 8
      ⟨1305, 1307, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od8_g0_5 :
    m9aaa_04a_odBoxOk 8
      ⟨1307, 1309, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od8_g0_6 :
    m9aaa_04a_odBoxOk 8
      ⟨1309, 1311, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04a_od8_g0_7 :
    m9aaa_04a_odBoxOk 8
      ⟨1311, 1313, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private def m9aaa_04a_od8_g0_boxes : List OddFastBox :=
  [⟨1297, 1299, 128, 38, 11, 1, false⟩, ⟨1299, 1301, 128, 38, 11, 1, false⟩,
   ⟨1301, 1303, 128, 38, 13, 1, false⟩, ⟨1303, 1305, 128, 38, 13, 1, false⟩,
   ⟨1305, 1307, 128, 38, 13, 1, false⟩, ⟨1307, 1309, 128, 38, 12, 1, false⟩,
   ⟨1309, 1311, 128, 38, 11, 1, false⟩, ⟨1311, 1313, 128, 38, 11, 1, false⟩]
private theorem m9aaa_04a_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aaa_04a_pPos m9aaa_04a_pNeg m9aaa_04a_pPosCol m9aaa_04a_pNegCol
      8256 8264 21760 21785 16000 8 48 1 1313 128 1297 128 m9aaa_04a_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od8_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od8_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od8_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od8_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od8_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od8_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_04a_od8_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9aaa_04a_od8_g0 :
    OnRect 8256 8264 21760 21785 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aaa_04a_alpha 48 1 8
        1297 128 1313 128) :=
  m9aaa_04a_gOddSeg 8 1297 128 (by decide) 1313 128 (by decide)
    m9aaa_04a_od8_g0_boxes rfl m9aaa_04a_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
