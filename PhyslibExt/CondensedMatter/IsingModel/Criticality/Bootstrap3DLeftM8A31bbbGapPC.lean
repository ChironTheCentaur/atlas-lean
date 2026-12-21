/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A31bbbCore

/-!
# Tile-level gap boxes for `m8a_31bbb` (windows the parent `pcp020` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m8a_31bbb_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m8a_31bbb_m11 m8a_31bbb_m12 m8a_31bbb_m22
      m8a_31bbb_m11Col m8a_31bbb_m12Col m8a_31bbb_m22Col
      m8a_31bbb_hsI m8a_31bbb_hσI m8a_31bbb_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2066 2068 5115 5120 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8a_31bbb_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m8a_31bbb_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m8a_31bbb_m11 m8a_31bbb_m12 m8a_31bbb_m22
    m8a_31bbb_m11Col m8a_31bbb_m12Col m8a_31bbb_m22Col
    (by decide) (by decide) (by decide) m8a_31bbb_mat_ok
    m8a_31bbb_m11Col_ok m8a_31bbb_m12Col_ok m8a_31bbb_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m8a_31bbb_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m8a_31bbb_pPos m8a_31bbb_pNeg
      m8a_31bbb_pPosCol m8a_31bbb_pNegCol
      2066 2068 5115 5120 4000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2066 2068 5115 5120 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_31bbb_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m8a_31bbb_δ0I.Mem s35_scale
      (((5115 + 5120 - (2066 + 2068) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m8a_31bbb_hδI.Mem s35_scale
      (((5120 - 5115 + (2068 - 2066) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m8a_31bbb_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m8a_31bbb_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m8a_31bbb_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m8a_31bbb_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m8a_31bbb_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m8a_31bbb_psi_ok
    m8a_31bbb_pPosCol_ok m8a_31bbb_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m8a_31bbb_ev0_g0_0 :
    m8a_31bbb_evBoxOk 0
      ⟨384, 385, 128, 23, 8, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev0_g0_1 :
    m8a_31bbb_evBoxOk 0
      ⟨385, 386, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private def m8a_31bbb_ev0_g0_boxes : List EvenFastBox :=
  [⟨384, 385, 128, 23, 8, 1⟩, ⟨385, 386, 128, 23, 6, 1⟩]
private theorem m8a_31bbb_ev0_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m8a_31bbb_m11 m8a_31bbb_m12 m8a_31bbb_m22
      m8a_31bbb_m11Col m8a_31bbb_m12Col m8a_31bbb_m22Col
      m8a_31bbb_hsI m8a_31bbb_hσI m8a_31bbb_heI
      0 48 1 386 128 384 128 m8a_31bbb_ev0_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev0_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev0_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem m8a_31bbb_ev0_g0 :
    OnRect 2066 2068 5115 5120 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8a_31bbb_alpha 48 1 0
        384 128 386 128) :=
  m8a_31bbb_gEvenSeg 0 384 128 (by decide) 386 128 (by decide)
    m8a_31bbb_ev0_g0_boxes rfl m8a_31bbb_ev0_g0_ok

private theorem m8a_31bbb_ev0_g1_0 :
    m8a_31bbb_evBoxOk 0
      ⟨1777, 1783, 512, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev0_g1_1 :
    m8a_31bbb_evBoxOk 0
      ⟨1783, 1789, 512, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev0_g1_2 :
    m8a_31bbb_evBoxOk 0
      ⟨1789, 1795, 512, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev0_g1_3 :
    m8a_31bbb_evBoxOk 0
      ⟨1795, 1801, 512, 23, 7, 1⟩ = true := by
  decide +kernel
private def m8a_31bbb_ev0_g1_boxes : List EvenFastBox :=
  [⟨1777, 1783, 512, 23, 7, 1⟩, ⟨1783, 1789, 512, 23, 7, 1⟩, ⟨1789, 1795, 512, 23, 7, 1⟩,
   ⟨1795, 1801, 512, 23, 7, 1⟩]
private theorem m8a_31bbb_ev0_g1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m8a_31bbb_m11 m8a_31bbb_m12 m8a_31bbb_m22
      m8a_31bbb_m11Col m8a_31bbb_m12Col m8a_31bbb_m22Col
      m8a_31bbb_hsI m8a_31bbb_hσI m8a_31bbb_heI
      0 48 1 1801 512 1777 512 m8a_31bbb_ev0_g1_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev0_g1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev0_g1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev0_g1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev0_g1_3 <|
  checkEvenSegFast_nil (by decide)

private theorem m8a_31bbb_ev0_g1 :
    OnRect 2066 2068 5115 5120 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8a_31bbb_alpha 48 1 0
        1777 512 1801 512) :=
  m8a_31bbb_gEvenSeg 0 1777 512 (by decide) 1801 512 (by decide)
    m8a_31bbb_ev0_g1_boxes rfl m8a_31bbb_ev0_g1_ok

private theorem m8a_31bbb_ev2_g0_0 :
    m8a_31bbb_evBoxOk 2
      ⟨5397, 5410, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev2_g0_1 :
    m8a_31bbb_evBoxOk 2
      ⟨5410, 5423, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev2_g0_2 :
    m8a_31bbb_evBoxOk 2
      ⟨5423, 5436, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev2_g0_3 :
    m8a_31bbb_evBoxOk 2
      ⟨5436, 5449, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev2_g0_4 :
    m8a_31bbb_evBoxOk 2
      ⟨5449, 5462, 1024, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev2_g0_5 :
    m8a_31bbb_evBoxOk 2
      ⟨5462, 5475, 1024, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev2_g0_6 :
    m8a_31bbb_evBoxOk 2
      ⟨5475, 5488, 1024, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev2_g0_7 :
    m8a_31bbb_evBoxOk 2
      ⟨5488, 5501, 1024, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev2_g0_8 :
    m8a_31bbb_evBoxOk 2
      ⟨5501, 5514, 1024, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev2_g0_9 :
    m8a_31bbb_evBoxOk 2
      ⟨5514, 5527, 1024, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev2_g0_10 :
    m8a_31bbb_evBoxOk 2
      ⟨5527, 5540, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev2_g0_11 :
    m8a_31bbb_evBoxOk 2
      ⟨5540, 5553, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev2_g0_12 :
    m8a_31bbb_evBoxOk 2
      ⟨5553, 5566, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev2_g0_13 :
    m8a_31bbb_evBoxOk 2
      ⟨5566, 5579, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev2_g0_14 :
    m8a_31bbb_evBoxOk 2
      ⟨5579, 5592, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev2_g0_15 :
    m8a_31bbb_evBoxOk 2
      ⟨5592, 5605, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private def m8a_31bbb_ev2_g0_boxes : List EvenFastBox :=
  [⟨5397, 5410, 1024, 22, 7, 1⟩, ⟨5410, 5423, 1024, 22, 7, 1⟩, ⟨5423, 5436, 1024, 22, 7, 1⟩,
   ⟨5436, 5449, 1024, 22, 7, 1⟩, ⟨5449, 5462, 1024, 22, 8, 1⟩, ⟨5462, 5475, 1024, 22, 8, 1⟩,
   ⟨5475, 5488, 1024, 22, 8, 1⟩, ⟨5488, 5501, 1024, 22, 8, 1⟩, ⟨5501, 5514, 1024, 22, 8, 1⟩,
   ⟨5514, 5527, 1024, 22, 8, 1⟩, ⟨5527, 5540, 1024, 22, 7, 1⟩, ⟨5540, 5553, 1024, 22, 7, 1⟩,
   ⟨5553, 5566, 1024, 22, 7, 1⟩, ⟨5566, 5579, 1024, 22, 7, 1⟩, ⟨5579, 5592, 1024, 22, 7, 1⟩,
   ⟨5592, 5605, 1024, 22, 7, 1⟩]
private theorem m8a_31bbb_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m8a_31bbb_m11 m8a_31bbb_m12 m8a_31bbb_m22
      m8a_31bbb_m11Col m8a_31bbb_m12Col m8a_31bbb_m22Col
      m8a_31bbb_hsI m8a_31bbb_hσI m8a_31bbb_heI
      2 48 1 5605 1024 5397 1024 m8a_31bbb_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev2_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev2_g0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev2_g0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev2_g0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev2_g0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev2_g0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev2_g0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev2_g0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev2_g0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev2_g0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev2_g0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev2_g0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev2_g0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev2_g0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev2_g0_15 <|
  checkEvenSegFast_nil (by decide)

private theorem m8a_31bbb_ev2_g0 :
    OnRect 2066 2068 5115 5120 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8a_31bbb_alpha 48 1 2
        5397 1024 5605 1024) :=
  m8a_31bbb_gEvenSeg 2 5397 1024 (by decide) 5605 1024 (by decide)
    m8a_31bbb_ev2_g0_boxes rfl m8a_31bbb_ev2_g0_ok

private theorem m8a_31bbb_ev4_g0_0 :
    m8a_31bbb_evBoxOk 4
      ⟨5455, 5469, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev4_g0_1 :
    m8a_31bbb_evBoxOk 4
      ⟨5469, 5483, 1024, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev4_g0_2 :
    m8a_31bbb_evBoxOk 4
      ⟨5483, 5490, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev4_g0_3 :
    m8a_31bbb_evBoxOk 4
      ⟨5490, 5497, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev4_g0_4 :
    m8a_31bbb_evBoxOk 4
      ⟨5497, 5504, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev4_g0_5 :
    m8a_31bbb_evBoxOk 4
      ⟨5504, 5511, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev4_g0_6 :
    m8a_31bbb_evBoxOk 4
      ⟨5511, 5518, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev4_g0_7 :
    m8a_31bbb_evBoxOk 4
      ⟨5518, 5525, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev4_g0_8 :
    m8a_31bbb_evBoxOk 4
      ⟨5525, 5532, 1024, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev4_g0_9 :
    m8a_31bbb_evBoxOk 4
      ⟨2766, 2773, 512, 22, 8, 2⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev4_g0_10 :
    m8a_31bbb_evBoxOk 4
      ⟨11092, 11113, 2048, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev4_g0_11 :
    m8a_31bbb_evBoxOk 4
      ⟨11113, 11134, 2048, 22, 6, 1⟩ = true := by
  decide +kernel
private def m8a_31bbb_ev4_g0_boxes : List EvenFastBox :=
  [⟨5455, 5469, 1024, 22, 7, 1⟩, ⟨5469, 5483, 1024, 22, 8, 1⟩, ⟨5483, 5490, 1024, 26, 7, 1⟩,
   ⟨5490, 5497, 1024, 26, 7, 1⟩, ⟨5497, 5504, 1024, 26, 7, 1⟩, ⟨5504, 5511, 1024, 26, 7, 1⟩,
   ⟨5511, 5518, 1024, 26, 7, 1⟩, ⟨5518, 5525, 1024, 26, 7, 1⟩, ⟨5525, 5532, 1024, 26, 6, 1⟩,
   ⟨2766, 2773, 512, 22, 8, 2⟩, ⟨11092, 11113, 2048, 22, 7, 1⟩, ⟨11113, 11134, 2048, 22, 6, 1⟩]
private theorem m8a_31bbb_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m8a_31bbb_m11 m8a_31bbb_m12 m8a_31bbb_m22
      m8a_31bbb_m11Col m8a_31bbb_m12Col m8a_31bbb_m22Col
      m8a_31bbb_hsI m8a_31bbb_hσI m8a_31bbb_heI
      4 48 1 11134 2048 5455 1024 m8a_31bbb_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev4_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev4_g0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev4_g0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev4_g0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev4_g0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev4_g0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev4_g0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev4_g0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev4_g0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev4_g0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev4_g0_11 <|
  checkEvenSegFast_nil (by decide)

private theorem m8a_31bbb_ev4_g0 :
    OnRect 2066 2068 5115 5120 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8a_31bbb_alpha 48 1 4
        5455 1024 11134 2048) :=
  m8a_31bbb_gEvenSeg 4 5455 1024 (by decide) 11134 2048 (by decide)
    m8a_31bbb_ev4_g0_boxes rfl m8a_31bbb_ev4_g0_ok

private theorem m8a_31bbb_ev4_g1_0 :
    m8a_31bbb_evBoxOk 4
      ⟨7042, 7053, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev4_g1_1 :
    m8a_31bbb_evBoxOk 4
      ⟨7053, 7064, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev4_g1_2 :
    m8a_31bbb_evBoxOk 4
      ⟨7064, 7075, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev4_g1_3 :
    m8a_31bbb_evBoxOk 4
      ⟨7075, 7086, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev4_g1_4 :
    m8a_31bbb_evBoxOk 4
      ⟨7086, 7097, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev4_g1_5 :
    m8a_31bbb_evBoxOk 4
      ⟨7097, 7108, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev4_g1_6 :
    m8a_31bbb_evBoxOk 4
      ⟨7108, 7119, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev4_g1_7 :
    m8a_31bbb_evBoxOk 4
      ⟨7119, 7130, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev4_g1_8 :
    m8a_31bbb_evBoxOk 4
      ⟨7130, 7141, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev4_g1_9 :
    m8a_31bbb_evBoxOk 4
      ⟨7141, 7152, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev4_g1_10 :
    m8a_31bbb_evBoxOk 4
      ⟨7152, 7163, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev4_g1_11 :
    m8a_31bbb_evBoxOk 4
      ⟨7163, 7174, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev4_g1_12 :
    m8a_31bbb_evBoxOk 4
      ⟨7174, 7185, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev4_g1_13 :
    m8a_31bbb_evBoxOk 4
      ⟨7185, 7196, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev4_g1_14 :
    m8a_31bbb_evBoxOk 4
      ⟨7196, 7207, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev4_g1_15 :
    m8a_31bbb_evBoxOk 4
      ⟨7207, 7218, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private def m8a_31bbb_ev4_g1_boxes : List EvenFastBox :=
  [⟨7042, 7053, 1024, 21, 6, 1⟩, ⟨7053, 7064, 1024, 21, 7, 1⟩, ⟨7064, 7075, 1024, 21, 7, 1⟩,
   ⟨7075, 7086, 1024, 21, 7, 1⟩, ⟨7086, 7097, 1024, 21, 7, 1⟩, ⟨7097, 7108, 1024, 21, 7, 1⟩,
   ⟨7108, 7119, 1024, 21, 7, 1⟩, ⟨7119, 7130, 1024, 21, 7, 1⟩, ⟨7130, 7141, 1024, 21, 7, 1⟩,
   ⟨7141, 7152, 1024, 21, 7, 1⟩, ⟨7152, 7163, 1024, 21, 7, 1⟩, ⟨7163, 7174, 1024, 21, 7, 1⟩,
   ⟨7174, 7185, 1024, 21, 7, 1⟩, ⟨7185, 7196, 1024, 21, 6, 1⟩, ⟨7196, 7207, 1024, 21, 6, 1⟩,
   ⟨7207, 7218, 1024, 21, 6, 1⟩]
private theorem m8a_31bbb_ev4_g1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m8a_31bbb_m11 m8a_31bbb_m12 m8a_31bbb_m22
      m8a_31bbb_m11Col m8a_31bbb_m12Col m8a_31bbb_m22Col
      m8a_31bbb_hsI m8a_31bbb_hσI m8a_31bbb_heI
      4 48 1 7218 1024 7042 1024 m8a_31bbb_ev4_g1_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev4_g1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev4_g1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev4_g1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev4_g1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev4_g1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev4_g1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev4_g1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev4_g1_7 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev4_g1_8 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev4_g1_9 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev4_g1_10 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev4_g1_11 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev4_g1_12 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev4_g1_13 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev4_g1_14 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev4_g1_15 <|
  checkEvenSegFast_nil (by decide)

private theorem m8a_31bbb_ev4_g1 :
    OnRect 2066 2068 5115 5120 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8a_31bbb_alpha 48 1 4
        7042 1024 7218 1024) :=
  m8a_31bbb_gEvenSeg 4 7042 1024 (by decide) 7218 1024 (by decide)
    m8a_31bbb_ev4_g1_boxes rfl m8a_31bbb_ev4_g1_ok

private theorem m8a_31bbb_ev6_g0_0 :
    m8a_31bbb_evBoxOk 6
      ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_g0_1 :
    m8a_31bbb_evBoxOk 6
      ⟨1793, 1795, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_ev6_g0_2 :
    m8a_31bbb_evBoxOk 6
      ⟨1795, 1796, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private def m8a_31bbb_ev6_g0_boxes : List EvenFastBox :=
  [⟨1792, 1793, 256, 25, 7, 1⟩, ⟨1793, 1795, 256, 21, 6, 1⟩, ⟨1795, 1796, 256, 25, 5, 1⟩]
private theorem m8a_31bbb_ev6_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m8a_31bbb_m11 m8a_31bbb_m12 m8a_31bbb_m22
      m8a_31bbb_m11Col m8a_31bbb_m12Col m8a_31bbb_m22Col
      m8a_31bbb_hsI m8a_31bbb_hσI m8a_31bbb_heI
      6 48 1 1796 256 1792 256 m8a_31bbb_ev6_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev6_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev6_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_31bbb_ev6_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem m8a_31bbb_ev6_g0 :
    OnRect 2066 2068 5115 5120 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8a_31bbb_alpha 48 1 6
        1792 256 1796 256) :=
  m8a_31bbb_gEvenSeg 6 1792 256 (by decide) 1796 256 (by decide)
    m8a_31bbb_ev6_g0_boxes rfl m8a_31bbb_ev6_g0_ok

private theorem m8a_31bbb_od0_g0_0 :
    m8a_31bbb_odBoxOk 0
      ⟨384, 385, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od0_g0_1 :
    m8a_31bbb_odBoxOk 0
      ⟨385, 387, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od0_g0_2 :
    m8a_31bbb_odBoxOk 0
      ⟨387, 391, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od0_g0_3 :
    m8a_31bbb_odBoxOk 0
      ⟨391, 392, 128, 45, 8, 1, false⟩ = true := by
  decide +kernel
private def m8a_31bbb_od0_g0_boxes : List OddFastBox :=
  [⟨384, 385, 128, 45, 15, 1, false⟩, ⟨385, 387, 128, 45, 11, 1, false⟩,
   ⟨387, 391, 128, 45, 10, 1, false⟩, ⟨391, 392, 128, 45, 8, 1, false⟩]
private theorem m8a_31bbb_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_31bbb_pPos m8a_31bbb_pNeg m8a_31bbb_pPosCol m8a_31bbb_pNegCol
      2066 2068 5115 5120 4000 0 48 1 392 128 384 128 m8a_31bbb_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od0_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od0_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od0_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_31bbb_od0_g0 :
    OnRect 2066 2068 5115 5120 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_31bbb_alpha 48 1 0
        384 128 392 128) :=
  m8a_31bbb_gOddSeg 0 384 128 (by decide) 392 128 (by decide)
    m8a_31bbb_od0_g0_boxes rfl m8a_31bbb_od0_g0_ok

private theorem m8a_31bbb_od1_g0_0 :
    m8a_31bbb_odBoxOk 1
      ⟨8192, 8217, 4096, 52, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od1_g0_1 :
    m8a_31bbb_odBoxOk 1
      ⟨8217, 8267, 4096, 46, 18, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od1_g0_2 :
    m8a_31bbb_odBoxOk 1
      ⟨8267, 8367, 4096, 46, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od1_g0_3 :
    m8a_31bbb_odBoxOk 1
      ⟨8367, 8467, 4096, 46, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od1_g0_4 :
    m8a_31bbb_odBoxOk 1
      ⟨8467, 8567, 4096, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od1_g0_5 :
    m8a_31bbb_odBoxOk 1
      ⟨8567, 8667, 4096, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od1_g0_6 :
    m8a_31bbb_odBoxOk 1
      ⟨8667, 8867, 4096, 46, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od1_g0_7 :
    m8a_31bbb_odBoxOk 1
      ⟨8867, 9067, 4096, 46, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od1_g0_8 :
    m8a_31bbb_odBoxOk 1
      ⟨9067, 9267, 4096, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od1_g0_9 :
    m8a_31bbb_odBoxOk 1
      ⟨9267, 9467, 4096, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od1_g0_10 :
    m8a_31bbb_odBoxOk 1
      ⟨18934, 19259, 8192, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od1_g0_11 :
    m8a_31bbb_odBoxOk 1
      ⟨19259, 19584, 8192, 46, 11, 1, true⟩ = true := by
  decide +kernel
private def m8a_31bbb_od1_g0_boxes : List OddFastBox :=
  [⟨8192, 8217, 4096, 52, 17, 4, true⟩, ⟨8217, 8267, 4096, 46, 18, 1, true⟩,
   ⟨8267, 8367, 4096, 46, 16, 4, true⟩, ⟨8367, 8467, 4096, 46, 15, 1, true⟩,
   ⟨8467, 8567, 4096, 46, 13, 1, true⟩, ⟨8567, 8667, 4096, 46, 13, 1, true⟩,
   ⟨8667, 8867, 4096, 46, 14, 4, true⟩, ⟨8867, 9067, 4096, 46, 15, 1, true⟩,
   ⟨9067, 9267, 4096, 46, 13, 1, true⟩, ⟨9267, 9467, 4096, 46, 12, 1, true⟩,
   ⟨18934, 19259, 8192, 46, 11, 1, true⟩, ⟨19259, 19584, 8192, 46, 11, 1, true⟩]
private theorem m8a_31bbb_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_31bbb_pPos m8a_31bbb_pNeg m8a_31bbb_pPosCol m8a_31bbb_pNegCol
      2066 2068 5115 5120 4000 1 48 1 19584 8192 8192 4096 m8a_31bbb_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od1_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od1_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od1_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od1_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od1_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od1_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od1_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od1_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od1_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od1_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od1_g0_11 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_31bbb_od1_g0 :
    OnRect 2066 2068 5115 5120 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_31bbb_alpha 48 1 1
        8192 4096 19584 8192) :=
  m8a_31bbb_gOddSeg 1 8192 4096 (by decide) 19584 8192 (by decide)
    m8a_31bbb_od1_g0_boxes rfl m8a_31bbb_od1_g0_ok

private theorem m8a_31bbb_od2_g0_0 :
    m8a_31bbb_odBoxOk 2
      ⟨1627, 1659, 512, 45, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_1 :
    m8a_31bbb_odBoxOk 2
      ⟨1659, 1675, 512, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_2 :
    m8a_31bbb_odBoxOk 2
      ⟨1675, 1691, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_3 :
    m8a_31bbb_odBoxOk 2
      ⟨1691, 1707, 512, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_4 :
    m8a_31bbb_odBoxOk 2
      ⟨1707, 1723, 512, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_5 :
    m8a_31bbb_odBoxOk 2
      ⟨1723, 1739, 512, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_6 :
    m8a_31bbb_odBoxOk 2
      ⟨1739, 1755, 512, 45, 19, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_7 :
    m8a_31bbb_odBoxOk 2
      ⟨1755, 1771, 512, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_8 :
    m8a_31bbb_odBoxOk 2
      ⟨1771, 1787, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_9 :
    m8a_31bbb_odBoxOk 2
      ⟨1787, 1803, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_10 :
    m8a_31bbb_odBoxOk 2
      ⟨1803, 1811, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_11 :
    m8a_31bbb_odBoxOk 2
      ⟨1811, 1827, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_12 :
    m8a_31bbb_odBoxOk 2
      ⟨1827, 1843, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_13 :
    m8a_31bbb_odBoxOk 2
      ⟨1843, 1859, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_14 :
    m8a_31bbb_odBoxOk 2
      ⟨1859, 1875, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_15 :
    m8a_31bbb_odBoxOk 2
      ⟨1875, 1891, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_16 :
    m8a_31bbb_odBoxOk 2
      ⟨1891, 1907, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_17 :
    m8a_31bbb_odBoxOk 2
      ⟨1907, 1923, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_18 :
    m8a_31bbb_odBoxOk 2
      ⟨1923, 1939, 512, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_19 :
    m8a_31bbb_odBoxOk 2
      ⟨1939, 1955, 512, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_20 :
    m8a_31bbb_odBoxOk 2
      ⟨1955, 1971, 512, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_21 :
    m8a_31bbb_odBoxOk 2
      ⟨1971, 2003, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_22 :
    m8a_31bbb_odBoxOk 2
      ⟨2003, 2035, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_23 :
    m8a_31bbb_odBoxOk 2
      ⟨2035, 2067, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_24 :
    m8a_31bbb_odBoxOk 2
      ⟨2067, 2099, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_25 :
    m8a_31bbb_odBoxOk 2
      ⟨2099, 2131, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_26 :
    m8a_31bbb_odBoxOk 2
      ⟨2131, 2163, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_27 :
    m8a_31bbb_odBoxOk 2
      ⟨2163, 2195, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_28 :
    m8a_31bbb_odBoxOk 2
      ⟨2195, 2227, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_29 :
    m8a_31bbb_odBoxOk 2
      ⟨2227, 2259, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_30 :
    m8a_31bbb_odBoxOk 2
      ⟨2259, 2291, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_31 :
    m8a_31bbb_odBoxOk 2
      ⟨2291, 2323, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_32 :
    m8a_31bbb_odBoxOk 2
      ⟨2323, 2339, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_33 :
    m8a_31bbb_odBoxOk 2
      ⟨2339, 2355, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_34 :
    m8a_31bbb_odBoxOk 2
      ⟨2355, 2371, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_35 :
    m8a_31bbb_odBoxOk 2
      ⟨2371, 2387, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_36 :
    m8a_31bbb_odBoxOk 2
      ⟨2387, 2403, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_37 :
    m8a_31bbb_odBoxOk 2
      ⟨2403, 2419, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_38 :
    m8a_31bbb_odBoxOk 2
      ⟨2419, 2435, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_39 :
    m8a_31bbb_odBoxOk 2
      ⟨2435, 2451, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_40 :
    m8a_31bbb_odBoxOk 2
      ⟨2451, 2467, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_41 :
    m8a_31bbb_odBoxOk 2
      ⟨2467, 2475, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_42 :
    m8a_31bbb_odBoxOk 2
      ⟨2475, 2483, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_43 :
    m8a_31bbb_odBoxOk 2
      ⟨2483, 2491, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_44 :
    m8a_31bbb_odBoxOk 2
      ⟨2491, 2499, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_45 :
    m8a_31bbb_odBoxOk 2
      ⟨2499, 2507, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_46 :
    m8a_31bbb_odBoxOk 2
      ⟨2507, 2515, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_47 :
    m8a_31bbb_odBoxOk 2
      ⟨2515, 2523, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_48 :
    m8a_31bbb_odBoxOk 2
      ⟨2523, 2531, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_49 :
    m8a_31bbb_odBoxOk 2
      ⟨2531, 2539, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_50 :
    m8a_31bbb_odBoxOk 2
      ⟨2539, 2547, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_51 :
    m8a_31bbb_odBoxOk 2
      ⟨2547, 2555, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_52 :
    m8a_31bbb_odBoxOk 2
      ⟨2555, 2571, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_53 :
    m8a_31bbb_odBoxOk 2
      ⟨2571, 2587, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_54 :
    m8a_31bbb_odBoxOk 2
      ⟨2587, 2603, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_55 :
    m8a_31bbb_odBoxOk 2
      ⟨2603, 2619, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_56 :
    m8a_31bbb_odBoxOk 2
      ⟨2619, 2635, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_57 :
    m8a_31bbb_odBoxOk 2
      ⟨2635, 2651, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_58 :
    m8a_31bbb_odBoxOk 2
      ⟨2651, 2683, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od2_g0_59 :
    m8a_31bbb_odBoxOk 2
      ⟨2683, 2691, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
private def m8a_31bbb_od2_g0_boxes : List OddFastBox :=
  [⟨1627, 1659, 512, 45, 13, 4, true⟩, ⟨1659, 1675, 512, 45, 12, 1, true⟩,
   ⟨1675, 1691, 512, 45, 13, 1, true⟩, ⟨1691, 1707, 512, 45, 14, 1, true⟩,
   ⟨1707, 1723, 512, 45, 15, 1, true⟩, ⟨1723, 1739, 512, 45, 15, 4, true⟩,
   ⟨1739, 1755, 512, 45, 19, 1, true⟩, ⟨1755, 1771, 512, 45, 14, 1, true⟩,
   ⟨1771, 1787, 512, 45, 13, 1, true⟩, ⟨1787, 1803, 512, 45, 13, 1, true⟩,
   ⟨1803, 1811, 512, 45, 11, 1, false⟩, ⟨1811, 1827, 512, 45, 14, 1, false⟩,
   ⟨1827, 1843, 512, 45, 12, 1, false⟩, ⟨1843, 1859, 512, 45, 12, 1, false⟩,
   ⟨1859, 1875, 512, 45, 11, 1, false⟩, ⟨1875, 1891, 512, 45, 11, 1, false⟩,
   ⟨1891, 1907, 512, 45, 11, 1, false⟩, ⟨1907, 1923, 512, 45, 11, 1, false⟩,
   ⟨1923, 1939, 512, 45, 10, 1, false⟩, ⟨1939, 1955, 512, 45, 10, 1, false⟩,
   ⟨1955, 1971, 512, 45, 10, 1, false⟩, ⟨1971, 2003, 512, 45, 12, 1, false⟩,
   ⟨2003, 2035, 512, 45, 12, 1, false⟩, ⟨2035, 2067, 512, 45, 11, 1, false⟩,
   ⟨2067, 2099, 512, 44, 11, 1, false⟩, ⟨2099, 2131, 512, 44, 11, 1, false⟩,
   ⟨2131, 2163, 512, 44, 11, 1, false⟩, ⟨2163, 2195, 512, 44, 11, 1, false⟩,
   ⟨2195, 2227, 512, 44, 11, 1, false⟩, ⟨2227, 2259, 512, 44, 11, 1, false⟩,
   ⟨2259, 2291, 512, 44, 12, 1, false⟩, ⟨2291, 2323, 512, 44, 13, 1, false⟩,
   ⟨2323, 2339, 512, 44, 11, 1, false⟩, ⟨2339, 2355, 512, 44, 11, 1, false⟩,
   ⟨2355, 2371, 512, 44, 11, 1, false⟩, ⟨2371, 2387, 512, 44, 11, 1, false⟩,
   ⟨2387, 2403, 512, 44, 11, 1, false⟩, ⟨2403, 2419, 512, 44, 12, 1, false⟩,
   ⟨2419, 2435, 512, 44, 12, 1, false⟩, ⟨2435, 2451, 512, 44, 13, 1, false⟩,
   ⟨2451, 2467, 512, 44, 14, 1, false⟩, ⟨2467, 2475, 512, 44, 12, 1, false⟩,
   ⟨2475, 2483, 512, 44, 13, 1, false⟩, ⟨2483, 2491, 512, 44, 13, 1, false⟩,
   ⟨2491, 2499, 512, 44, 13, 1, false⟩, ⟨2499, 2507, 512, 44, 13, 1, false⟩,
   ⟨2507, 2515, 512, 44, 13, 1, false⟩, ⟨2515, 2523, 512, 44, 13, 1, false⟩,
   ⟨2523, 2531, 512, 44, 13, 1, false⟩, ⟨2531, 2539, 512, 44, 13, 1, false⟩,
   ⟨2539, 2547, 512, 44, 12, 1, false⟩, ⟨2547, 2555, 512, 44, 12, 1, false⟩,
   ⟨2555, 2571, 512, 44, 13, 1, false⟩, ⟨2571, 2587, 512, 43, 12, 1, false⟩,
   ⟨2587, 2603, 512, 43, 11, 1, false⟩, ⟨2603, 2619, 512, 43, 11, 1, false⟩,
   ⟨2619, 2635, 512, 43, 11, 1, false⟩, ⟨2635, 2651, 512, 43, 10, 1, false⟩,
   ⟨2651, 2683, 512, 43, 12, 1, false⟩, ⟨2683, 2691, 512, 43, 9, 1, false⟩]
private theorem m8a_31bbb_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_31bbb_pPos m8a_31bbb_pNeg m8a_31bbb_pPosCol m8a_31bbb_pNegCol
      2066 2068 5115 5120 4000 2 48 1 2691 512 1627 512 m8a_31bbb_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od2_g0_59 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_31bbb_od2_g0 :
    OnRect 2066 2068 5115 5120 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_31bbb_alpha 48 1 2
        1627 512 2691 512) :=
  m8a_31bbb_gOddSeg 2 1627 512 (by decide) 2691 512 (by decide)
    m8a_31bbb_od2_g0_boxes rfl m8a_31bbb_od2_g0_ok

private theorem m8a_31bbb_od3_g0_0 :
    m8a_31bbb_odBoxOk 3
      ⟨128, 129, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od3_g0_1 :
    m8a_31bbb_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od3_g0_2 :
    m8a_31bbb_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od3_g0_3 :
    m8a_31bbb_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od3_g0_4 :
    m8a_31bbb_odBoxOk 3
      ⟨66, 67, 16, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od3_g0_5 :
    m8a_31bbb_odBoxOk 3
      ⟨67, 68, 16, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od3_g0_6 :
    m8a_31bbb_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od3_g0_7 :
    m8a_31bbb_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od3_g0_8 :
    m8a_31bbb_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od3_g0_9 :
    m8a_31bbb_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od3_g0_10 :
    m8a_31bbb_odBoxOk 3
      ⟨140, 141, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od3_g0_11 :
    m8a_31bbb_odBoxOk 3
      ⟨141, 142, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od3_g0_12 :
    m8a_31bbb_odBoxOk 3
      ⟨142, 143, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od3_g0_13 :
    m8a_31bbb_odBoxOk 3
      ⟨143, 144, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od3_g0_14 :
    m8a_31bbb_odBoxOk 3
      ⟨288, 289, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od3_g0_15 :
    m8a_31bbb_odBoxOk 3
      ⟨289, 290, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od3_g0_16 :
    m8a_31bbb_odBoxOk 3
      ⟨290, 291, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od3_g0_17 :
    m8a_31bbb_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od3_g0_18 :
    m8a_31bbb_odBoxOk 3
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od3_g0_19 :
    m8a_31bbb_odBoxOk 3
      ⟨584, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od3_g0_20 :
    m8a_31bbb_odBoxOk 3
      ⟨585, 586, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od3_g0_21 :
    m8a_31bbb_odBoxOk 3
      ⟨586, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od3_g0_22 :
    m8a_31bbb_odBoxOk 3
      ⟨587, 588, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od3_g0_23 :
    m8a_31bbb_odBoxOk 3
      ⟨588, 589, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od3_g0_24 :
    m8a_31bbb_odBoxOk 3
      ⟨589, 590, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od3_g0_25 :
    m8a_31bbb_odBoxOk 3
      ⟨295, 296, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od3_g0_26 :
    m8a_31bbb_odBoxOk 3
      ⟨296, 297, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od3_g0_27 :
    m8a_31bbb_odBoxOk 3
      ⟨297, 298, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od3_g0_28 :
    m8a_31bbb_odBoxOk 3
      ⟨298, 299, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od3_g0_29 :
    m8a_31bbb_odBoxOk 3
      ⟨299, 300, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od3_g0_30 :
    m8a_31bbb_odBoxOk 3
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od3_g0_31 :
    m8a_31bbb_odBoxOk 3
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od3_g0_32 :
    m8a_31bbb_odBoxOk 3
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od3_g0_33 :
    m8a_31bbb_odBoxOk 3
      ⟨303, 305, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od3_g0_34 :
    m8a_31bbb_odBoxOk 3
      ⟨305, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od3_g0_35 :
    m8a_31bbb_odBoxOk 3
      ⟨307, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od3_g0_36 :
    m8a_31bbb_odBoxOk 3
      ⟨309, 311, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od3_g0_37 :
    m8a_31bbb_odBoxOk 3
      ⟨311, 313, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od3_g0_38 :
    m8a_31bbb_odBoxOk 3
      ⟨313, 315, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od3_g0_39 :
    m8a_31bbb_odBoxOk 3
      ⟨315, 317, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od3_g0_40 :
    m8a_31bbb_odBoxOk 3
      ⟨317, 319, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private def m8a_31bbb_od3_g0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 15, 4, true⟩, ⟨129, 130, 32, 44, 12, 1, true⟩,
   ⟨130, 131, 32, 44, 12, 1, true⟩, ⟨131, 132, 32, 44, 12, 1, true⟩,
   ⟨66, 67, 16, 44, 14, 4, true⟩, ⟨67, 68, 16, 44, 14, 4, true⟩, ⟨136, 137, 32, 44, 12, 1, true⟩,
   ⟨137, 138, 32, 44, 12, 1, true⟩, ⟨138, 139, 32, 44, 12, 1, true⟩,
   ⟨139, 140, 32, 44, 12, 1, true⟩, ⟨140, 141, 32, 44, 12, 1, true⟩,
   ⟨141, 142, 32, 44, 13, 1, true⟩, ⟨142, 143, 32, 44, 14, 1, true⟩,
   ⟨143, 144, 32, 44, 14, 4, true⟩, ⟨288, 289, 64, 44, 14, 1, false⟩,
   ⟨289, 290, 64, 44, 14, 1, false⟩, ⟨290, 291, 64, 44, 15, 1, false⟩,
   ⟨582, 583, 128, 44, 13, 1, false⟩, ⟨583, 584, 128, 44, 13, 1, false⟩,
   ⟨584, 585, 128, 44, 13, 1, false⟩, ⟨585, 586, 128, 44, 13, 1, false⟩,
   ⟨586, 587, 128, 44, 13, 1, false⟩, ⟨587, 588, 128, 44, 13, 1, false⟩,
   ⟨588, 589, 128, 44, 13, 1, false⟩, ⟨589, 590, 128, 44, 13, 1, false⟩,
   ⟨295, 296, 64, 44, 16, 1, false⟩, ⟨296, 297, 64, 44, 14, 1, false⟩,
   ⟨297, 298, 64, 44, 14, 1, false⟩, ⟨298, 299, 64, 44, 13, 1, false⟩,
   ⟨299, 300, 64, 44, 13, 1, false⟩, ⟨300, 301, 64, 44, 12, 1, false⟩,
   ⟨301, 302, 64, 44, 12, 1, false⟩, ⟨302, 303, 64, 44, 12, 1, false⟩,
   ⟨303, 305, 64, 44, 14, 1, false⟩, ⟨305, 307, 64, 44, 12, 1, false⟩,
   ⟨307, 309, 64, 44, 12, 1, false⟩, ⟨309, 311, 64, 44, 11, 1, false⟩,
   ⟨311, 313, 64, 44, 11, 1, false⟩, ⟨313, 315, 64, 44, 11, 1, false⟩,
   ⟨315, 317, 64, 44, 10, 1, false⟩, ⟨317, 319, 64, 44, 10, 1, false⟩]
private theorem m8a_31bbb_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_31bbb_pPos m8a_31bbb_pNeg m8a_31bbb_pPosCol m8a_31bbb_pNegCol
      2066 2068 5115 5120 4000 3 48 1 319 64 128 32 m8a_31bbb_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od3_g0_40 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_31bbb_od3_g0 :
    OnRect 2066 2068 5115 5120 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_31bbb_alpha 48 1 3
        128 32 319 64) :=
  m8a_31bbb_gOddSeg 3 128 32 (by decide) 319 64 (by decide)
    m8a_31bbb_od3_g0_boxes rfl m8a_31bbb_od3_g0_ok

private theorem m8a_31bbb_od4_g0_0 :
    m8a_31bbb_odBoxOk 4
      ⟨5820, 5849, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od4_g0_1 :
    m8a_31bbb_odBoxOk 4
      ⟨5849, 5878, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od4_g0_2 :
    m8a_31bbb_odBoxOk 4
      ⟨5878, 5907, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od4_g0_3 :
    m8a_31bbb_odBoxOk 4
      ⟨5907, 5936, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od4_g0_4 :
    m8a_31bbb_odBoxOk 4
      ⟨5936, 5965, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od4_g0_5 :
    m8a_31bbb_odBoxOk 4
      ⟨5965, 5994, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od4_g0_6 :
    m8a_31bbb_odBoxOk 4
      ⟨11988, 12017, 2048, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od4_g0_7 :
    m8a_31bbb_odBoxOk 4
      ⟨12017, 12046, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od4_g0_8 :
    m8a_31bbb_odBoxOk 4
      ⟨12046, 12075, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od4_g0_9 :
    m8a_31bbb_odBoxOk 4
      ⟨12075, 12104, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od4_g0_10 :
    m8a_31bbb_odBoxOk 4
      ⟨12104, 12133, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od4_g0_11 :
    m8a_31bbb_odBoxOk 4
      ⟨12133, 12162, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od4_g0_12 :
    m8a_31bbb_odBoxOk 4
      ⟨12162, 12191, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od4_g0_13 :
    m8a_31bbb_odBoxOk 4
      ⟨12191, 12249, 2048, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od4_g0_14 :
    m8a_31bbb_odBoxOk 4
      ⟨12249, 12307, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od4_g0_15 :
    m8a_31bbb_odBoxOk 4
      ⟨12307, 12365, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od4_g0_16 :
    m8a_31bbb_odBoxOk 4
      ⟨12365, 12423, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od4_g0_17 :
    m8a_31bbb_odBoxOk 4
      ⟨12423, 12481, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od4_g0_18 :
    m8a_31bbb_odBoxOk 4
      ⟨12481, 12568, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private def m8a_31bbb_od4_g0_boxes : List OddFastBox :=
  [⟨5820, 5849, 1024, 43, 10, 1, false⟩, ⟨5849, 5878, 1024, 43, 11, 1, false⟩,
   ⟨5878, 5907, 1024, 43, 11, 1, false⟩, ⟨5907, 5936, 1024, 43, 11, 1, false⟩,
   ⟨5936, 5965, 1024, 43, 12, 1, false⟩, ⟨5965, 5994, 1024, 43, 13, 1, false⟩,
   ⟨11988, 12017, 2048, 43, 11, 1, false⟩, ⟨12017, 12046, 2048, 43, 12, 1, false⟩,
   ⟨12046, 12075, 2048, 43, 12, 1, false⟩, ⟨12075, 12104, 2048, 43, 12, 1, false⟩,
   ⟨12104, 12133, 2048, 43, 12, 1, false⟩, ⟨12133, 12162, 2048, 43, 12, 1, false⟩,
   ⟨12162, 12191, 2048, 43, 12, 1, false⟩, ⟨12191, 12249, 2048, 43, 14, 1, false⟩,
   ⟨12249, 12307, 2048, 43, 12, 1, false⟩, ⟨12307, 12365, 2048, 42, 11, 1, false⟩,
   ⟨12365, 12423, 2048, 42, 11, 1, false⟩, ⟨12423, 12481, 2048, 42, 11, 1, false⟩,
   ⟨12481, 12568, 2048, 42, 11, 1, false⟩]
private theorem m8a_31bbb_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_31bbb_pPos m8a_31bbb_pNeg m8a_31bbb_pPosCol m8a_31bbb_pNegCol
      2066 2068 5115 5120 4000 4 48 1 12568 2048 5820 1024 m8a_31bbb_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od4_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od4_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od4_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od4_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od4_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od4_g0_18 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_31bbb_od4_g0 :
    OnRect 2066 2068 5115 5120 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_31bbb_alpha 48 1 4
        5820 1024 12568 2048) :=
  m8a_31bbb_gOddSeg 4 5820 1024 (by decide) 12568 2048 (by decide)
    m8a_31bbb_od4_g0_boxes rfl m8a_31bbb_od4_g0_ok

private theorem m8a_31bbb_od5_g0_0 :
    m8a_31bbb_odBoxOk 5
      ⟨6469, 6501, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od5_g0_1 :
    m8a_31bbb_odBoxOk 5
      ⟨6501, 6533, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od5_g0_2 :
    m8a_31bbb_odBoxOk 5
      ⟨6533, 6565, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od5_g0_3 :
    m8a_31bbb_odBoxOk 5
      ⟨6565, 6597, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od5_g0_4 :
    m8a_31bbb_odBoxOk 5
      ⟨6597, 6629, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od5_g0_5 :
    m8a_31bbb_odBoxOk 5
      ⟨6629, 6661, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od5_g0_6 :
    m8a_31bbb_odBoxOk 5
      ⟨6661, 6693, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od5_g0_7 :
    m8a_31bbb_odBoxOk 5
      ⟨6693, 6725, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private def m8a_31bbb_od5_g0_boxes : List OddFastBox :=
  [⟨6469, 6501, 1024, 42, 11, 1, true⟩, ⟨6501, 6533, 1024, 42, 12, 1, true⟩,
   ⟨6533, 6565, 1024, 42, 13, 1, true⟩, ⟨6565, 6597, 1024, 42, 14, 1, true⟩,
   ⟨6597, 6629, 1024, 42, 13, 1, true⟩, ⟨6629, 6661, 1024, 42, 12, 1, true⟩,
   ⟨6661, 6693, 1024, 42, 12, 1, false⟩, ⟨6693, 6725, 1024, 42, 11, 1, false⟩]
private theorem m8a_31bbb_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_31bbb_pPos m8a_31bbb_pNeg m8a_31bbb_pPosCol m8a_31bbb_pNegCol
      2066 2068 5115 5120 4000 5 48 1 6725 1024 6469 1024 m8a_31bbb_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od5_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_31bbb_od5_g0 :
    OnRect 2066 2068 5115 5120 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_31bbb_alpha 48 1 5
        6469 1024 6725 1024) :=
  m8a_31bbb_gOddSeg 5 6469 1024 (by decide) 6725 1024 (by decide)
    m8a_31bbb_od5_g0_boxes rfl m8a_31bbb_od5_g0_ok

private theorem m8a_31bbb_od6_g0_0 :
    m8a_31bbb_odBoxOk 6
      ⟨7453, 7493, 1024, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_g0_1 :
    m8a_31bbb_odBoxOk 6
      ⟨7493, 7513, 1024, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_g0_2 :
    m8a_31bbb_odBoxOk 6
      ⟨7513, 7533, 1024, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_g0_3 :
    m8a_31bbb_odBoxOk 6
      ⟨7533, 7553, 1024, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_g0_4 :
    m8a_31bbb_odBoxOk 6
      ⟨7553, 7573, 1024, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_g0_5 :
    m8a_31bbb_odBoxOk 6
      ⟨7573, 7593, 1024, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_g0_6 :
    m8a_31bbb_odBoxOk 6
      ⟨7593, 7613, 1024, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_g0_7 :
    m8a_31bbb_odBoxOk 6
      ⟨7613, 7633, 1024, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_g0_8 :
    m8a_31bbb_odBoxOk 6
      ⟨7633, 7653, 1024, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_g0_9 :
    m8a_31bbb_odBoxOk 6
      ⟨7653, 7673, 1024, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_g0_10 :
    m8a_31bbb_odBoxOk 6
      ⟨7673, 7693, 1024, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_g0_11 :
    m8a_31bbb_odBoxOk 6
      ⟨7693, 7713, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_g0_12 :
    m8a_31bbb_odBoxOk 6
      ⟨7713, 7733, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_g0_13 :
    m8a_31bbb_odBoxOk 6
      ⟨7733, 7753, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_g0_14 :
    m8a_31bbb_odBoxOk 6
      ⟨7753, 7773, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private def m8a_31bbb_od6_g0_boxes : List OddFastBox :=
  [⟨7453, 7493, 1024, 41, 12, 1, true⟩, ⟨7493, 7513, 1024, 41, 11, 1, true⟩,
   ⟨7513, 7533, 1024, 41, 11, 1, true⟩, ⟨7533, 7553, 1024, 41, 11, 1, true⟩,
   ⟨7553, 7573, 1024, 41, 12, 1, true⟩, ⟨7573, 7593, 1024, 41, 12, 1, true⟩,
   ⟨7593, 7613, 1024, 41, 12, 1, true⟩, ⟨7613, 7633, 1024, 41, 12, 1, true⟩,
   ⟨7633, 7653, 1024, 41, 12, 1, true⟩, ⟨7653, 7673, 1024, 41, 11, 1, true⟩,
   ⟨7673, 7693, 1024, 41, 11, 1, true⟩, ⟨7693, 7713, 1024, 41, 11, 1, false⟩,
   ⟨7713, 7733, 1024, 41, 11, 1, false⟩, ⟨7733, 7753, 1024, 41, 11, 1, false⟩,
   ⟨7753, 7773, 1024, 41, 10, 1, false⟩]
private theorem m8a_31bbb_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_31bbb_pPos m8a_31bbb_pNeg m8a_31bbb_pPosCol m8a_31bbb_pNegCol
      2066 2068 5115 5120 4000 6 48 1 7773 1024 7453 1024 m8a_31bbb_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od6_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od6_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od6_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od6_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od6_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od6_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od6_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od6_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_31bbb_od6_g0_14 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_31bbb_od6_g0 :
    OnRect 2066 2068 5115 5120 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_31bbb_alpha 48 1 6
        7453 1024 7773 1024) :=
  m8a_31bbb_gOddSeg 6 7453 1024 (by decide) 7773 1024 (by decide)
    m8a_31bbb_od6_g0_boxes rfl m8a_31bbb_od6_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
