/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A30bCore

/-!
# Tile-level gap boxes for `m8a_30b` (windows the parent `pcp020` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m8a_30b_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m8a_30b_m11 m8a_30b_m12 m8a_30b_m22
      m8a_30b_m11Col m8a_30b_m12Col m8a_30b_m22Col
      m8a_30b_hsI m8a_30b_hσI m8a_30b_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1032 1034 2545 2550 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8a_30b_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m8a_30b_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m8a_30b_m11 m8a_30b_m12 m8a_30b_m22
    m8a_30b_m11Col m8a_30b_m12Col m8a_30b_m22Col
    (by decide) (by decide) (by decide) m8a_30b_mat_ok
    m8a_30b_m11Col_ok m8a_30b_m12Col_ok m8a_30b_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m8a_30b_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m8a_30b_pPos m8a_30b_pNeg
      m8a_30b_pPosCol m8a_30b_pNegCol
      1032 1034 2545 2550 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1032 1034 2545 2550 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_30b_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m8a_30b_δ0I.Mem s35_scale
      (((2545 + 2550 - (1032 + 1034) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m8a_30b_hδI.Mem s35_scale
      (((2550 - 2545 + (1034 - 1032) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m8a_30b_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m8a_30b_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m8a_30b_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m8a_30b_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m8a_30b_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m8a_30b_psi_ok
    m8a_30b_pPosCol_ok m8a_30b_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m8a_30b_ev0_g0_0 :
    m8a_30b_evBoxOk 0
      ⟨192, 193, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private def m8a_30b_ev0_g0_boxes : List EvenFastBox :=
  [⟨192, 193, 64, 23, 6, 1⟩]
private theorem m8a_30b_ev0_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m8a_30b_m11 m8a_30b_m12 m8a_30b_m22
      m8a_30b_m11Col m8a_30b_m12Col m8a_30b_m22Col
      m8a_30b_hsI m8a_30b_hσI m8a_30b_heI
      0 48 1 193 64 192 64 m8a_30b_ev0_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev0_g0_0 <|
  checkEvenSegFast_nil (by decide)

private theorem m8a_30b_ev0_g0 :
    OnRect 1032 1034 2545 2550 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8a_30b_alpha 48 1 0
        192 64 193 64) :=
  m8a_30b_gEvenSeg 0 192 64 (by decide) 193 64 (by decide)
    m8a_30b_ev0_g0_boxes rfl m8a_30b_ev0_g0_ok

private theorem m8a_30b_ev0_g1_0 :
    m8a_30b_evBoxOk 0
      ⟨1777, 1783, 512, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev0_g1_1 :
    m8a_30b_evBoxOk 0
      ⟨1783, 1789, 512, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev0_g1_2 :
    m8a_30b_evBoxOk 0
      ⟨1789, 1795, 512, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev0_g1_3 :
    m8a_30b_evBoxOk 0
      ⟨1795, 1801, 512, 23, 7, 1⟩ = true := by
  decide +kernel
private def m8a_30b_ev0_g1_boxes : List EvenFastBox :=
  [⟨1777, 1783, 512, 23, 7, 1⟩, ⟨1783, 1789, 512, 23, 7, 1⟩, ⟨1789, 1795, 512, 23, 7, 1⟩,
   ⟨1795, 1801, 512, 23, 7, 1⟩]
private theorem m8a_30b_ev0_g1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m8a_30b_m11 m8a_30b_m12 m8a_30b_m22
      m8a_30b_m11Col m8a_30b_m12Col m8a_30b_m22Col
      m8a_30b_hsI m8a_30b_hσI m8a_30b_heI
      0 48 1 1801 512 1777 512 m8a_30b_ev0_g1_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev0_g1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev0_g1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev0_g1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev0_g1_3 <|
  checkEvenSegFast_nil (by decide)

private theorem m8a_30b_ev0_g1 :
    OnRect 1032 1034 2545 2550 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8a_30b_alpha 48 1 0
        1777 512 1801 512) :=
  m8a_30b_gEvenSeg 0 1777 512 (by decide) 1801 512 (by decide)
    m8a_30b_ev0_g1_boxes rfl m8a_30b_ev0_g1_ok

private theorem m8a_30b_ev2_g0_0 :
    m8a_30b_evBoxOk 2
      ⟨5397, 5410, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev2_g0_1 :
    m8a_30b_evBoxOk 2
      ⟨5410, 5423, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev2_g0_2 :
    m8a_30b_evBoxOk 2
      ⟨5423, 5436, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev2_g0_3 :
    m8a_30b_evBoxOk 2
      ⟨5436, 5449, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev2_g0_4 :
    m8a_30b_evBoxOk 2
      ⟨5449, 5462, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev2_g0_5 :
    m8a_30b_evBoxOk 2
      ⟨5462, 5475, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev2_g0_6 :
    m8a_30b_evBoxOk 2
      ⟨5475, 5488, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev2_g0_7 :
    m8a_30b_evBoxOk 2
      ⟨5488, 5501, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev2_g0_8 :
    m8a_30b_evBoxOk 2
      ⟨5501, 5514, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev2_g0_9 :
    m8a_30b_evBoxOk 2
      ⟨5514, 5527, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev2_g0_10 :
    m8a_30b_evBoxOk 2
      ⟨5527, 5540, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev2_g0_11 :
    m8a_30b_evBoxOk 2
      ⟨5540, 5553, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev2_g0_12 :
    m8a_30b_evBoxOk 2
      ⟨5553, 5566, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev2_g0_13 :
    m8a_30b_evBoxOk 2
      ⟨5566, 5579, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev2_g0_14 :
    m8a_30b_evBoxOk 2
      ⟨5579, 5592, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev2_g0_15 :
    m8a_30b_evBoxOk 2
      ⟨5592, 5605, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private def m8a_30b_ev2_g0_boxes : List EvenFastBox :=
  [⟨5397, 5410, 1024, 22, 6, 1⟩, ⟨5410, 5423, 1024, 22, 6, 1⟩, ⟨5423, 5436, 1024, 22, 6, 1⟩,
   ⟨5436, 5449, 1024, 22, 6, 1⟩, ⟨5449, 5462, 1024, 22, 6, 1⟩, ⟨5462, 5475, 1024, 22, 6, 1⟩,
   ⟨5475, 5488, 1024, 22, 6, 1⟩, ⟨5488, 5501, 1024, 22, 6, 1⟩, ⟨5501, 5514, 1024, 22, 6, 1⟩,
   ⟨5514, 5527, 1024, 22, 6, 1⟩, ⟨5527, 5540, 1024, 22, 6, 1⟩, ⟨5540, 5553, 1024, 22, 6, 1⟩,
   ⟨5553, 5566, 1024, 22, 6, 1⟩, ⟨5566, 5579, 1024, 22, 6, 1⟩, ⟨5579, 5592, 1024, 22, 6, 1⟩,
   ⟨5592, 5605, 1024, 22, 6, 1⟩]
private theorem m8a_30b_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m8a_30b_m11 m8a_30b_m12 m8a_30b_m22
      m8a_30b_m11Col m8a_30b_m12Col m8a_30b_m22Col
      m8a_30b_hsI m8a_30b_hσI m8a_30b_heI
      2 48 1 5605 1024 5397 1024 m8a_30b_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev2_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev2_g0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev2_g0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev2_g0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev2_g0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev2_g0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev2_g0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev2_g0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev2_g0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev2_g0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev2_g0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev2_g0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev2_g0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev2_g0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev2_g0_15 <|
  checkEvenSegFast_nil (by decide)

private theorem m8a_30b_ev2_g0 :
    OnRect 1032 1034 2545 2550 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8a_30b_alpha 48 1 2
        5397 1024 5605 1024) :=
  m8a_30b_gEvenSeg 2 5397 1024 (by decide) 5605 1024 (by decide)
    m8a_30b_ev2_g0_boxes rfl m8a_30b_ev2_g0_ok

private theorem m8a_30b_ev4_g0_0 :
    m8a_30b_evBoxOk 4
      ⟨5455, 5469, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev4_g0_1 :
    m8a_30b_evBoxOk 4
      ⟨5469, 5483, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev4_g0_2 :
    m8a_30b_evBoxOk 4
      ⟨5483, 5497, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev4_g0_3 :
    m8a_30b_evBoxOk 4
      ⟨5497, 5511, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev4_g0_4 :
    m8a_30b_evBoxOk 4
      ⟨5511, 5525, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev4_g0_5 :
    m8a_30b_evBoxOk 4
      ⟨5525, 5539, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev4_g0_6 :
    m8a_30b_evBoxOk 4
      ⟨5539, 5553, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev4_g0_7 :
    m8a_30b_evBoxOk 4
      ⟨5553, 5567, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private def m8a_30b_ev4_g0_boxes : List EvenFastBox :=
  [⟨5455, 5469, 1024, 22, 7, 1⟩, ⟨5469, 5483, 1024, 22, 7, 1⟩, ⟨5483, 5497, 1024, 22, 7, 1⟩,
   ⟨5497, 5511, 1024, 22, 7, 1⟩, ⟨5511, 5525, 1024, 22, 7, 1⟩, ⟨5525, 5539, 1024, 22, 7, 1⟩,
   ⟨5539, 5553, 1024, 22, 7, 1⟩, ⟨5553, 5567, 1024, 22, 6, 1⟩]
private theorem m8a_30b_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m8a_30b_m11 m8a_30b_m12 m8a_30b_m22
      m8a_30b_m11Col m8a_30b_m12Col m8a_30b_m22Col
      m8a_30b_hsI m8a_30b_hσI m8a_30b_heI
      4 48 1 5567 1024 5455 1024 m8a_30b_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev4_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev4_g0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev4_g0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev4_g0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev4_g0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev4_g0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev4_g0_7 <|
  checkEvenSegFast_nil (by decide)

private theorem m8a_30b_ev4_g0 :
    OnRect 1032 1034 2545 2550 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8a_30b_alpha 48 1 4
        5455 1024 5567 1024) :=
  m8a_30b_gEvenSeg 4 5455 1024 (by decide) 5567 1024 (by decide)
    m8a_30b_ev4_g0_boxes rfl m8a_30b_ev4_g0_ok

private theorem m8a_30b_ev4_g1_0 :
    m8a_30b_evBoxOk 4
      ⟨7042, 7053, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev4_g1_1 :
    m8a_30b_evBoxOk 4
      ⟨7053, 7064, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev4_g1_2 :
    m8a_30b_evBoxOk 4
      ⟨7064, 7075, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev4_g1_3 :
    m8a_30b_evBoxOk 4
      ⟨7075, 7086, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev4_g1_4 :
    m8a_30b_evBoxOk 4
      ⟨7086, 7097, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev4_g1_5 :
    m8a_30b_evBoxOk 4
      ⟨7097, 7108, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev4_g1_6 :
    m8a_30b_evBoxOk 4
      ⟨7108, 7119, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev4_g1_7 :
    m8a_30b_evBoxOk 4
      ⟨7119, 7130, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev4_g1_8 :
    m8a_30b_evBoxOk 4
      ⟨7130, 7141, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev4_g1_9 :
    m8a_30b_evBoxOk 4
      ⟨7141, 7152, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev4_g1_10 :
    m8a_30b_evBoxOk 4
      ⟨7152, 7163, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev4_g1_11 :
    m8a_30b_evBoxOk 4
      ⟨7163, 7174, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev4_g1_12 :
    m8a_30b_evBoxOk 4
      ⟨7174, 7185, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev4_g1_13 :
    m8a_30b_evBoxOk 4
      ⟨7185, 7196, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev4_g1_14 :
    m8a_30b_evBoxOk 4
      ⟨7196, 7207, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev4_g1_15 :
    m8a_30b_evBoxOk 4
      ⟨7207, 7218, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private def m8a_30b_ev4_g1_boxes : List EvenFastBox :=
  [⟨7042, 7053, 1024, 21, 6, 1⟩, ⟨7053, 7064, 1024, 21, 6, 1⟩, ⟨7064, 7075, 1024, 21, 6, 1⟩,
   ⟨7075, 7086, 1024, 21, 6, 1⟩, ⟨7086, 7097, 1024, 21, 6, 1⟩, ⟨7097, 7108, 1024, 21, 6, 1⟩,
   ⟨7108, 7119, 1024, 21, 6, 1⟩, ⟨7119, 7130, 1024, 21, 6, 1⟩, ⟨7130, 7141, 1024, 21, 6, 1⟩,
   ⟨7141, 7152, 1024, 21, 6, 1⟩, ⟨7152, 7163, 1024, 21, 6, 1⟩, ⟨7163, 7174, 1024, 21, 6, 1⟩,
   ⟨7174, 7185, 1024, 21, 6, 1⟩, ⟨7185, 7196, 1024, 21, 6, 1⟩, ⟨7196, 7207, 1024, 21, 6, 1⟩,
   ⟨7207, 7218, 1024, 21, 6, 1⟩]
private theorem m8a_30b_ev4_g1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m8a_30b_m11 m8a_30b_m12 m8a_30b_m22
      m8a_30b_m11Col m8a_30b_m12Col m8a_30b_m22Col
      m8a_30b_hsI m8a_30b_hσI m8a_30b_heI
      4 48 1 7218 1024 7042 1024 m8a_30b_ev4_g1_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev4_g1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev4_g1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev4_g1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev4_g1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev4_g1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev4_g1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev4_g1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev4_g1_7 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev4_g1_8 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev4_g1_9 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev4_g1_10 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev4_g1_11 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev4_g1_12 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev4_g1_13 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev4_g1_14 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev4_g1_15 <|
  checkEvenSegFast_nil (by decide)

private theorem m8a_30b_ev4_g1 :
    OnRect 1032 1034 2545 2550 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8a_30b_alpha 48 1 4
        7042 1024 7218 1024) :=
  m8a_30b_gEvenSeg 4 7042 1024 (by decide) 7218 1024 (by decide)
    m8a_30b_ev4_g1_boxes rfl m8a_30b_ev4_g1_ok

private theorem m8a_30b_ev6_g0_0 :
    m8a_30b_evBoxOk 6
      ⟨896, 897, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_g0_1 :
    m8a_30b_evBoxOk 6
      ⟨897, 898, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private def m8a_30b_ev6_g0_boxes : List EvenFastBox :=
  [⟨896, 897, 128, 21, 6, 1⟩, ⟨897, 898, 128, 21, 5, 1⟩]
private theorem m8a_30b_ev6_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m8a_30b_m11 m8a_30b_m12 m8a_30b_m22
      m8a_30b_m11Col m8a_30b_m12Col m8a_30b_m22Col
      m8a_30b_hsI m8a_30b_hσI m8a_30b_heI
      6 48 1 898 128 896 128 m8a_30b_ev6_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev6_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m8a_30b_ev6_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem m8a_30b_ev6_g0 :
    OnRect 1032 1034 2545 2550 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8a_30b_alpha 48 1 6
        896 128 898 128) :=
  m8a_30b_gEvenSeg 6 896 128 (by decide) 898 128 (by decide)
    m8a_30b_ev6_g0_boxes rfl m8a_30b_ev6_g0_ok

private theorem m8a_30b_od0_g0_0 :
    m8a_30b_odBoxOk 0
      ⟨192, 193, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od0_g0_1 :
    m8a_30b_odBoxOk 0
      ⟨193, 195, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od0_g0_2 :
    m8a_30b_odBoxOk 0
      ⟨195, 196, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private def m8a_30b_od0_g0_boxes : List OddFastBox :=
  [⟨192, 193, 64, 45, 13, 1, false⟩, ⟨193, 195, 64, 45, 11, 1, false⟩,
   ⟨195, 196, 64, 45, 9, 1, false⟩]
private theorem m8a_30b_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_30b_pPos m8a_30b_pNeg m8a_30b_pPosCol m8a_30b_pNegCol
      1032 1034 2545 2550 2000 0 48 1 196 64 192 64 m8a_30b_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od0_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od0_g0_2 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_30b_od0_g0 :
    OnRect 1032 1034 2545 2550 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_30b_alpha 48 1 0
        192 64 196 64) :=
  m8a_30b_gOddSeg 0 192 64 (by decide) 196 64 (by decide)
    m8a_30b_od0_g0_boxes rfl m8a_30b_od0_g0_ok

private theorem m8a_30b_od1_g0_0 :
    m8a_30b_odBoxOk 1
      ⟨4096, 4121, 2048, 46, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od1_g0_1 :
    m8a_30b_odBoxOk 1
      ⟨4121, 4171, 2048, 46, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od1_g0_2 :
    m8a_30b_odBoxOk 1
      ⟨4171, 4221, 2048, 46, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od1_g0_3 :
    m8a_30b_odBoxOk 1
      ⟨4221, 4271, 2048, 46, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od1_g0_4 :
    m8a_30b_odBoxOk 1
      ⟨4271, 4321, 2048, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od1_g0_5 :
    m8a_30b_odBoxOk 1
      ⟨4321, 4421, 2048, 46, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od1_g0_6 :
    m8a_30b_odBoxOk 1
      ⟨4421, 4521, 2048, 46, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od1_g0_7 :
    m8a_30b_odBoxOk 1
      ⟨4521, 4621, 2048, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od1_g0_8 :
    m8a_30b_odBoxOk 1
      ⟨4621, 4721, 2048, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od1_g0_9 :
    m8a_30b_odBoxOk 1
      ⟨9442, 9617, 4096, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od1_g0_10 :
    m8a_30b_odBoxOk 1
      ⟨9617, 9792, 4096, 46, 11, 1, true⟩ = true := by
  decide +kernel
private def m8a_30b_od1_g0_boxes : List OddFastBox :=
  [⟨4096, 4121, 2048, 46, 15, 4, true⟩, ⟨4121, 4171, 2048, 46, 16, 4, true⟩,
   ⟨4171, 4221, 2048, 46, 16, 1, true⟩, ⟨4221, 4271, 2048, 46, 14, 1, true⟩,
   ⟨4271, 4321, 2048, 46, 13, 1, true⟩, ⟨4321, 4421, 2048, 46, 16, 4, true⟩,
   ⟨4421, 4521, 2048, 46, 13, 4, true⟩, ⟨4521, 4621, 2048, 46, 13, 1, true⟩,
   ⟨4621, 4721, 2048, 46, 12, 1, true⟩, ⟨9442, 9617, 4096, 46, 11, 1, true⟩,
   ⟨9617, 9792, 4096, 46, 11, 1, true⟩]
private theorem m8a_30b_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_30b_pPos m8a_30b_pNeg m8a_30b_pPosCol m8a_30b_pNegCol
      1032 1034 2545 2550 2000 1 48 1 9792 4096 4096 2048 m8a_30b_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od1_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od1_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od1_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od1_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od1_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od1_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od1_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od1_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od1_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od1_g0_10 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_30b_od1_g0 :
    OnRect 1032 1034 2545 2550 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_30b_alpha 48 1 1
        4096 2048 9792 4096) :=
  m8a_30b_gOddSeg 1 4096 2048 (by decide) 9792 4096 (by decide)
    m8a_30b_od1_g0_boxes rfl m8a_30b_od1_g0_ok

private theorem m8a_30b_od2_g0_0 :
    m8a_30b_odBoxOk 2
      ⟨1627, 1659, 512, 45, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_1 :
    m8a_30b_odBoxOk 2
      ⟨1659, 1675, 512, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_2 :
    m8a_30b_odBoxOk 2
      ⟨1675, 1691, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_3 :
    m8a_30b_odBoxOk 2
      ⟨1691, 1707, 512, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_4 :
    m8a_30b_odBoxOk 2
      ⟨1707, 1715, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_5 :
    m8a_30b_odBoxOk 2
      ⟨1715, 1723, 512, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_6 :
    m8a_30b_odBoxOk 2
      ⟨1723, 1731, 512, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_7 :
    m8a_30b_odBoxOk 2
      ⟨1731, 1739, 512, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_8 :
    m8a_30b_odBoxOk 2
      ⟨1739, 1747, 512, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_9 :
    m8a_30b_odBoxOk 2
      ⟨1747, 1755, 512, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_10 :
    m8a_30b_odBoxOk 2
      ⟨1755, 1771, 512, 45, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_11 :
    m8a_30b_odBoxOk 2
      ⟨1771, 1787, 512, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_12 :
    m8a_30b_odBoxOk 2
      ⟨1787, 1803, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_13 :
    m8a_30b_odBoxOk 2
      ⟨1803, 1811, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_14 :
    m8a_30b_odBoxOk 2
      ⟨1811, 1819, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_15 :
    m8a_30b_odBoxOk 2
      ⟨1819, 1835, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_16 :
    m8a_30b_odBoxOk 2
      ⟨1835, 1851, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_17 :
    m8a_30b_odBoxOk 2
      ⟨1851, 1867, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_18 :
    m8a_30b_odBoxOk 2
      ⟨1867, 1883, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_19 :
    m8a_30b_odBoxOk 2
      ⟨1883, 1899, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_20 :
    m8a_30b_odBoxOk 2
      ⟨1899, 1915, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_21 :
    m8a_30b_odBoxOk 2
      ⟨1915, 1931, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_22 :
    m8a_30b_odBoxOk 2
      ⟨1931, 1947, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_23 :
    m8a_30b_odBoxOk 2
      ⟨1947, 1963, 512, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_24 :
    m8a_30b_odBoxOk 2
      ⟨1963, 1995, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_25 :
    m8a_30b_odBoxOk 2
      ⟨1995, 2027, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_26 :
    m8a_30b_odBoxOk 2
      ⟨2027, 2059, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_27 :
    m8a_30b_odBoxOk 2
      ⟨2059, 2091, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_28 :
    m8a_30b_odBoxOk 2
      ⟨2091, 2123, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_29 :
    m8a_30b_odBoxOk 2
      ⟨2123, 2155, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_30 :
    m8a_30b_odBoxOk 2
      ⟨2155, 2187, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_31 :
    m8a_30b_odBoxOk 2
      ⟨2187, 2219, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_32 :
    m8a_30b_odBoxOk 2
      ⟨2219, 2251, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_33 :
    m8a_30b_odBoxOk 2
      ⟨2251, 2283, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_34 :
    m8a_30b_odBoxOk 2
      ⟨2283, 2315, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_35 :
    m8a_30b_odBoxOk 2
      ⟨2315, 2331, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_36 :
    m8a_30b_odBoxOk 2
      ⟨2331, 2347, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_37 :
    m8a_30b_odBoxOk 2
      ⟨2347, 2363, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_38 :
    m8a_30b_odBoxOk 2
      ⟨2363, 2379, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_39 :
    m8a_30b_odBoxOk 2
      ⟨2379, 2395, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_40 :
    m8a_30b_odBoxOk 2
      ⟨2395, 2411, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_41 :
    m8a_30b_odBoxOk 2
      ⟨2411, 2427, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_42 :
    m8a_30b_odBoxOk 2
      ⟨2427, 2443, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_43 :
    m8a_30b_odBoxOk 2
      ⟨2443, 2459, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_44 :
    m8a_30b_odBoxOk 2
      ⟨2459, 2475, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_45 :
    m8a_30b_odBoxOk 2
      ⟨2475, 2483, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_46 :
    m8a_30b_odBoxOk 2
      ⟨2483, 2491, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_47 :
    m8a_30b_odBoxOk 2
      ⟨2491, 2499, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_48 :
    m8a_30b_odBoxOk 2
      ⟨2499, 2507, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_49 :
    m8a_30b_odBoxOk 2
      ⟨2507, 2515, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_50 :
    m8a_30b_odBoxOk 2
      ⟨2515, 2523, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_51 :
    m8a_30b_odBoxOk 2
      ⟨2523, 2539, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_52 :
    m8a_30b_odBoxOk 2
      ⟨2539, 2555, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_53 :
    m8a_30b_odBoxOk 2
      ⟨2555, 2571, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_54 :
    m8a_30b_odBoxOk 2
      ⟨2571, 2587, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_55 :
    m8a_30b_odBoxOk 2
      ⟨2587, 2603, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_56 :
    m8a_30b_odBoxOk 2
      ⟨2603, 2619, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_57 :
    m8a_30b_odBoxOk 2
      ⟨2619, 2635, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_58 :
    m8a_30b_odBoxOk 2
      ⟨2635, 2667, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od2_g0_59 :
    m8a_30b_odBoxOk 2
      ⟨2667, 2691, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private def m8a_30b_od2_g0_boxes : List OddFastBox :=
  [⟨1627, 1659, 512, 45, 14, 4, true⟩, ⟨1659, 1675, 512, 45, 12, 1, true⟩,
   ⟨1675, 1691, 512, 45, 13, 1, true⟩, ⟨1691, 1707, 512, 45, 15, 1, true⟩,
   ⟨1707, 1715, 512, 45, 13, 1, true⟩, ⟨1715, 1723, 512, 45, 14, 1, true⟩,
   ⟨1723, 1731, 512, 45, 14, 1, true⟩, ⟨1731, 1739, 512, 45, 14, 1, true⟩,
   ⟨1739, 1747, 512, 45, 14, 1, true⟩, ⟨1747, 1755, 512, 45, 14, 1, true⟩,
   ⟨1755, 1771, 512, 45, 16, 4, true⟩, ⟨1771, 1787, 512, 45, 14, 1, true⟩,
   ⟨1787, 1803, 512, 45, 13, 1, true⟩, ⟨1803, 1811, 512, 45, 12, 1, false⟩,
   ⟨1811, 1819, 512, 45, 12, 1, false⟩, ⟨1819, 1835, 512, 45, 13, 1, false⟩,
   ⟨1835, 1851, 512, 45, 12, 1, false⟩, ⟨1851, 1867, 512, 45, 12, 1, false⟩,
   ⟨1867, 1883, 512, 45, 11, 1, false⟩, ⟨1883, 1899, 512, 45, 11, 1, false⟩,
   ⟨1899, 1915, 512, 45, 11, 1, false⟩, ⟨1915, 1931, 512, 45, 11, 1, false⟩,
   ⟨1931, 1947, 512, 45, 11, 1, false⟩, ⟨1947, 1963, 512, 45, 10, 1, false⟩,
   ⟨1963, 1995, 512, 45, 13, 1, false⟩, ⟨1995, 2027, 512, 45, 12, 1, false⟩,
   ⟨2027, 2059, 512, 45, 11, 1, false⟩, ⟨2059, 2091, 512, 44, 11, 1, false⟩,
   ⟨2091, 2123, 512, 44, 11, 1, false⟩, ⟨2123, 2155, 512, 44, 11, 1, false⟩,
   ⟨2155, 2187, 512, 44, 11, 1, false⟩, ⟨2187, 2219, 512, 44, 11, 1, false⟩,
   ⟨2219, 2251, 512, 44, 11, 1, false⟩, ⟨2251, 2283, 512, 44, 12, 1, false⟩,
   ⟨2283, 2315, 512, 44, 13, 1, false⟩, ⟨2315, 2331, 512, 44, 11, 1, false⟩,
   ⟨2331, 2347, 512, 44, 11, 1, false⟩, ⟨2347, 2363, 512, 44, 11, 1, false⟩,
   ⟨2363, 2379, 512, 44, 11, 1, false⟩, ⟨2379, 2395, 512, 44, 11, 1, false⟩,
   ⟨2395, 2411, 512, 44, 12, 1, false⟩, ⟨2411, 2427, 512, 44, 12, 1, false⟩,
   ⟨2427, 2443, 512, 44, 12, 1, false⟩, ⟨2443, 2459, 512, 44, 13, 1, false⟩,
   ⟨2459, 2475, 512, 44, 14, 1, false⟩, ⟨2475, 2483, 512, 44, 12, 1, false⟩,
   ⟨2483, 2491, 512, 44, 12, 1, false⟩, ⟨2491, 2499, 512, 44, 12, 1, false⟩,
   ⟨2499, 2507, 512, 44, 12, 1, false⟩, ⟨2507, 2515, 512, 44, 12, 1, false⟩,
   ⟨2515, 2523, 512, 44, 12, 1, false⟩, ⟨2523, 2539, 512, 44, 15, 1, false⟩,
   ⟨2539, 2555, 512, 44, 13, 1, false⟩, ⟨2555, 2571, 512, 44, 12, 1, false⟩,
   ⟨2571, 2587, 512, 43, 12, 1, false⟩, ⟨2587, 2603, 512, 43, 11, 1, false⟩,
   ⟨2603, 2619, 512, 43, 11, 1, false⟩, ⟨2619, 2635, 512, 43, 11, 1, false⟩,
   ⟨2635, 2667, 512, 43, 12, 1, false⟩, ⟨2667, 2691, 512, 43, 10, 1, false⟩]
private theorem m8a_30b_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_30b_pPos m8a_30b_pNeg m8a_30b_pPosCol m8a_30b_pNegCol
      1032 1034 2545 2550 2000 2 48 1 2691 512 1627 512 m8a_30b_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od2_g0_59 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_30b_od2_g0 :
    OnRect 1032 1034 2545 2550 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_30b_alpha 48 1 2
        1627 512 2691 512) :=
  m8a_30b_gOddSeg 2 1627 512 (by decide) 2691 512 (by decide)
    m8a_30b_od2_g0_boxes rfl m8a_30b_od2_g0_ok

private theorem m8a_30b_od3_g0_0 :
    m8a_30b_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_1 :
    m8a_30b_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_2 :
    m8a_30b_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_3 :
    m8a_30b_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_4 :
    m8a_30b_odBoxOk 3
      ⟨66, 67, 16, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_5 :
    m8a_30b_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_6 :
    m8a_30b_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_7 :
    m8a_30b_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_8 :
    m8a_30b_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_9 :
    m8a_30b_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_10 :
    m8a_30b_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_11 :
    m8a_30b_odBoxOk 3
      ⟨140, 141, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_12 :
    m8a_30b_odBoxOk 3
      ⟨141, 142, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_13 :
    m8a_30b_odBoxOk 3
      ⟨142, 143, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_14 :
    m8a_30b_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_15 :
    m8a_30b_odBoxOk 3
      ⟨287, 288, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_16 :
    m8a_30b_odBoxOk 3
      ⟨288, 289, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_17 :
    m8a_30b_odBoxOk 3
      ⟨578, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_18 :
    m8a_30b_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_19 :
    m8a_30b_odBoxOk 3
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_20 :
    m8a_30b_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_21 :
    m8a_30b_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_22 :
    m8a_30b_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_23 :
    m8a_30b_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_24 :
    m8a_30b_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_25 :
    m8a_30b_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_26 :
    m8a_30b_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_27 :
    m8a_30b_odBoxOk 3
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_28 :
    m8a_30b_odBoxOk 3
      ⟨589, 590, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_29 :
    m8a_30b_odBoxOk 3
      ⟨590, 591, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_30 :
    m8a_30b_odBoxOk 3
      ⟨591, 592, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_31 :
    m8a_30b_odBoxOk 3
      ⟨592, 593, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_32 :
    m8a_30b_odBoxOk 3
      ⟨593, 594, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_33 :
    m8a_30b_odBoxOk 3
      ⟨297, 298, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_34 :
    m8a_30b_odBoxOk 3
      ⟨298, 299, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_35 :
    m8a_30b_odBoxOk 3
      ⟨299, 300, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_36 :
    m8a_30b_odBoxOk 3
      ⟨300, 301, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_37 :
    m8a_30b_odBoxOk 3
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_38 :
    m8a_30b_odBoxOk 3
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_39 :
    m8a_30b_odBoxOk 3
      ⟨303, 305, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_40 :
    m8a_30b_odBoxOk 3
      ⟨305, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_41 :
    m8a_30b_odBoxOk 3
      ⟨307, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_42 :
    m8a_30b_odBoxOk 3
      ⟨309, 311, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_43 :
    m8a_30b_odBoxOk 3
      ⟨311, 313, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_44 :
    m8a_30b_odBoxOk 3
      ⟨313, 315, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_45 :
    m8a_30b_odBoxOk 3
      ⟨315, 317, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od3_g0_46 :
    m8a_30b_odBoxOk 3
      ⟨317, 319, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private def m8a_30b_od3_g0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 14, 4, true⟩, ⟨129, 130, 32, 44, 13, 1, true⟩,
   ⟨130, 131, 32, 44, 12, 1, true⟩, ⟨131, 132, 32, 44, 12, 1, true⟩,
   ⟨66, 67, 16, 44, 14, 4, true⟩, ⟨134, 135, 32, 44, 12, 1, true⟩,
   ⟨135, 136, 32, 44, 12, 1, true⟩, ⟨136, 137, 32, 44, 12, 1, true⟩,
   ⟨137, 138, 32, 44, 12, 1, true⟩, ⟨138, 139, 32, 44, 12, 1, true⟩,
   ⟨139, 140, 32, 44, 12, 1, true⟩, ⟨140, 141, 32, 44, 12, 1, true⟩,
   ⟨141, 142, 32, 44, 13, 1, true⟩, ⟨142, 143, 32, 44, 14, 1, true⟩,
   ⟨286, 287, 64, 44, 13, 1, true⟩, ⟨287, 288, 64, 44, 13, 1, true⟩,
   ⟨288, 289, 64, 44, 15, 1, false⟩, ⟨578, 579, 128, 44, 13, 1, false⟩,
   ⟨579, 580, 128, 44, 13, 1, false⟩, ⟨580, 581, 128, 44, 13, 1, false⟩,
   ⟨581, 582, 128, 44, 14, 1, false⟩, ⟨582, 583, 128, 44, 14, 1, false⟩,
   ⟨583, 584, 128, 44, 14, 1, false⟩, ⟨584, 585, 128, 44, 14, 1, false⟩,
   ⟨585, 586, 128, 44, 14, 1, false⟩, ⟨586, 587, 128, 44, 14, 1, false⟩,
   ⟨587, 588, 128, 44, 14, 1, false⟩, ⟨588, 589, 128, 44, 14, 1, false⟩,
   ⟨589, 590, 128, 44, 14, 1, false⟩, ⟨590, 591, 128, 44, 14, 1, false⟩,
   ⟨591, 592, 128, 44, 14, 1, false⟩, ⟨592, 593, 128, 44, 14, 1, false⟩,
   ⟨593, 594, 128, 44, 13, 1, false⟩, ⟨297, 298, 64, 44, 15, 1, false⟩,
   ⟨298, 299, 64, 44, 14, 1, false⟩, ⟨299, 300, 64, 44, 13, 1, false⟩,
   ⟨300, 301, 64, 44, 13, 1, false⟩, ⟨301, 302, 64, 44, 12, 1, false⟩,
   ⟨302, 303, 64, 44, 12, 1, false⟩, ⟨303, 305, 64, 44, 14, 1, false⟩,
   ⟨305, 307, 64, 44, 12, 1, false⟩, ⟨307, 309, 64, 44, 12, 1, false⟩,
   ⟨309, 311, 64, 44, 11, 1, false⟩, ⟨311, 313, 64, 44, 11, 1, false⟩,
   ⟨313, 315, 64, 44, 11, 1, false⟩, ⟨315, 317, 64, 44, 10, 1, false⟩,
   ⟨317, 319, 64, 44, 10, 1, false⟩]
private theorem m8a_30b_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_30b_pPos m8a_30b_pNeg m8a_30b_pPosCol m8a_30b_pNegCol
      1032 1034 2545 2550 2000 3 48 1 319 64 128 32 m8a_30b_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od3_g0_46 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_30b_od3_g0 :
    OnRect 1032 1034 2545 2550 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_30b_alpha 48 1 3
        128 32 319 64) :=
  m8a_30b_gOddSeg 3 128 32 (by decide) 319 64 (by decide)
    m8a_30b_od3_g0_boxes rfl m8a_30b_od3_g0_ok

private theorem m8a_30b_od4_g0_0 :
    m8a_30b_odBoxOk 4
      ⟨5820, 5849, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od4_g0_1 :
    m8a_30b_odBoxOk 4
      ⟨5849, 5878, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od4_g0_2 :
    m8a_30b_odBoxOk 4
      ⟨5878, 5907, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od4_g0_3 :
    m8a_30b_odBoxOk 4
      ⟨5907, 5936, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od4_g0_4 :
    m8a_30b_odBoxOk 4
      ⟨5936, 5965, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od4_g0_5 :
    m8a_30b_odBoxOk 4
      ⟨5965, 5994, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od4_g0_6 :
    m8a_30b_odBoxOk 4
      ⟨5994, 6023, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od4_g0_7 :
    m8a_30b_odBoxOk 4
      ⟨6023, 6052, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od4_g0_8 :
    m8a_30b_odBoxOk 4
      ⟨6052, 6081, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od4_g0_9 :
    m8a_30b_odBoxOk 4
      ⟨6081, 6110, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od4_g0_10 :
    m8a_30b_odBoxOk 4
      ⟨6110, 6139, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od4_g0_11 :
    m8a_30b_odBoxOk 4
      ⟨6139, 6168, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od4_g0_12 :
    m8a_30b_odBoxOk 4
      ⟨6168, 6197, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od4_g0_13 :
    m8a_30b_odBoxOk 4
      ⟨6197, 6226, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od4_g0_14 :
    m8a_30b_odBoxOk 4
      ⟨3113, 3142, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m8a_30b_od4_g0_boxes : List OddFastBox :=
  [⟨5820, 5849, 1024, 43, 11, 1, false⟩, ⟨5849, 5878, 1024, 43, 11, 1, false⟩,
   ⟨5878, 5907, 1024, 43, 11, 1, false⟩, ⟨5907, 5936, 1024, 43, 11, 1, false⟩,
   ⟨5936, 5965, 1024, 43, 12, 1, false⟩, ⟨5965, 5994, 1024, 43, 13, 1, false⟩,
   ⟨5994, 6023, 1024, 43, 13, 1, false⟩, ⟨6023, 6052, 1024, 43, 13, 1, false⟩,
   ⟨6052, 6081, 1024, 43, 13, 1, false⟩, ⟨6081, 6110, 1024, 43, 13, 1, false⟩,
   ⟨6110, 6139, 1024, 43, 12, 1, false⟩, ⟨6139, 6168, 1024, 43, 11, 1, false⟩,
   ⟨6168, 6197, 1024, 42, 11, 1, false⟩, ⟨6197, 6226, 1024, 42, 11, 1, false⟩,
   ⟨3113, 3142, 512, 42, 12, 1, false⟩]
private theorem m8a_30b_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_30b_pPos m8a_30b_pNeg m8a_30b_pPosCol m8a_30b_pNegCol
      1032 1034 2545 2550 2000 4 48 1 3142 512 5820 1024 m8a_30b_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od4_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od4_g0_14 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_30b_od4_g0 :
    OnRect 1032 1034 2545 2550 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_30b_alpha 48 1 4
        5820 1024 3142 512) :=
  m8a_30b_gOddSeg 4 5820 1024 (by decide) 3142 512 (by decide)
    m8a_30b_od4_g0_boxes rfl m8a_30b_od4_g0_ok

private theorem m8a_30b_od5_g0_0 :
    m8a_30b_odBoxOk 5
      ⟨6469, 6501, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od5_g0_1 :
    m8a_30b_odBoxOk 5
      ⟨6501, 6533, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od5_g0_2 :
    m8a_30b_odBoxOk 5
      ⟨6533, 6565, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od5_g0_3 :
    m8a_30b_odBoxOk 5
      ⟨6565, 6597, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od5_g0_4 :
    m8a_30b_odBoxOk 5
      ⟨6597, 6629, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od5_g0_5 :
    m8a_30b_odBoxOk 5
      ⟨6629, 6661, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od5_g0_6 :
    m8a_30b_odBoxOk 5
      ⟨6661, 6693, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od5_g0_7 :
    m8a_30b_odBoxOk 5
      ⟨6693, 6725, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private def m8a_30b_od5_g0_boxes : List OddFastBox :=
  [⟨6469, 6501, 1024, 42, 11, 1, true⟩, ⟨6501, 6533, 1024, 42, 12, 1, true⟩,
   ⟨6533, 6565, 1024, 42, 13, 1, true⟩, ⟨6565, 6597, 1024, 42, 14, 1, true⟩,
   ⟨6597, 6629, 1024, 42, 13, 1, true⟩, ⟨6629, 6661, 1024, 42, 12, 1, true⟩,
   ⟨6661, 6693, 1024, 42, 12, 1, false⟩, ⟨6693, 6725, 1024, 42, 11, 1, false⟩]
private theorem m8a_30b_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_30b_pPos m8a_30b_pNeg m8a_30b_pPosCol m8a_30b_pNegCol
      1032 1034 2545 2550 2000 5 48 1 6725 1024 6469 1024 m8a_30b_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od5_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_30b_od5_g0 :
    OnRect 1032 1034 2545 2550 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_30b_alpha 48 1 5
        6469 1024 6725 1024) :=
  m8a_30b_gOddSeg 5 6469 1024 (by decide) 6725 1024 (by decide)
    m8a_30b_od5_g0_boxes rfl m8a_30b_od5_g0_ok

private theorem m8a_30b_od6_g0_0 :
    m8a_30b_odBoxOk 6
      ⟨7453, 7493, 1024, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od6_g0_1 :
    m8a_30b_odBoxOk 6
      ⟨7493, 7513, 1024, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od6_g0_2 :
    m8a_30b_odBoxOk 6
      ⟨7513, 7533, 1024, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od6_g0_3 :
    m8a_30b_odBoxOk 6
      ⟨7533, 7553, 1024, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od6_g0_4 :
    m8a_30b_odBoxOk 6
      ⟨7553, 7573, 1024, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od6_g0_5 :
    m8a_30b_odBoxOk 6
      ⟨7573, 7593, 1024, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od6_g0_6 :
    m8a_30b_odBoxOk 6
      ⟨7593, 7613, 1024, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od6_g0_7 :
    m8a_30b_odBoxOk 6
      ⟨7613, 7633, 1024, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od6_g0_8 :
    m8a_30b_odBoxOk 6
      ⟨7633, 7653, 1024, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od6_g0_9 :
    m8a_30b_odBoxOk 6
      ⟨7653, 7673, 1024, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od6_g0_10 :
    m8a_30b_odBoxOk 6
      ⟨7673, 7693, 1024, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_30b_od6_g0_11 :
    m8a_30b_odBoxOk 6
      ⟨7693, 7713, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od6_g0_12 :
    m8a_30b_odBoxOk 6
      ⟨7713, 7733, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_30b_od6_g0_13 :
    m8a_30b_odBoxOk 6
      ⟨7733, 7773, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private def m8a_30b_od6_g0_boxes : List OddFastBox :=
  [⟨7453, 7493, 1024, 41, 13, 1, true⟩, ⟨7493, 7513, 1024, 41, 11, 1, true⟩,
   ⟨7513, 7533, 1024, 41, 11, 1, true⟩, ⟨7533, 7553, 1024, 41, 12, 1, true⟩,
   ⟨7553, 7573, 1024, 41, 12, 1, true⟩, ⟨7573, 7593, 1024, 41, 12, 1, true⟩,
   ⟨7593, 7613, 1024, 41, 12, 1, true⟩, ⟨7613, 7633, 1024, 41, 12, 1, true⟩,
   ⟨7633, 7653, 1024, 41, 12, 1, true⟩, ⟨7653, 7673, 1024, 41, 11, 1, true⟩,
   ⟨7673, 7693, 1024, 41, 11, 1, true⟩, ⟨7693, 7713, 1024, 41, 11, 1, false⟩,
   ⟨7713, 7733, 1024, 41, 11, 1, false⟩, ⟨7733, 7773, 1024, 41, 13, 1, false⟩]
private theorem m8a_30b_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_30b_pPos m8a_30b_pNeg m8a_30b_pPosCol m8a_30b_pNegCol
      1032 1034 2545 2550 2000 6 48 1 7773 1024 7453 1024 m8a_30b_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od6_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od6_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od6_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od6_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od6_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od6_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od6_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_30b_od6_g0_13 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_30b_od6_g0 :
    OnRect 1032 1034 2545 2550 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_30b_alpha 48 1 6
        7453 1024 7773 1024) :=
  m8a_30b_gOddSeg 6 7453 1024 (by decide) 7773 1024 (by decide)
    m8a_30b_od6_g0_boxes rfl m8a_30b_od6_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
