/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAA07baCore

/-!
# Tile-level gap boxes for `m9aaa_07ba` (windows the parent `pcp013` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m9aaa_07ba_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m9aaa_07ba_m11 m9aaa_07ba_m12 m9aaa_07ba_m22
      m9aaa_07ba_m11Col m9aaa_07ba_m12Col m9aaa_07ba_m22Col
      m9aaa_07ba_hsI m9aaa_07ba_hσI m9aaa_07ba_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 16528 16544 43670 43695 32000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aaa_07ba_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9aaa_07ba_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m9aaa_07ba_m11 m9aaa_07ba_m12 m9aaa_07ba_m22
    m9aaa_07ba_m11Col m9aaa_07ba_m12Col m9aaa_07ba_m22Col
    (by decide) (by decide) (by decide) m9aaa_07ba_mat_ok
    m9aaa_07ba_m11Col_ok m9aaa_07ba_m12Col_ok m9aaa_07ba_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m9aaa_07ba_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m9aaa_07ba_pPos m9aaa_07ba_pNeg
      m9aaa_07ba_pPosCol m9aaa_07ba_pNegCol
      16528 16544 43670 43695 32000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 16528 16544 43670 43695 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aaa_07ba_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m9aaa_07ba_δ0I.Mem s35_scale
      (((43670 + 43695 - (16528 + 16544) : ℤ) : ℝ) / ((2 * 32000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m9aaa_07ba_hδI.Mem s35_scale
      (((43695 - 43670 + (16544 - 16528) : ℤ) : ℝ) / ((2 * 32000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9aaa_07ba_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9aaa_07ba_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m9aaa_07ba_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m9aaa_07ba_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9aaa_07ba_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m9aaa_07ba_psi_ok
    m9aaa_07ba_pPosCol_ok m9aaa_07ba_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m9aaa_07ba_ev0_g0_0 :
    m9aaa_07ba_evBoxOk 0
      ⟨384, 385, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_ev0_g0_1 :
    m9aaa_07ba_evBoxOk 0
      ⟨385, 386, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private def m9aaa_07ba_ev0_g0_boxes : List EvenFastBox :=
  [⟨384, 385, 128, 23, 7, 1⟩, ⟨385, 386, 128, 23, 7, 1⟩]
private theorem m9aaa_07ba_ev0_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9aaa_07ba_m11 m9aaa_07ba_m12 m9aaa_07ba_m22
      m9aaa_07ba_m11Col m9aaa_07ba_m12Col m9aaa_07ba_m22Col
      m9aaa_07ba_hsI m9aaa_07ba_hσI m9aaa_07ba_heI
      0 48 1 386 128 384 128 m9aaa_07ba_ev0_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev0_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev0_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem m9aaa_07ba_ev0_g0 :
    OnRect 16528 16544 43670 43695 32000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aaa_07ba_alpha 48 1 0
        384 128 386 128) :=
  m9aaa_07ba_gEvenSeg 0 384 128 (by decide) 386 128 (by decide)
    m9aaa_07ba_ev0_g0_boxes rfl m9aaa_07ba_ev0_g0_ok

private theorem m9aaa_07ba_ev2_g0_0 :
    m9aaa_07ba_evBoxOk 2
      ⟨1536, 1537, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_ev2_g0_1 :
    m9aaa_07ba_evBoxOk 2
      ⟨1537, 1539, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_ev2_g0_2 :
    m9aaa_07ba_evBoxOk 2
      ⟨1539, 1543, 512, 23, 8, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_ev2_g0_3 :
    m9aaa_07ba_evBoxOk 2
      ⟨1543, 1544, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private def m9aaa_07ba_ev2_g0_boxes : List EvenFastBox :=
  [⟨1536, 1537, 512, 27, 8, 1⟩, ⟨1537, 1539, 512, 27, 8, 1⟩, ⟨1539, 1543, 512, 23, 8, 1⟩,
   ⟨1543, 1544, 512, 27, 7, 1⟩]
private theorem m9aaa_07ba_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9aaa_07ba_m11 m9aaa_07ba_m12 m9aaa_07ba_m22
      m9aaa_07ba_m11Col m9aaa_07ba_m12Col m9aaa_07ba_m22Col
      m9aaa_07ba_hsI m9aaa_07ba_hσI m9aaa_07ba_heI
      2 48 1 1544 512 1536 512 m9aaa_07ba_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev2_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev2_g0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev2_g0_3 <|
  checkEvenSegFast_nil (by decide)

private theorem m9aaa_07ba_ev2_g0 :
    OnRect 16528 16544 43670 43695 32000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aaa_07ba_alpha 48 1 2
        1536 512 1544 512) :=
  m9aaa_07ba_gEvenSeg 2 1536 512 (by decide) 1544 512 (by decide)
    m9aaa_07ba_ev2_g0_boxes rfl m9aaa_07ba_ev2_g0_ok

private theorem m9aaa_07ba_ev2_g1_0 :
    m9aaa_07ba_evBoxOk 2
      ⟨5601, 5610, 1024, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_ev2_g1_1 :
    m9aaa_07ba_evBoxOk 2
      ⟨5610, 5619, 1024, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_ev2_g1_2 :
    m9aaa_07ba_evBoxOk 2
      ⟨5619, 5628, 1024, 22, 10, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_ev2_g1_3 :
    m9aaa_07ba_evBoxOk 2
      ⟨11256, 11265, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_ev2_g1_4 :
    m9aaa_07ba_evBoxOk 2
      ⟨11265, 11274, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_ev2_g1_5 :
    m9aaa_07ba_evBoxOk 2
      ⟨11274, 11283, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_ev2_g1_6 :
    m9aaa_07ba_evBoxOk 2
      ⟨11283, 11292, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_ev2_g1_7 :
    m9aaa_07ba_evBoxOk 2
      ⟨11292, 11301, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_ev2_g1_8 :
    m9aaa_07ba_evBoxOk 2
      ⟨11301, 11310, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_ev2_g1_9 :
    m9aaa_07ba_evBoxOk 2
      ⟨11310, 11319, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_ev2_g1_10 :
    m9aaa_07ba_evBoxOk 2
      ⟨11319, 11328, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_ev2_g1_11 :
    m9aaa_07ba_evBoxOk 2
      ⟨11328, 11337, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_ev2_g1_12 :
    m9aaa_07ba_evBoxOk 2
      ⟨11337, 11346, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_ev2_g1_13 :
    m9aaa_07ba_evBoxOk 2
      ⟨11346, 11355, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_ev2_g1_14 :
    m9aaa_07ba_evBoxOk 2
      ⟨11355, 11364, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_ev2_g1_15 :
    m9aaa_07ba_evBoxOk 2
      ⟨11364, 11373, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_ev2_g1_16 :
    m9aaa_07ba_evBoxOk 2
      ⟨11373, 11382, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_ev2_g1_17 :
    m9aaa_07ba_evBoxOk 2
      ⟨11382, 11391, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_ev2_g1_18 :
    m9aaa_07ba_evBoxOk 2
      ⟨11391, 11400, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_ev2_g1_19 :
    m9aaa_07ba_evBoxOk 2
      ⟨11400, 11409, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_ev2_g1_20 :
    m9aaa_07ba_evBoxOk 2
      ⟨11409, 11418, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_ev2_g1_21 :
    m9aaa_07ba_evBoxOk 2
      ⟨11418, 11427, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_ev2_g1_22 :
    m9aaa_07ba_evBoxOk 2
      ⟨11427, 11445, 2048, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_ev2_g1_23 :
    m9aaa_07ba_evBoxOk 2
      ⟨11445, 11463, 2048, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_ev2_g1_24 :
    m9aaa_07ba_evBoxOk 2
      ⟨22926, 22953, 4096, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_ev2_g1_25 :
    m9aaa_07ba_evBoxOk 2
      ⟨22953, 22980, 4096, 26, 7, 1⟩ = true := by
  decide +kernel
private def m9aaa_07ba_ev2_g1_boxes : List EvenFastBox :=
  [⟨5601, 5610, 1024, 22, 8, 1⟩, ⟨5610, 5619, 1024, 22, 8, 1⟩, ⟨5619, 5628, 1024, 22, 10, 1⟩,
   ⟨11256, 11265, 2048, 26, 7, 1⟩, ⟨11265, 11274, 2048, 26, 7, 1⟩, ⟨11274, 11283, 2048, 26, 7, 1⟩,
   ⟨11283, 11292, 2048, 26, 7, 1⟩, ⟨11292, 11301, 2048, 26, 7, 1⟩, ⟨11301, 11310, 2048, 26, 7, 1⟩,
   ⟨11310, 11319, 2048, 26, 7, 1⟩, ⟨11319, 11328, 2048, 26, 7, 1⟩, ⟨11328, 11337, 2048, 26, 7, 1⟩,
   ⟨11337, 11346, 2048, 26, 7, 1⟩, ⟨11346, 11355, 2048, 26, 7, 1⟩, ⟨11355, 11364, 2048, 26, 7, 1⟩,
   ⟨11364, 11373, 2048, 26, 7, 1⟩, ⟨11373, 11382, 2048, 26, 7, 1⟩, ⟨11382, 11391, 2048, 26, 7, 1⟩,
   ⟨11391, 11400, 2048, 26, 7, 1⟩, ⟨11400, 11409, 2048, 26, 7, 1⟩, ⟨11409, 11418, 2048, 26, 7, 1⟩,
   ⟨11418, 11427, 2048, 26, 7, 1⟩, ⟨11427, 11445, 2048, 22, 8, 1⟩, ⟨11445, 11463, 2048, 22, 8, 1⟩,
   ⟨22926, 22953, 4096, 26, 7, 1⟩, ⟨22953, 22980, 4096, 26, 7, 1⟩]
private theorem m9aaa_07ba_ev2_g1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9aaa_07ba_m11 m9aaa_07ba_m12 m9aaa_07ba_m22
      m9aaa_07ba_m11Col m9aaa_07ba_m12Col m9aaa_07ba_m22Col
      m9aaa_07ba_hsI m9aaa_07ba_hσI m9aaa_07ba_heI
      2 48 1 22980 4096 5601 1024 m9aaa_07ba_ev2_g1_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev2_g1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev2_g1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev2_g1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev2_g1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev2_g1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev2_g1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev2_g1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev2_g1_7 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev2_g1_8 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev2_g1_9 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev2_g1_10 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev2_g1_11 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev2_g1_12 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev2_g1_13 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev2_g1_14 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev2_g1_15 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev2_g1_16 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev2_g1_17 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev2_g1_18 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev2_g1_19 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev2_g1_20 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev2_g1_21 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev2_g1_22 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev2_g1_23 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev2_g1_24 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev2_g1_25 <|
  checkEvenSegFast_nil (by decide)

private theorem m9aaa_07ba_ev2_g1 :
    OnRect 16528 16544 43670 43695 32000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aaa_07ba_alpha 48 1 2
        5601 1024 22980 4096) :=
  m9aaa_07ba_gEvenSeg 2 5601 1024 (by decide) 22980 4096 (by decide)
    m9aaa_07ba_ev2_g1_boxes rfl m9aaa_07ba_ev2_g1_ok

private theorem m9aaa_07ba_ev4_g0_0 :
    m9aaa_07ba_evBoxOk 4
      ⟨640, 641, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_ev4_g0_1 :
    m9aaa_07ba_evBoxOk 4
      ⟨641, 642, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private def m9aaa_07ba_ev4_g0_boxes : List EvenFastBox :=
  [⟨640, 641, 128, 22, 7, 1⟩, ⟨641, 642, 128, 22, 5, 1⟩]
private theorem m9aaa_07ba_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9aaa_07ba_m11 m9aaa_07ba_m12 m9aaa_07ba_m22
      m9aaa_07ba_m11Col m9aaa_07ba_m12Col m9aaa_07ba_m22Col
      m9aaa_07ba_hsI m9aaa_07ba_hσI m9aaa_07ba_heI
      4 48 1 642 128 640 128 m9aaa_07ba_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev4_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem m9aaa_07ba_ev4_g0 :
    OnRect 16528 16544 43670 43695 32000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aaa_07ba_alpha 48 1 4
        640 128 642 128) :=
  m9aaa_07ba_gEvenSeg 4 640 128 (by decide) 642 128 (by decide)
    m9aaa_07ba_ev4_g0_boxes rfl m9aaa_07ba_ev4_g0_ok

private theorem m9aaa_07ba_ev4_g1_0 :
    m9aaa_07ba_evBoxOk 4
      ⟨2743, 2747, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_ev4_g1_1 :
    m9aaa_07ba_evBoxOk 4
      ⟨2747, 2751, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_ev4_g1_2 :
    m9aaa_07ba_evBoxOk 4
      ⟨2751, 2755, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_ev4_g1_3 :
    m9aaa_07ba_evBoxOk 4
      ⟨2755, 2759, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private def m9aaa_07ba_ev4_g1_boxes : List EvenFastBox :=
  [⟨2743, 2747, 512, 22, 7, 1⟩, ⟨2747, 2751, 512, 22, 7, 1⟩, ⟨2751, 2755, 512, 22, 7, 1⟩,
   ⟨2755, 2759, 512, 22, 7, 1⟩]
private theorem m9aaa_07ba_ev4_g1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9aaa_07ba_m11 m9aaa_07ba_m12 m9aaa_07ba_m22
      m9aaa_07ba_m11Col m9aaa_07ba_m12Col m9aaa_07ba_m22Col
      m9aaa_07ba_hsI m9aaa_07ba_hσI m9aaa_07ba_heI
      4 48 1 2759 512 2743 512 m9aaa_07ba_ev4_g1_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev4_g1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev4_g1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev4_g1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev4_g1_3 <|
  checkEvenSegFast_nil (by decide)

private theorem m9aaa_07ba_ev4_g1 :
    OnRect 16528 16544 43670 43695 32000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aaa_07ba_alpha 48 1 4
        2743 512 2759 512) :=
  m9aaa_07ba_gEvenSeg 4 2743 512 (by decide) 2759 512 (by decide)
    m9aaa_07ba_ev4_g1_boxes rfl m9aaa_07ba_ev4_g1_ok

private theorem m9aaa_07ba_ev6_g0_0 :
    m9aaa_07ba_evBoxOk 6
      ⟨1792, 1793, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_ev6_g0_1 :
    m9aaa_07ba_evBoxOk 6
      ⟨1793, 1795, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_ev6_g0_2 :
    m9aaa_07ba_evBoxOk 6
      ⟨1795, 1796, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private def m9aaa_07ba_ev6_g0_boxes : List EvenFastBox :=
  [⟨1792, 1793, 256, 25, 8, 1⟩, ⟨1793, 1795, 256, 21, 6, 1⟩, ⟨1795, 1796, 256, 25, 6, 1⟩]
private theorem m9aaa_07ba_ev6_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9aaa_07ba_m11 m9aaa_07ba_m12 m9aaa_07ba_m22
      m9aaa_07ba_m11Col m9aaa_07ba_m12Col m9aaa_07ba_m22Col
      m9aaa_07ba_hsI m9aaa_07ba_hσI m9aaa_07ba_heI
      6 48 1 1796 256 1792 256 m9aaa_07ba_ev6_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev6_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev6_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m9aaa_07ba_ev6_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem m9aaa_07ba_ev6_g0 :
    OnRect 16528 16544 43670 43695 32000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9aaa_07ba_alpha 48 1 6
        1792 256 1796 256) :=
  m9aaa_07ba_gEvenSeg 6 1792 256 (by decide) 1796 256 (by decide)
    m9aaa_07ba_ev6_g0_boxes rfl m9aaa_07ba_ev6_g0_ok

private theorem m9aaa_07ba_od0_g0_0 :
    m9aaa_07ba_odBoxOk 0
      ⟨192, 193, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od0_g0_1 :
    m9aaa_07ba_odBoxOk 0
      ⟨193, 194, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private def m9aaa_07ba_od0_g0_boxes : List OddFastBox :=
  [⟨192, 193, 64, 45, 14, 1, false⟩, ⟨193, 194, 64, 45, 9, 1, false⟩]
private theorem m9aaa_07ba_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aaa_07ba_pPos m9aaa_07ba_pNeg m9aaa_07ba_pPosCol m9aaa_07ba_pNegCol
      16528 16544 43670 43695 32000 0 48 1 194 64 192 64 m9aaa_07ba_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od0_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m9aaa_07ba_od0_g0 :
    OnRect 16528 16544 43670 43695 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aaa_07ba_alpha 48 1 0
        192 64 194 64) :=
  m9aaa_07ba_gOddSeg 0 192 64 (by decide) 194 64 (by decide)
    m9aaa_07ba_od0_g0_boxes rfl m9aaa_07ba_od0_g0_ok

private theorem m9aaa_07ba_od0_g1_0 :
    m9aaa_07ba_odBoxOk 0
      ⟨7547, 7575, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od0_g1_1 :
    m9aaa_07ba_odBoxOk 0
      ⟨7575, 7603, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od0_g1_2 :
    m9aaa_07ba_odBoxOk 0
      ⟨7603, 7631, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od0_g1_3 :
    m9aaa_07ba_odBoxOk 0
      ⟨7631, 7659, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private def m9aaa_07ba_od0_g1_boxes : List OddFastBox :=
  [⟨7547, 7575, 1024, 41, 11, 1, false⟩, ⟨7575, 7603, 1024, 41, 11, 1, false⟩,
   ⟨7603, 7631, 1024, 41, 11, 1, false⟩, ⟨7631, 7659, 1024, 41, 11, 1, false⟩]
private theorem m9aaa_07ba_od0_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aaa_07ba_pPos m9aaa_07ba_pNeg m9aaa_07ba_pPosCol m9aaa_07ba_pNegCol
      16528 16544 43670 43695 32000 0 48 1 7659 1024 7547 1024 m9aaa_07ba_od0_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od0_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od0_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od0_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od0_g1_3 <|
  checkOddSegFast_nil (by decide)

private theorem m9aaa_07ba_od0_g1 :
    OnRect 16528 16544 43670 43695 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aaa_07ba_alpha 48 1 0
        7547 1024 7659 1024) :=
  m9aaa_07ba_gOddSeg 0 7547 1024 (by decide) 7659 1024 (by decide)
    m9aaa_07ba_od0_g1_boxes rfl m9aaa_07ba_od0_g1_ok

private theorem m9aaa_07ba_od1_g0_0 :
    m9aaa_07ba_odBoxOk 1
      ⟨128, 129, 64, 46, 16, 4, true⟩ = true := by
  decide +kernel
private def m9aaa_07ba_od1_g0_boxes : List OddFastBox :=
  [⟨128, 129, 64, 46, 16, 4, true⟩]
private theorem m9aaa_07ba_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aaa_07ba_pPos m9aaa_07ba_pNeg m9aaa_07ba_pPosCol m9aaa_07ba_pNegCol
      16528 16544 43670 43695 32000 1 48 1 129 64 128 64 m9aaa_07ba_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od1_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m9aaa_07ba_od1_g0 :
    OnRect 16528 16544 43670 43695 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aaa_07ba_alpha 48 1 1
        128 64 129 64) :=
  m9aaa_07ba_gOddSeg 1 128 64 (by decide) 129 64 (by decide)
    m9aaa_07ba_od1_g0_boxes rfl m9aaa_07ba_od1_g0_ok

private theorem m9aaa_07ba_od2_g0_0 :
    m9aaa_07ba_odBoxOk 2
      ⟨1749, 1765, 512, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_1 :
    m9aaa_07ba_odBoxOk 2
      ⟨1765, 1781, 512, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_2 :
    m9aaa_07ba_odBoxOk 2
      ⟨1781, 1797, 512, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_3 :
    m9aaa_07ba_odBoxOk 2
      ⟨1797, 1805, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_4 :
    m9aaa_07ba_odBoxOk 2
      ⟨1805, 1813, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_5 :
    m9aaa_07ba_odBoxOk 2
      ⟨1813, 1821, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_6 :
    m9aaa_07ba_odBoxOk 2
      ⟨1821, 1829, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_7 :
    m9aaa_07ba_odBoxOk 2
      ⟨1829, 1837, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_8 :
    m9aaa_07ba_odBoxOk 2
      ⟨1837, 1845, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_9 :
    m9aaa_07ba_odBoxOk 2
      ⟨1845, 1853, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_10 :
    m9aaa_07ba_odBoxOk 2
      ⟨1853, 1861, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_11 :
    m9aaa_07ba_odBoxOk 2
      ⟨1861, 1869, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_12 :
    m9aaa_07ba_odBoxOk 2
      ⟨1869, 1877, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_13 :
    m9aaa_07ba_odBoxOk 2
      ⟨1877, 1885, 512, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_14 :
    m9aaa_07ba_odBoxOk 2
      ⟨1885, 1889, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_15 :
    m9aaa_07ba_odBoxOk 2
      ⟨1889, 1893, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_16 :
    m9aaa_07ba_odBoxOk 2
      ⟨1893, 1897, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_17 :
    m9aaa_07ba_odBoxOk 2
      ⟨1897, 1901, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_18 :
    m9aaa_07ba_odBoxOk 2
      ⟨1901, 1905, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_19 :
    m9aaa_07ba_odBoxOk 2
      ⟨1905, 1909, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_20 :
    m9aaa_07ba_odBoxOk 2
      ⟨1909, 1913, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_21 :
    m9aaa_07ba_odBoxOk 2
      ⟨1913, 1917, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_22 :
    m9aaa_07ba_odBoxOk 2
      ⟨1917, 1921, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_23 :
    m9aaa_07ba_odBoxOk 2
      ⟨1921, 1925, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_24 :
    m9aaa_07ba_odBoxOk 2
      ⟨1925, 1929, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_25 :
    m9aaa_07ba_odBoxOk 2
      ⟨1929, 1933, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_26 :
    m9aaa_07ba_odBoxOk 2
      ⟨1933, 1937, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_27 :
    m9aaa_07ba_odBoxOk 2
      ⟨1937, 1941, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_28 :
    m9aaa_07ba_odBoxOk 2
      ⟨1941, 1945, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_29 :
    m9aaa_07ba_odBoxOk 2
      ⟨1945, 1949, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_30 :
    m9aaa_07ba_odBoxOk 2
      ⟨1949, 1953, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_31 :
    m9aaa_07ba_odBoxOk 2
      ⟨1953, 1957, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_32 :
    m9aaa_07ba_odBoxOk 2
      ⟨1957, 1961, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_33 :
    m9aaa_07ba_odBoxOk 2
      ⟨1961, 1965, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_34 :
    m9aaa_07ba_odBoxOk 2
      ⟨1965, 1973, 512, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_35 :
    m9aaa_07ba_odBoxOk 2
      ⟨1973, 1981, 512, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_36 :
    m9aaa_07ba_odBoxOk 2
      ⟨1981, 1989, 512, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_37 :
    m9aaa_07ba_odBoxOk 2
      ⟨1989, 1997, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_38 :
    m9aaa_07ba_odBoxOk 2
      ⟨1997, 2005, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_39 :
    m9aaa_07ba_odBoxOk 2
      ⟨2005, 2013, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_40 :
    m9aaa_07ba_odBoxOk 2
      ⟨2013, 2021, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_41 :
    m9aaa_07ba_odBoxOk 2
      ⟨2021, 2029, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_42 :
    m9aaa_07ba_odBoxOk 2
      ⟨2029, 2037, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_43 :
    m9aaa_07ba_odBoxOk 2
      ⟨2037, 2045, 512, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_44 :
    m9aaa_07ba_odBoxOk 2
      ⟨2045, 2053, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_45 :
    m9aaa_07ba_odBoxOk 2
      ⟨2053, 2061, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_46 :
    m9aaa_07ba_odBoxOk 2
      ⟨2061, 2069, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_47 :
    m9aaa_07ba_odBoxOk 2
      ⟨2069, 2077, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_48 :
    m9aaa_07ba_odBoxOk 2
      ⟨2077, 2085, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_49 :
    m9aaa_07ba_odBoxOk 2
      ⟨2085, 2093, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_50 :
    m9aaa_07ba_odBoxOk 2
      ⟨2093, 2101, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_51 :
    m9aaa_07ba_odBoxOk 2
      ⟨2101, 2109, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_52 :
    m9aaa_07ba_odBoxOk 2
      ⟨2109, 2117, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_53 :
    m9aaa_07ba_odBoxOk 2
      ⟨2117, 2125, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_54 :
    m9aaa_07ba_odBoxOk 2
      ⟨2125, 2133, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_55 :
    m9aaa_07ba_odBoxOk 2
      ⟨2133, 2141, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_56 :
    m9aaa_07ba_odBoxOk 2
      ⟨2141, 2149, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_57 :
    m9aaa_07ba_odBoxOk 2
      ⟨2149, 2153, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_58 :
    m9aaa_07ba_odBoxOk 2
      ⟨2153, 2157, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_59 :
    m9aaa_07ba_odBoxOk 2
      ⟨2157, 2161, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_60 :
    m9aaa_07ba_odBoxOk 2
      ⟨2161, 2165, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_61 :
    m9aaa_07ba_odBoxOk 2
      ⟨2165, 2169, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_62 :
    m9aaa_07ba_odBoxOk 2
      ⟨2169, 2173, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_63 :
    m9aaa_07ba_odBoxOk 2
      ⟨2173, 2177, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_64 :
    m9aaa_07ba_odBoxOk 2
      ⟨2177, 2181, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_65 :
    m9aaa_07ba_odBoxOk 2
      ⟨2181, 2185, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_66 :
    m9aaa_07ba_odBoxOk 2
      ⟨2185, 2189, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_67 :
    m9aaa_07ba_odBoxOk 2
      ⟨2189, 2193, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_68 :
    m9aaa_07ba_odBoxOk 2
      ⟨2193, 2197, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_69 :
    m9aaa_07ba_odBoxOk 2
      ⟨2197, 2201, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_70 :
    m9aaa_07ba_odBoxOk 2
      ⟨2201, 2205, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_71 :
    m9aaa_07ba_odBoxOk 2
      ⟨2205, 2209, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_72 :
    m9aaa_07ba_odBoxOk 2
      ⟨2209, 2213, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_73 :
    m9aaa_07ba_odBoxOk 2
      ⟨2213, 2217, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_74 :
    m9aaa_07ba_odBoxOk 2
      ⟨2217, 2221, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_75 :
    m9aaa_07ba_odBoxOk 2
      ⟨2221, 2225, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_76 :
    m9aaa_07ba_odBoxOk 2
      ⟨2225, 2229, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_77 :
    m9aaa_07ba_odBoxOk 2
      ⟨2229, 2233, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_78 :
    m9aaa_07ba_odBoxOk 2
      ⟨2233, 2237, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_79 :
    m9aaa_07ba_odBoxOk 2
      ⟨2237, 2241, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_80 :
    m9aaa_07ba_odBoxOk 2
      ⟨2241, 2245, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_81 :
    m9aaa_07ba_odBoxOk 2
      ⟨2245, 2249, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_82 :
    m9aaa_07ba_odBoxOk 2
      ⟨2249, 2253, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_83 :
    m9aaa_07ba_odBoxOk 2
      ⟨2253, 2257, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_84 :
    m9aaa_07ba_odBoxOk 2
      ⟨2257, 2261, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_85 :
    m9aaa_07ba_odBoxOk 2
      ⟨2261, 2265, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_86 :
    m9aaa_07ba_odBoxOk 2
      ⟨2265, 2269, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_87 :
    m9aaa_07ba_odBoxOk 2
      ⟨2269, 2273, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_88 :
    m9aaa_07ba_odBoxOk 2
      ⟨2273, 2277, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_89 :
    m9aaa_07ba_odBoxOk 2
      ⟨2277, 2281, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_90 :
    m9aaa_07ba_odBoxOk 2
      ⟨2281, 2285, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_91 :
    m9aaa_07ba_odBoxOk 2
      ⟨2285, 2289, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_92 :
    m9aaa_07ba_odBoxOk 2
      ⟨2289, 2293, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_93 :
    m9aaa_07ba_odBoxOk 2
      ⟨2293, 2297, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_94 :
    m9aaa_07ba_odBoxOk 2
      ⟨2297, 2305, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_95 :
    m9aaa_07ba_odBoxOk 2
      ⟨2305, 2313, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_96 :
    m9aaa_07ba_odBoxOk 2
      ⟨2313, 2321, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_97 :
    m9aaa_07ba_odBoxOk 2
      ⟨2321, 2329, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_98 :
    m9aaa_07ba_odBoxOk 2
      ⟨2329, 2337, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_99 :
    m9aaa_07ba_odBoxOk 2
      ⟨2337, 2345, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_100 :
    m9aaa_07ba_odBoxOk 2
      ⟨2345, 2353, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_101 :
    m9aaa_07ba_odBoxOk 2
      ⟨2353, 2361, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_102 :
    m9aaa_07ba_odBoxOk 2
      ⟨2361, 2369, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_103 :
    m9aaa_07ba_odBoxOk 2
      ⟨2369, 2377, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_104 :
    m9aaa_07ba_odBoxOk 2
      ⟨2377, 2385, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_105 :
    m9aaa_07ba_odBoxOk 2
      ⟨2385, 2393, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_106 :
    m9aaa_07ba_odBoxOk 2
      ⟨2393, 2401, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_107 :
    m9aaa_07ba_odBoxOk 2
      ⟨2401, 2409, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_108 :
    m9aaa_07ba_odBoxOk 2
      ⟨2409, 2417, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_109 :
    m9aaa_07ba_odBoxOk 2
      ⟨2417, 2425, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_110 :
    m9aaa_07ba_odBoxOk 2
      ⟨2425, 2441, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_111 :
    m9aaa_07ba_odBoxOk 2
      ⟨2441, 2457, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_112 :
    m9aaa_07ba_odBoxOk 2
      ⟨2457, 2473, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_113 :
    m9aaa_07ba_odBoxOk 2
      ⟨2473, 2489, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_114 :
    m9aaa_07ba_odBoxOk 2
      ⟨2489, 2505, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_115 :
    m9aaa_07ba_odBoxOk 2
      ⟨2505, 2521, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_116 :
    m9aaa_07ba_odBoxOk 2
      ⟨2521, 2537, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_117 :
    m9aaa_07ba_odBoxOk 2
      ⟨2537, 2553, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_118 :
    m9aaa_07ba_odBoxOk 2
      ⟨2553, 2569, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_119 :
    m9aaa_07ba_odBoxOk 2
      ⟨2569, 2583, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od2_g0_120 :
    m9aaa_07ba_odBoxOk 2
      ⟨2583, 2597, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private def m9aaa_07ba_od2_g0_boxes_c0 : List OddFastBox :=
  [⟨1749, 1765, 512, 45, 11, 1, true⟩, ⟨1765, 1781, 512, 45, 11, 1, true⟩,
   ⟨1781, 1797, 512, 45, 12, 1, true⟩, ⟨1797, 1805, 512, 45, 11, 1, false⟩,
   ⟨1805, 1813, 512, 45, 12, 1, false⟩, ⟨1813, 1821, 512, 45, 12, 1, false⟩,
   ⟨1821, 1829, 512, 45, 12, 1, false⟩, ⟨1829, 1837, 512, 45, 13, 1, false⟩,
   ⟨1837, 1845, 512, 45, 13, 1, false⟩, ⟨1845, 1853, 512, 45, 13, 1, false⟩,
   ⟨1853, 1861, 512, 45, 13, 1, false⟩, ⟨1861, 1869, 512, 45, 14, 1, false⟩,
   ⟨1869, 1877, 512, 45, 14, 1, false⟩, ⟨1877, 1885, 512, 45, 15, 1, false⟩,
   ⟨1885, 1889, 512, 45, 13, 1, false⟩, ⟨1889, 1893, 512, 45, 13, 1, false⟩,
   ⟨1893, 1897, 512, 45, 13, 1, false⟩, ⟨1897, 1901, 512, 45, 13, 1, false⟩,
   ⟨1901, 1905, 512, 45, 14, 1, false⟩, ⟨1905, 1909, 512, 45, 14, 1, false⟩,
   ⟨1909, 1913, 512, 45, 14, 1, false⟩, ⟨1913, 1917, 512, 45, 14, 1, false⟩,
   ⟨1917, 1921, 512, 45, 14, 1, false⟩, ⟨1921, 1925, 512, 45, 14, 1, false⟩,
   ⟨1925, 1929, 512, 45, 14, 1, false⟩, ⟨1929, 1933, 512, 45, 14, 1, false⟩,
   ⟨1933, 1937, 512, 45, 14, 1, false⟩, ⟨1937, 1941, 512, 45, 14, 1, false⟩,
   ⟨1941, 1945, 512, 45, 14, 1, false⟩, ⟨1945, 1949, 512, 45, 13, 1, false⟩,
   ⟨1949, 1953, 512, 45, 13, 1, false⟩, ⟨1953, 1957, 512, 45, 13, 1, false⟩,
   ⟨1957, 1961, 512, 45, 13, 1, false⟩, ⟨1961, 1965, 512, 45, 13, 1, false⟩,
   ⟨1965, 1973, 512, 45, 16, 1, false⟩, ⟨1973, 1981, 512, 45, 15, 1, false⟩,
   ⟨1981, 1989, 512, 45, 15, 1, false⟩, ⟨1989, 1997, 512, 45, 14, 1, false⟩,
   ⟨1997, 2005, 512, 45, 14, 1, false⟩, ⟨2005, 2013, 512, 45, 14, 1, false⟩,
   ⟨2013, 2021, 512, 45, 14, 1, false⟩, ⟨2021, 2029, 512, 45, 14, 1, false⟩,
   ⟨2029, 2037, 512, 45, 14, 1, false⟩, ⟨2037, 2045, 512, 45, 14, 1, false⟩,
   ⟨2045, 2053, 512, 45, 13, 1, false⟩, ⟨2053, 2061, 512, 44, 13, 1, false⟩,
   ⟨2061, 2069, 512, 44, 14, 1, false⟩, ⟨2069, 2077, 512, 44, 14, 1, false⟩,
   ⟨2077, 2085, 512, 44, 14, 1, false⟩, ⟨2085, 2093, 512, 44, 14, 1, false⟩,
   ⟨2093, 2101, 512, 44, 14, 1, false⟩, ⟨2101, 2109, 512, 44, 14, 1, false⟩,
   ⟨2109, 2117, 512, 44, 14, 1, false⟩, ⟨2117, 2125, 512, 44, 14, 1, false⟩,
   ⟨2125, 2133, 512, 44, 15, 1, false⟩, ⟨2133, 2141, 512, 44, 15, 1, false⟩,
   ⟨2141, 2149, 512, 44, 16, 1, false⟩, ⟨2149, 2153, 512, 44, 13, 1, false⟩,
   ⟨2153, 2157, 512, 44, 13, 1, false⟩, ⟨2157, 2161, 512, 44, 13, 1, false⟩]
private def m9aaa_07ba_od2_g0_boxes_c1 : List OddFastBox :=
  [⟨2161, 2165, 512, 44, 13, 1, false⟩, ⟨2165, 2169, 512, 44, 13, 1, false⟩,
   ⟨2169, 2173, 512, 44, 14, 1, false⟩, ⟨2173, 2177, 512, 44, 14, 1, false⟩,
   ⟨2177, 2181, 512, 44, 14, 1, false⟩, ⟨2181, 2185, 512, 44, 14, 1, false⟩,
   ⟨2185, 2189, 512, 44, 14, 1, false⟩, ⟨2189, 2193, 512, 44, 14, 1, false⟩,
   ⟨2193, 2197, 512, 44, 14, 1, false⟩, ⟨2197, 2201, 512, 44, 15, 1, false⟩,
   ⟨2201, 2205, 512, 44, 15, 1, false⟩, ⟨2205, 2209, 512, 44, 15, 1, false⟩,
   ⟨2209, 2213, 512, 44, 15, 1, false⟩, ⟨2213, 2217, 512, 44, 15, 1, false⟩,
   ⟨2217, 2221, 512, 44, 15, 1, false⟩, ⟨2221, 2225, 512, 44, 15, 1, false⟩,
   ⟨2225, 2229, 512, 44, 15, 1, false⟩, ⟨2229, 2233, 512, 44, 15, 1, false⟩,
   ⟨2233, 2237, 512, 44, 15, 1, false⟩, ⟨2237, 2241, 512, 44, 15, 1, false⟩,
   ⟨2241, 2245, 512, 44, 15, 1, false⟩, ⟨2245, 2249, 512, 44, 15, 1, false⟩,
   ⟨2249, 2253, 512, 44, 15, 1, false⟩, ⟨2253, 2257, 512, 44, 15, 1, false⟩,
   ⟨2257, 2261, 512, 44, 15, 1, false⟩, ⟨2261, 2265, 512, 44, 14, 1, false⟩,
   ⟨2265, 2269, 512, 44, 14, 1, false⟩, ⟨2269, 2273, 512, 44, 14, 1, false⟩,
   ⟨2273, 2277, 512, 44, 14, 1, false⟩, ⟨2277, 2281, 512, 44, 13, 1, false⟩,
   ⟨2281, 2285, 512, 44, 13, 1, false⟩, ⟨2285, 2289, 512, 44, 13, 1, false⟩,
   ⟨2289, 2293, 512, 44, 13, 1, false⟩, ⟨2293, 2297, 512, 44, 13, 1, false⟩,
   ⟨2297, 2305, 512, 44, 16, 1, false⟩, ⟨2305, 2313, 512, 44, 14, 1, false⟩,
   ⟨2313, 2321, 512, 44, 14, 1, false⟩, ⟨2321, 2329, 512, 44, 13, 1, false⟩,
   ⟨2329, 2337, 512, 44, 13, 1, false⟩, ⟨2337, 2345, 512, 44, 13, 1, false⟩,
   ⟨2345, 2353, 512, 44, 13, 1, false⟩, ⟨2353, 2361, 512, 44, 12, 1, false⟩,
   ⟨2361, 2369, 512, 44, 12, 1, false⟩, ⟨2369, 2377, 512, 44, 12, 1, false⟩,
   ⟨2377, 2385, 512, 44, 12, 1, false⟩, ⟨2385, 2393, 512, 44, 11, 1, false⟩,
   ⟨2393, 2401, 512, 44, 11, 1, false⟩, ⟨2401, 2409, 512, 44, 11, 1, false⟩,
   ⟨2409, 2417, 512, 44, 11, 1, false⟩, ⟨2417, 2425, 512, 44, 11, 1, false⟩,
   ⟨2425, 2441, 512, 44, 14, 1, false⟩, ⟨2441, 2457, 512, 44, 13, 1, false⟩,
   ⟨2457, 2473, 512, 44, 12, 1, false⟩, ⟨2473, 2489, 512, 44, 12, 1, false⟩,
   ⟨2489, 2505, 512, 44, 11, 1, false⟩, ⟨2505, 2521, 512, 44, 11, 1, false⟩,
   ⟨2521, 2537, 512, 44, 11, 1, false⟩, ⟨2537, 2553, 512, 44, 11, 1, false⟩,
   ⟨2553, 2569, 512, 44, 11, 1, false⟩, ⟨2569, 2583, 512, 43, 11, 1, false⟩]
private def m9aaa_07ba_od2_g0_boxes_c2 : List OddFastBox :=
  [⟨2583, 2597, 512, 43, 10, 1, false⟩]
private def m9aaa_07ba_od2_g0_boxes : List OddFastBox :=
  m9aaa_07ba_od2_g0_boxes_c0 ++ m9aaa_07ba_od2_g0_boxes_c1 ++ m9aaa_07ba_od2_g0_boxes_c2
private theorem m9aaa_07ba_od2_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aaa_07ba_pPos m9aaa_07ba_pNeg m9aaa_07ba_pPosCol m9aaa_07ba_pNegCol
      16528 16544 43670 43695 32000 2 48 1 2597 512
      2161 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aaa_07ba_pPos m9aaa_07ba_pNeg m9aaa_07ba_pPosCol m9aaa_07ba_pNegCol
      16528 16544 43670 43695 32000 2 48 1 2597 512
      1749 512 (m9aaa_07ba_od2_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_59 <|
  hr
private theorem m9aaa_07ba_od2_g0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aaa_07ba_pPos m9aaa_07ba_pNeg m9aaa_07ba_pPosCol m9aaa_07ba_pNegCol
      16528 16544 43670 43695 32000 2 48 1 2597 512
      2583 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aaa_07ba_pPos m9aaa_07ba_pNeg m9aaa_07ba_pPosCol m9aaa_07ba_pNegCol
      16528 16544 43670 43695 32000 2 48 1 2597 512
      2161 512 (m9aaa_07ba_od2_g0_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_83 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_84 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_85 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_86 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_87 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_88 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_89 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_90 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_91 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_92 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_93 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_94 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_95 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_96 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_97 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_98 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_99 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_100 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_101 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_102 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_103 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_104 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_105 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_106 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_107 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_108 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_109 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_110 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_111 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_112 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_113 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_114 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_115 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_116 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_117 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_118 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_119 <|
  hr
private theorem m9aaa_07ba_od2_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aaa_07ba_pPos m9aaa_07ba_pNeg m9aaa_07ba_pPosCol m9aaa_07ba_pNegCol
      16528 16544 43670 43695 32000 2 48 1 2597 512
      2583 512 m9aaa_07ba_od2_g0_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od2_g0_120 <|
  checkOddSegFast_nil (by decide)
private theorem m9aaa_07ba_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aaa_07ba_pPos m9aaa_07ba_pNeg m9aaa_07ba_pPosCol m9aaa_07ba_pNegCol
      16528 16544 43670 43695 32000 2 48 1 2597 512
      1749 512 m9aaa_07ba_od2_g0_boxes = true :=
  m9aaa_07ba_od2_g0_ok_s0 <|
  m9aaa_07ba_od2_g0_ok_s1 <|
  m9aaa_07ba_od2_g0_ok_last

private theorem m9aaa_07ba_od2_g0 :
    OnRect 16528 16544 43670 43695 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aaa_07ba_alpha 48 1 2
        1749 512 2597 512) :=
  m9aaa_07ba_gOddSeg 2 1749 512 (by decide) 2597 512 (by decide)
    m9aaa_07ba_od2_g0_boxes rfl m9aaa_07ba_od2_g0_ok

private theorem m9aaa_07ba_od3_g0_0 :
    m9aaa_07ba_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_1 :
    m9aaa_07ba_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_2 :
    m9aaa_07ba_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_3 :
    m9aaa_07ba_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_4 :
    m9aaa_07ba_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_5 :
    m9aaa_07ba_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_6 :
    m9aaa_07ba_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_7 :
    m9aaa_07ba_odBoxOk 3
      ⟨135, 136, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_8 :
    m9aaa_07ba_odBoxOk 3
      ⟨136, 137, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_9 :
    m9aaa_07ba_odBoxOk 3
      ⟨137, 138, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_10 :
    m9aaa_07ba_odBoxOk 3
      ⟨276, 277, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_11 :
    m9aaa_07ba_odBoxOk 3
      ⟨277, 278, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_12 :
    m9aaa_07ba_odBoxOk 3
      ⟨278, 279, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_13 :
    m9aaa_07ba_odBoxOk 3
      ⟨279, 280, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_14 :
    m9aaa_07ba_odBoxOk 3
      ⟨280, 281, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_15 :
    m9aaa_07ba_odBoxOk 3
      ⟨281, 282, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_16 :
    m9aaa_07ba_odBoxOk 3
      ⟨282, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_17 :
    m9aaa_07ba_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_18 :
    m9aaa_07ba_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_19 :
    m9aaa_07ba_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_20 :
    m9aaa_07ba_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_21 :
    m9aaa_07ba_odBoxOk 3
      ⟨287, 288, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_22 :
    m9aaa_07ba_odBoxOk 3
      ⟨288, 289, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_23 :
    m9aaa_07ba_odBoxOk 3
      ⟨289, 290, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_24 :
    m9aaa_07ba_odBoxOk 3
      ⟨290, 291, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_25 :
    m9aaa_07ba_odBoxOk 3
      ⟨291, 292, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_26 :
    m9aaa_07ba_odBoxOk 3
      ⟨292, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_27 :
    m9aaa_07ba_odBoxOk 3
      ⟨293, 294, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_28 :
    m9aaa_07ba_odBoxOk 3
      ⟨294, 295, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_29 :
    m9aaa_07ba_odBoxOk 3
      ⟨295, 296, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_30 :
    m9aaa_07ba_odBoxOk 3
      ⟨296, 297, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_31 :
    m9aaa_07ba_odBoxOk 3
      ⟨297, 298, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_32 :
    m9aaa_07ba_odBoxOk 3
      ⟨298, 299, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_33 :
    m9aaa_07ba_odBoxOk 3
      ⟨299, 300, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_34 :
    m9aaa_07ba_odBoxOk 3
      ⟨300, 301, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_35 :
    m9aaa_07ba_odBoxOk 3
      ⟨301, 302, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_36 :
    m9aaa_07ba_odBoxOk 3
      ⟨302, 303, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_37 :
    m9aaa_07ba_odBoxOk 3
      ⟨303, 304, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_38 :
    m9aaa_07ba_odBoxOk 3
      ⟨304, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_39 :
    m9aaa_07ba_odBoxOk 3
      ⟨305, 306, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_40 :
    m9aaa_07ba_odBoxOk 3
      ⟨306, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_41 :
    m9aaa_07ba_odBoxOk 3
      ⟨307, 308, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_42 :
    m9aaa_07ba_odBoxOk 3
      ⟨308, 309, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_43 :
    m9aaa_07ba_odBoxOk 3
      ⟨309, 310, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_44 :
    m9aaa_07ba_odBoxOk 3
      ⟨310, 311, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_45 :
    m9aaa_07ba_odBoxOk 3
      ⟨311, 312, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_46 :
    m9aaa_07ba_odBoxOk 3
      ⟨312, 313, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_47 :
    m9aaa_07ba_odBoxOk 3
      ⟨313, 314, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_48 :
    m9aaa_07ba_odBoxOk 3
      ⟨314, 315, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_49 :
    m9aaa_07ba_odBoxOk 3
      ⟨315, 316, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_50 :
    m9aaa_07ba_odBoxOk 3
      ⟨316, 317, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_51 :
    m9aaa_07ba_odBoxOk 3
      ⟨317, 318, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_52 :
    m9aaa_07ba_odBoxOk 3
      ⟨318, 319, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_53 :
    m9aaa_07ba_odBoxOk 3
      ⟨319, 320, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_54 :
    m9aaa_07ba_odBoxOk 3
      ⟨320, 321, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_55 :
    m9aaa_07ba_odBoxOk 3
      ⟨321, 322, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_56 :
    m9aaa_07ba_odBoxOk 3
      ⟨322, 323, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_57 :
    m9aaa_07ba_odBoxOk 3
      ⟨323, 324, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_58 :
    m9aaa_07ba_odBoxOk 3
      ⟨324, 325, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_59 :
    m9aaa_07ba_odBoxOk 3
      ⟨325, 326, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_60 :
    m9aaa_07ba_odBoxOk 3
      ⟨326, 327, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_61 :
    m9aaa_07ba_odBoxOk 3
      ⟨327, 328, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_62 :
    m9aaa_07ba_odBoxOk 3
      ⟨328, 329, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_63 :
    m9aaa_07ba_odBoxOk 3
      ⟨329, 330, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_64 :
    m9aaa_07ba_odBoxOk 3
      ⟨165, 166, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_65 :
    m9aaa_07ba_odBoxOk 3
      ⟨166, 167, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_66 :
    m9aaa_07ba_odBoxOk 3
      ⟨167, 168, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_67 :
    m9aaa_07ba_odBoxOk 3
      ⟨168, 169, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_68 :
    m9aaa_07ba_odBoxOk 3
      ⟨169, 170, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_69 :
    m9aaa_07ba_odBoxOk 3
      ⟨170, 171, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od3_g0_70 :
    m9aaa_07ba_odBoxOk 3
      ⟨342, 345, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private def m9aaa_07ba_od3_g0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 12, 1, true⟩, ⟨129, 130, 32, 44, 12, 1, true⟩,
   ⟨130, 131, 32, 44, 12, 1, true⟩, ⟨131, 132, 32, 44, 12, 1, true⟩,
   ⟨132, 133, 32, 44, 13, 1, true⟩, ⟨133, 134, 32, 44, 13, 1, true⟩,
   ⟨134, 135, 32, 44, 13, 1, true⟩, ⟨135, 136, 32, 44, 14, 1, true⟩,
   ⟨136, 137, 32, 44, 14, 1, true⟩, ⟨137, 138, 32, 44, 15, 1, true⟩,
   ⟨276, 277, 64, 44, 12, 1, true⟩, ⟨277, 278, 64, 44, 12, 1, true⟩,
   ⟨278, 279, 64, 44, 13, 1, true⟩, ⟨279, 280, 64, 44, 13, 1, true⟩,
   ⟨280, 281, 64, 44, 13, 1, true⟩, ⟨281, 282, 64, 44, 13, 1, true⟩,
   ⟨282, 283, 64, 44, 13, 1, true⟩, ⟨283, 284, 64, 44, 13, 1, true⟩,
   ⟨284, 285, 64, 44, 13, 1, true⟩, ⟨285, 286, 64, 44, 13, 1, true⟩,
   ⟨286, 287, 64, 44, 13, 1, true⟩, ⟨287, 288, 64, 44, 13, 1, true⟩,
   ⟨288, 289, 64, 44, 14, 1, false⟩, ⟨289, 290, 64, 44, 14, 1, false⟩,
   ⟨290, 291, 64, 44, 13, 1, false⟩, ⟨291, 292, 64, 44, 13, 1, false⟩,
   ⟨292, 293, 64, 44, 13, 1, false⟩, ⟨293, 294, 64, 44, 13, 1, false⟩,
   ⟨294, 295, 64, 44, 13, 1, false⟩, ⟨295, 296, 64, 44, 13, 1, false⟩,
   ⟨296, 297, 64, 44, 13, 1, false⟩, ⟨297, 298, 64, 44, 13, 1, false⟩,
   ⟨298, 299, 64, 44, 13, 1, false⟩, ⟨299, 300, 64, 44, 13, 1, false⟩,
   ⟨300, 301, 64, 44, 13, 1, false⟩, ⟨301, 302, 64, 44, 13, 1, false⟩,
   ⟨302, 303, 64, 44, 13, 1, false⟩, ⟨303, 304, 64, 44, 12, 1, false⟩,
   ⟨304, 305, 64, 44, 12, 1, false⟩, ⟨305, 306, 64, 44, 12, 1, false⟩,
   ⟨306, 307, 64, 44, 12, 1, false⟩, ⟨307, 308, 64, 44, 13, 1, false⟩,
   ⟨308, 309, 64, 44, 13, 1, false⟩, ⟨309, 310, 64, 44, 13, 1, false⟩,
   ⟨310, 311, 64, 44, 13, 1, false⟩, ⟨311, 312, 64, 44, 13, 1, false⟩,
   ⟨312, 313, 64, 44, 13, 1, false⟩, ⟨313, 314, 64, 44, 13, 1, false⟩,
   ⟨314, 315, 64, 44, 13, 1, false⟩, ⟨315, 316, 64, 44, 13, 1, false⟩,
   ⟨316, 317, 64, 44, 13, 1, false⟩, ⟨317, 318, 64, 44, 13, 1, false⟩,
   ⟨318, 319, 64, 44, 13, 1, false⟩, ⟨319, 320, 64, 44, 13, 1, false⟩,
   ⟨320, 321, 64, 43, 13, 1, false⟩, ⟨321, 322, 64, 43, 13, 1, false⟩,
   ⟨322, 323, 64, 43, 13, 1, false⟩, ⟨323, 324, 64, 43, 13, 1, false⟩,
   ⟨324, 325, 64, 43, 12, 1, false⟩, ⟨325, 326, 64, 43, 12, 1, false⟩,
   ⟨326, 327, 64, 43, 12, 1, false⟩, ⟨327, 328, 64, 43, 12, 1, false⟩,
   ⟨328, 329, 64, 43, 12, 1, false⟩, ⟨329, 330, 64, 43, 12, 1, false⟩,
   ⟨165, 166, 32, 43, 14, 1, false⟩, ⟨166, 167, 32, 43, 13, 1, false⟩,
   ⟨167, 168, 32, 43, 12, 1, false⟩, ⟨168, 169, 32, 43, 12, 1, false⟩,
   ⟨169, 170, 32, 43, 11, 1, false⟩, ⟨170, 171, 32, 43, 11, 1, false⟩,
   ⟨342, 345, 64, 43, 12, 1, false⟩]
private theorem m9aaa_07ba_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aaa_07ba_pPos m9aaa_07ba_pNeg m9aaa_07ba_pPosCol m9aaa_07ba_pNegCol
      16528 16544 43670 43695 32000 3 48 1 345 64 128 32 m9aaa_07ba_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od3_g0_70 <|
  checkOddSegFast_nil (by decide)

private theorem m9aaa_07ba_od3_g0 :
    OnRect 16528 16544 43670 43695 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aaa_07ba_alpha 48 1 3
        128 32 345 64) :=
  m9aaa_07ba_gOddSeg 3 128 32 (by decide) 345 64 (by decide)
    m9aaa_07ba_od3_g0_boxes rfl m9aaa_07ba_od3_g0_ok

private theorem m9aaa_07ba_od4_g0_0 :
    m9aaa_07ba_odBoxOk 4
      ⟨6128, 6145, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od4_g0_1 :
    m9aaa_07ba_odBoxOk 4
      ⟨6145, 6162, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od4_g0_2 :
    m9aaa_07ba_odBoxOk 4
      ⟨6162, 6179, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od4_g0_3 :
    m9aaa_07ba_odBoxOk 4
      ⟨6179, 6196, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od4_g0_4 :
    m9aaa_07ba_odBoxOk 4
      ⟨6196, 6213, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od4_g0_5 :
    m9aaa_07ba_odBoxOk 4
      ⟨12426, 12443, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od4_g0_6 :
    m9aaa_07ba_odBoxOk 4
      ⟨12443, 12460, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od4_g0_7 :
    m9aaa_07ba_odBoxOk 4
      ⟨12460, 12477, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od4_g0_8 :
    m9aaa_07ba_odBoxOk 4
      ⟨12477, 12494, 2048, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od4_g0_9 :
    m9aaa_07ba_odBoxOk 4
      ⟨12494, 12511, 2048, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od4_g0_10 :
    m9aaa_07ba_odBoxOk 4
      ⟨12511, 12528, 2048, 42, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od4_g0_11 :
    m9aaa_07ba_odBoxOk 4
      ⟨12528, 12545, 2048, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od4_g0_12 :
    m9aaa_07ba_odBoxOk 4
      ⟨12545, 12562, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od4_g0_13 :
    m9aaa_07ba_odBoxOk 4
      ⟨12562, 12579, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od4_g0_14 :
    m9aaa_07ba_odBoxOk 4
      ⟨12579, 12596, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od4_g0_15 :
    m9aaa_07ba_odBoxOk 4
      ⟨6298, 6315, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od4_g0_16 :
    m9aaa_07ba_odBoxOk 4
      ⟨6315, 6332, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od4_g0_17 :
    m9aaa_07ba_odBoxOk 4
      ⟨6332, 6349, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od4_g0_18 :
    m9aaa_07ba_odBoxOk 4
      ⟨6349, 6366, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od4_g0_19 :
    m9aaa_07ba_odBoxOk 4
      ⟨6366, 6383, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od4_g0_20 :
    m9aaa_07ba_odBoxOk 4
      ⟨6383, 6400, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private def m9aaa_07ba_od4_g0_boxes : List OddFastBox :=
  [⟨6128, 6145, 1024, 43, 11, 1, false⟩, ⟨6145, 6162, 1024, 42, 11, 1, false⟩,
   ⟨6162, 6179, 1024, 42, 11, 1, false⟩, ⟨6179, 6196, 1024, 42, 12, 1, false⟩,
   ⟨6196, 6213, 1024, 42, 13, 1, false⟩, ⟨12426, 12443, 2048, 42, 12, 1, false⟩,
   ⟨12443, 12460, 2048, 42, 13, 1, false⟩, ⟨12460, 12477, 2048, 42, 13, 1, false⟩,
   ⟨12477, 12494, 2048, 42, 14, 1, false⟩, ⟨12494, 12511, 2048, 42, 15, 1, false⟩,
   ⟨12511, 12528, 2048, 42, 17, 1, false⟩, ⟨12528, 12545, 2048, 42, 15, 1, false⟩,
   ⟨12545, 12562, 2048, 42, 13, 1, false⟩, ⟨12562, 12579, 2048, 42, 13, 1, false⟩,
   ⟨12579, 12596, 2048, 42, 12, 1, false⟩, ⟨6298, 6315, 1024, 42, 15, 1, false⟩,
   ⟨6315, 6332, 1024, 42, 12, 1, false⟩, ⟨6332, 6349, 1024, 42, 11, 1, false⟩,
   ⟨6349, 6366, 1024, 42, 11, 1, false⟩, ⟨6366, 6383, 1024, 42, 11, 1, false⟩,
   ⟨6383, 6400, 1024, 42, 10, 1, false⟩]
private theorem m9aaa_07ba_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aaa_07ba_pPos m9aaa_07ba_pNeg m9aaa_07ba_pPosCol m9aaa_07ba_pNegCol
      16528 16544 43670 43695 32000 4 48 1 6400 1024 6128 1024 m9aaa_07ba_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od4_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od4_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od4_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od4_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od4_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od4_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od4_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od4_g0_20 <|
  checkOddSegFast_nil (by decide)

private theorem m9aaa_07ba_od4_g0 :
    OnRect 16528 16544 43670 43695 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aaa_07ba_alpha 48 1 4
        6128 1024 6400 1024) :=
  m9aaa_07ba_gOddSeg 4 6128 1024 (by decide) 6400 1024 (by decide)
    m9aaa_07ba_od4_g0_boxes rfl m9aaa_07ba_od4_g0_ok

private theorem m9aaa_07ba_od5_g0_0 :
    m9aaa_07ba_odBoxOk 5
      ⟨6421, 6449, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g0_1 :
    m9aaa_07ba_odBoxOk 5
      ⟨6449, 6477, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g0_2 :
    m9aaa_07ba_odBoxOk 5
      ⟨6477, 6505, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g0_3 :
    m9aaa_07ba_odBoxOk 5
      ⟨6505, 6519, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g0_4 :
    m9aaa_07ba_odBoxOk 5
      ⟨6519, 6533, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g0_5 :
    m9aaa_07ba_odBoxOk 5
      ⟨6533, 6547, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g0_6 :
    m9aaa_07ba_odBoxOk 5
      ⟨6547, 6561, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g0_7 :
    m9aaa_07ba_odBoxOk 5
      ⟨6561, 6575, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g0_8 :
    m9aaa_07ba_odBoxOk 5
      ⟨6575, 6603, 1024, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g0_9 :
    m9aaa_07ba_odBoxOk 5
      ⟨6603, 6631, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g0_10 :
    m9aaa_07ba_odBoxOk 5
      ⟨6631, 6659, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g0_11 :
    m9aaa_07ba_odBoxOk 5
      ⟨6659, 6687, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g0_12 :
    m9aaa_07ba_odBoxOk 5
      ⟨6687, 6715, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g0_13 :
    m9aaa_07ba_odBoxOk 5
      ⟨6715, 6743, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g0_14 :
    m9aaa_07ba_odBoxOk 5
      ⟨6743, 6771, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g0_15 :
    m9aaa_07ba_odBoxOk 5
      ⟨6771, 6799, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g0_16 :
    m9aaa_07ba_odBoxOk 5
      ⟨6799, 6827, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g0_17 :
    m9aaa_07ba_odBoxOk 5
      ⟨6827, 6848, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g0_18 :
    m9aaa_07ba_odBoxOk 5
      ⟨6848, 6869, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private def m9aaa_07ba_od5_g0_boxes : List OddFastBox :=
  [⟨6421, 6449, 1024, 42, 12, 1, true⟩, ⟨6449, 6477, 1024, 42, 13, 1, true⟩,
   ⟨6477, 6505, 1024, 42, 14, 1, true⟩, ⟨6505, 6519, 1024, 42, 12, 1, true⟩,
   ⟨6519, 6533, 1024, 42, 12, 1, true⟩, ⟨6533, 6547, 1024, 42, 12, 1, true⟩,
   ⟨6547, 6561, 1024, 42, 12, 1, true⟩, ⟨6561, 6575, 1024, 42, 12, 1, true⟩,
   ⟨6575, 6603, 1024, 42, 15, 1, true⟩, ⟨6603, 6631, 1024, 42, 13, 1, true⟩,
   ⟨6631, 6659, 1024, 42, 12, 1, true⟩, ⟨6659, 6687, 1024, 42, 14, 1, false⟩,
   ⟨6687, 6715, 1024, 42, 13, 1, false⟩, ⟨6715, 6743, 1024, 42, 12, 1, false⟩,
   ⟨6743, 6771, 1024, 42, 12, 1, false⟩, ⟨6771, 6799, 1024, 42, 12, 1, false⟩,
   ⟨6799, 6827, 1024, 42, 11, 1, false⟩, ⟨6827, 6848, 1024, 42, 11, 1, false⟩,
   ⟨6848, 6869, 1024, 42, 10, 1, false⟩]
private theorem m9aaa_07ba_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aaa_07ba_pPos m9aaa_07ba_pNeg m9aaa_07ba_pPosCol m9aaa_07ba_pNegCol
      16528 16544 43670 43695 32000 5 48 1 6869 1024 6421 1024 m9aaa_07ba_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g0_18 <|
  checkOddSegFast_nil (by decide)

private theorem m9aaa_07ba_od5_g0 :
    OnRect 16528 16544 43670 43695 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aaa_07ba_alpha 48 1 5
        6421 1024 6869 1024) :=
  m9aaa_07ba_gOddSeg 5 6421 1024 (by decide) 6869 1024 (by decide)
    m9aaa_07ba_od5_g0_boxes rfl m9aaa_07ba_od5_g0_ok

private theorem m9aaa_07ba_od5_g1_0 :
    m9aaa_07ba_odBoxOk 5
      ⟨6909, 6946, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g1_1 :
    m9aaa_07ba_odBoxOk 5
      ⟨6946, 6983, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g1_2 :
    m9aaa_07ba_odBoxOk 5
      ⟨6983, 7020, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g1_3 :
    m9aaa_07ba_odBoxOk 5
      ⟨14040, 14077, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g1_4 :
    m9aaa_07ba_odBoxOk 5
      ⟨14077, 14114, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g1_5 :
    m9aaa_07ba_odBoxOk 5
      ⟨14114, 14151, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g1_6 :
    m9aaa_07ba_odBoxOk 5
      ⟨14151, 14188, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g1_7 :
    m9aaa_07ba_odBoxOk 5
      ⟨14188, 14225, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g1_8 :
    m9aaa_07ba_odBoxOk 5
      ⟨14225, 14262, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g1_9 :
    m9aaa_07ba_odBoxOk 5
      ⟨14262, 14299, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g1_10 :
    m9aaa_07ba_odBoxOk 5
      ⟨14299, 14336, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g1_11 :
    m9aaa_07ba_odBoxOk 5
      ⟨14336, 14373, 2048, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g1_12 :
    m9aaa_07ba_odBoxOk 5
      ⟨14373, 14410, 2048, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g1_13 :
    m9aaa_07ba_odBoxOk 5
      ⟨14410, 14447, 2048, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g1_14 :
    m9aaa_07ba_odBoxOk 5
      ⟨14447, 14484, 2048, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g1_15 :
    m9aaa_07ba_odBoxOk 5
      ⟨14484, 14521, 2048, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g1_16 :
    m9aaa_07ba_odBoxOk 5
      ⟨29042, 29079, 4096, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g1_17 :
    m9aaa_07ba_odBoxOk 5
      ⟨29079, 29116, 4096, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g1_18 :
    m9aaa_07ba_odBoxOk 5
      ⟨29116, 29153, 4096, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g1_19 :
    m9aaa_07ba_odBoxOk 5
      ⟨29153, 29190, 4096, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g1_20 :
    m9aaa_07ba_odBoxOk 5
      ⟨29190, 29227, 4096, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g1_21 :
    m9aaa_07ba_odBoxOk 5
      ⟨29227, 29264, 4096, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g1_22 :
    m9aaa_07ba_odBoxOk 5
      ⟨29264, 29301, 4096, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g1_23 :
    m9aaa_07ba_odBoxOk 5
      ⟨29301, 29338, 4096, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g1_24 :
    m9aaa_07ba_odBoxOk 5
      ⟨29338, 29375, 4096, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g1_25 :
    m9aaa_07ba_odBoxOk 5
      ⟨29375, 29449, 4096, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g1_26 :
    m9aaa_07ba_odBoxOk 5
      ⟨29449, 29523, 4096, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g1_27 :
    m9aaa_07ba_odBoxOk 5
      ⟨29523, 29597, 4096, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g1_28 :
    m9aaa_07ba_odBoxOk 5
      ⟨29597, 29671, 4096, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g1_29 :
    m9aaa_07ba_odBoxOk 5
      ⟨29671, 29745, 4096, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g1_30 :
    m9aaa_07ba_odBoxOk 5
      ⟨29745, 29819, 4096, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g1_31 :
    m9aaa_07ba_odBoxOk 5
      ⟨29819, 29893, 4096, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od5_g1_32 :
    m9aaa_07ba_odBoxOk 5
      ⟨29893, 30004, 4096, 41, 11, 1, false⟩ = true := by
  decide +kernel
private def m9aaa_07ba_od5_g1_boxes : List OddFastBox :=
  [⟨6909, 6946, 1024, 42, 12, 1, false⟩, ⟨6946, 6983, 1024, 42, 13, 1, false⟩,
   ⟨6983, 7020, 1024, 42, 13, 1, false⟩, ⟨14040, 14077, 2048, 42, 11, 1, false⟩,
   ⟨14077, 14114, 2048, 42, 11, 1, false⟩, ⟨14114, 14151, 2048, 42, 11, 1, false⟩,
   ⟨14151, 14188, 2048, 42, 11, 1, false⟩, ⟨14188, 14225, 2048, 42, 11, 1, false⟩,
   ⟨14225, 14262, 2048, 42, 11, 1, false⟩, ⟨14262, 14299, 2048, 42, 12, 1, false⟩,
   ⟨14299, 14336, 2048, 42, 12, 1, false⟩, ⟨14336, 14373, 2048, 41, 12, 1, false⟩,
   ⟨14373, 14410, 2048, 41, 12, 1, false⟩, ⟨14410, 14447, 2048, 41, 12, 1, false⟩,
   ⟨14447, 14484, 2048, 41, 13, 1, false⟩, ⟨14484, 14521, 2048, 41, 15, 1, false⟩,
   ⟨29042, 29079, 4096, 41, 12, 1, false⟩, ⟨29079, 29116, 4096, 41, 12, 1, false⟩,
   ⟨29116, 29153, 4096, 41, 12, 1, false⟩, ⟨29153, 29190, 4096, 41, 12, 1, false⟩,
   ⟨29190, 29227, 4096, 41, 12, 1, false⟩, ⟨29227, 29264, 4096, 41, 12, 1, false⟩,
   ⟨29264, 29301, 4096, 41, 12, 1, false⟩, ⟨29301, 29338, 4096, 41, 12, 1, false⟩,
   ⟨29338, 29375, 4096, 41, 12, 1, false⟩, ⟨29375, 29449, 4096, 41, 15, 1, false⟩,
   ⟨29449, 29523, 4096, 41, 13, 1, false⟩, ⟨29523, 29597, 4096, 41, 12, 1, false⟩,
   ⟨29597, 29671, 4096, 41, 12, 1, false⟩, ⟨29671, 29745, 4096, 41, 12, 1, false⟩,
   ⟨29745, 29819, 4096, 41, 11, 1, false⟩, ⟨29819, 29893, 4096, 41, 11, 1, false⟩,
   ⟨29893, 30004, 4096, 41, 11, 1, false⟩]
private theorem m9aaa_07ba_od5_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aaa_07ba_pPos m9aaa_07ba_pNeg m9aaa_07ba_pPosCol m9aaa_07ba_pNegCol
      16528 16544 43670 43695 32000 5 48 1 30004 4096 6909 1024 m9aaa_07ba_od5_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g1_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g1_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g1_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g1_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g1_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od5_g1_32 <|
  checkOddSegFast_nil (by decide)

private theorem m9aaa_07ba_od5_g1 :
    OnRect 16528 16544 43670 43695 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aaa_07ba_alpha 48 1 5
        6909 1024 30004 4096) :=
  m9aaa_07ba_gOddSeg 5 6909 1024 (by decide) 30004 4096 (by decide)
    m9aaa_07ba_od5_g1_boxes rfl m9aaa_07ba_od5_g1_ok

private theorem m9aaa_07ba_od6_g0_0 :
    m9aaa_07ba_odBoxOk 6
      ⟨7713, 7726, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od6_g0_1 :
    m9aaa_07ba_odBoxOk 6
      ⟨7726, 7739, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od6_g0_2 :
    m9aaa_07ba_odBoxOk 6
      ⟨7739, 7752, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od6_g0_3 :
    m9aaa_07ba_odBoxOk 6
      ⟨7752, 7765, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od6_g0_4 :
    m9aaa_07ba_odBoxOk 6
      ⟨7765, 7778, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od6_g0_5 :
    m9aaa_07ba_odBoxOk 6
      ⟨15556, 15569, 2048, 47, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od6_g0_6 :
    m9aaa_07ba_odBoxOk 6
      ⟨15569, 15582, 2048, 47, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od6_g0_7 :
    m9aaa_07ba_odBoxOk 6
      ⟨15582, 15595, 2048, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od6_g0_8 :
    m9aaa_07ba_odBoxOk 6
      ⟨15595, 15608, 2048, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od6_g0_9 :
    m9aaa_07ba_odBoxOk 6
      ⟨15608, 15621, 2048, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od6_g0_10 :
    m9aaa_07ba_odBoxOk 6
      ⟨15621, 15634, 2048, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od6_g0_11 :
    m9aaa_07ba_odBoxOk 6
      ⟨15634, 15647, 2048, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od6_g0_12 :
    m9aaa_07ba_odBoxOk 6
      ⟨15647, 15660, 2048, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od6_g0_13 :
    m9aaa_07ba_odBoxOk 6
      ⟨15660, 15673, 2048, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od6_g0_14 :
    m9aaa_07ba_odBoxOk 6
      ⟨15673, 15686, 2048, 47, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od6_g0_15 :
    m9aaa_07ba_odBoxOk 6
      ⟨7843, 7856, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od6_g0_16 :
    m9aaa_07ba_odBoxOk 6
      ⟨7856, 7869, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od6_g0_17 :
    m9aaa_07ba_odBoxOk 6
      ⟨7869, 7882, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od6_g0_18 :
    m9aaa_07ba_odBoxOk 6
      ⟨7882, 7895, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od6_g0_19 :
    m9aaa_07ba_odBoxOk 6
      ⟨7895, 7908, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od6_g0_20 :
    m9aaa_07ba_odBoxOk 6
      ⟨7908, 7921, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private def m9aaa_07ba_od6_g0_boxes : List OddFastBox :=
  [⟨7713, 7726, 1024, 41, 11, 1, false⟩, ⟨7726, 7739, 1024, 41, 11, 1, false⟩,
   ⟨7739, 7752, 1024, 41, 11, 1, false⟩, ⟨7752, 7765, 1024, 41, 12, 1, false⟩,
   ⟨7765, 7778, 1024, 41, 13, 1, false⟩, ⟨15556, 15569, 2048, 47, 12, 1, false⟩,
   ⟨15569, 15582, 2048, 47, 12, 1, false⟩, ⟨15582, 15595, 2048, 47, 13, 1, false⟩,
   ⟨15595, 15608, 2048, 47, 13, 1, false⟩, ⟨15608, 15621, 2048, 47, 13, 1, false⟩,
   ⟨15621, 15634, 2048, 47, 13, 1, false⟩, ⟨15634, 15647, 2048, 47, 13, 1, false⟩,
   ⟨15647, 15660, 2048, 47, 13, 1, false⟩, ⟨15660, 15673, 2048, 47, 13, 1, false⟩,
   ⟨15673, 15686, 2048, 47, 12, 1, false⟩, ⟨7843, 7856, 1024, 41, 13, 1, false⟩,
   ⟨7856, 7869, 1024, 41, 13, 1, false⟩, ⟨7869, 7882, 1024, 41, 11, 1, false⟩,
   ⟨7882, 7895, 1024, 41, 11, 1, false⟩, ⟨7895, 7908, 1024, 41, 11, 1, false⟩,
   ⟨7908, 7921, 1024, 41, 11, 1, false⟩]
private theorem m9aaa_07ba_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aaa_07ba_pPos m9aaa_07ba_pNeg m9aaa_07ba_pPosCol m9aaa_07ba_pNegCol
      16528 16544 43670 43695 32000 6 48 1 7921 1024 7713 1024 m9aaa_07ba_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od6_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od6_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od6_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od6_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od6_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od6_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od6_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od6_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od6_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od6_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od6_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od6_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od6_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od6_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od6_g0_20 <|
  checkOddSegFast_nil (by decide)

private theorem m9aaa_07ba_od6_g0 :
    OnRect 16528 16544 43670 43695 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aaa_07ba_alpha 48 1 6
        7713 1024 7921 1024) :=
  m9aaa_07ba_gOddSeg 6 7713 1024 (by decide) 7921 1024 (by decide)
    m9aaa_07ba_od6_g0_boxes rfl m9aaa_07ba_od6_g0_ok

private theorem m9aaa_07ba_od7_g0_0 :
    m9aaa_07ba_odBoxOk 7
      ⟨8895, 8921, 1024, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od7_g0_1 :
    m9aaa_07ba_odBoxOk 7
      ⟨8921, 8934, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od7_g0_2 :
    m9aaa_07ba_odBoxOk 7
      ⟨8934, 8947, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od7_g0_3 :
    m9aaa_07ba_odBoxOk 7
      ⟨8947, 8960, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od7_g0_4 :
    m9aaa_07ba_odBoxOk 7
      ⟨8960, 8973, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od7_g0_5 :
    m9aaa_07ba_odBoxOk 7
      ⟨8973, 8986, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od7_g0_6 :
    m9aaa_07ba_odBoxOk 7
      ⟨8986, 8999, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od7_g0_7 :
    m9aaa_07ba_odBoxOk 7
      ⟨8999, 9012, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od7_g0_8 :
    m9aaa_07ba_odBoxOk 7
      ⟨9012, 9025, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od7_g0_9 :
    m9aaa_07ba_odBoxOk 7
      ⟨9025, 9038, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od7_g0_10 :
    m9aaa_07ba_odBoxOk 7
      ⟨9038, 9051, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od7_g0_11 :
    m9aaa_07ba_odBoxOk 7
      ⟨9051, 9064, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od7_g0_12 :
    m9aaa_07ba_odBoxOk 7
      ⟨4532, 4545, 512, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od7_g0_13 :
    m9aaa_07ba_odBoxOk 7
      ⟨9090, 9103, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private def m9aaa_07ba_od7_g0_boxes : List OddFastBox :=
  [⟨8895, 8921, 1024, 40, 13, 1, false⟩, ⟨8921, 8934, 1024, 40, 11, 1, false⟩,
   ⟨8934, 8947, 1024, 40, 11, 1, false⟩, ⟨8947, 8960, 1024, 40, 12, 1, false⟩,
   ⟨8960, 8973, 1024, 40, 12, 1, false⟩, ⟨8973, 8986, 1024, 40, 12, 1, false⟩,
   ⟨8986, 8999, 1024, 40, 12, 1, false⟩, ⟨8999, 9012, 1024, 40, 12, 1, false⟩,
   ⟨9012, 9025, 1024, 40, 12, 1, false⟩, ⟨9025, 9038, 1024, 40, 12, 1, false⟩,
   ⟨9038, 9051, 1024, 40, 12, 1, false⟩, ⟨9051, 9064, 1024, 40, 11, 1, false⟩,
   ⟨4532, 4545, 512, 40, 14, 1, false⟩, ⟨9090, 9103, 1024, 40, 10, 1, false⟩]
private theorem m9aaa_07ba_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aaa_07ba_pPos m9aaa_07ba_pNeg m9aaa_07ba_pPosCol m9aaa_07ba_pNegCol
      16528 16544 43670 43695 32000 7 48 1 9103 1024 8895 1024 m9aaa_07ba_od7_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od7_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od7_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od7_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od7_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od7_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od7_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od7_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od7_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od7_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od7_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od7_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od7_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od7_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od7_g0_13 <|
  checkOddSegFast_nil (by decide)

private theorem m9aaa_07ba_od7_g0 :
    OnRect 16528 16544 43670 43695 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aaa_07ba_alpha 48 1 7
        8895 1024 9103 1024) :=
  m9aaa_07ba_gOddSeg 7 8895 1024 (by decide) 9103 1024 (by decide)
    m9aaa_07ba_od7_g0_boxes rfl m9aaa_07ba_od7_g0_ok

private theorem m9aaa_07ba_od8_g0_0 :
    m9aaa_07ba_odBoxOk 8
      ⟨1297, 1299, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od8_g0_1 :
    m9aaa_07ba_odBoxOk 8
      ⟨1299, 1301, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od8_g0_2 :
    m9aaa_07ba_odBoxOk 8
      ⟨1301, 1302, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od8_g0_3 :
    m9aaa_07ba_odBoxOk 8
      ⟨1302, 1303, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od8_g0_4 :
    m9aaa_07ba_odBoxOk 8
      ⟨1303, 1304, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od8_g0_5 :
    m9aaa_07ba_odBoxOk 8
      ⟨1304, 1305, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od8_g0_6 :
    m9aaa_07ba_odBoxOk 8
      ⟨1305, 1306, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od8_g0_7 :
    m9aaa_07ba_odBoxOk 8
      ⟨1306, 1307, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od8_g0_8 :
    m9aaa_07ba_odBoxOk 8
      ⟨1307, 1308, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od8_g0_9 :
    m9aaa_07ba_odBoxOk 8
      ⟨654, 655, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od8_g0_10 :
    m9aaa_07ba_odBoxOk 8
      ⟨2620, 2623, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07ba_od8_g0_11 :
    m9aaa_07ba_odBoxOk 8
      ⟨2623, 2626, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private def m9aaa_07ba_od8_g0_boxes : List OddFastBox :=
  [⟨1297, 1299, 128, 38, 11, 1, false⟩, ⟨1299, 1301, 128, 38, 13, 1, false⟩,
   ⟨1301, 1302, 128, 38, 11, 1, false⟩, ⟨1302, 1303, 128, 38, 11, 1, false⟩,
   ⟨1303, 1304, 128, 38, 11, 1, false⟩, ⟨1304, 1305, 128, 38, 11, 1, false⟩,
   ⟨1305, 1306, 128, 38, 11, 1, false⟩, ⟨1306, 1307, 128, 38, 11, 1, false⟩,
   ⟨1307, 1308, 128, 38, 11, 1, false⟩, ⟨654, 655, 64, 38, 12, 1, false⟩,
   ⟨2620, 2623, 256, 38, 11, 1, false⟩, ⟨2623, 2626, 256, 38, 10, 1, false⟩]
private theorem m9aaa_07ba_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9aaa_07ba_pPos m9aaa_07ba_pNeg m9aaa_07ba_pPosCol m9aaa_07ba_pNegCol
      16528 16544 43670 43695 32000 8 48 1 2626 256 1297 128 m9aaa_07ba_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od8_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od8_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od8_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od8_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od8_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od8_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od8_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od8_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od8_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od8_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9aaa_07ba_od8_g0_11 <|
  checkOddSegFast_nil (by decide)

private theorem m9aaa_07ba_od8_g0 :
    OnRect 16528 16544 43670 43695 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9aaa_07ba_alpha 48 1 8
        1297 128 2626 256) :=
  m9aaa_07ba_gOddSeg 8 1297 128 (by decide) 2626 256 (by decide)
    m9aaa_07ba_od8_g0_boxes rfl m9aaa_07ba_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
