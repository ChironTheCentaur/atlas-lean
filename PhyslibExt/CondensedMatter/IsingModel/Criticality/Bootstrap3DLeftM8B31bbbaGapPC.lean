/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B31bbbaCore

/-!
# Tile-level gap boxes for `m8b_31bbba` (windows the parent `pcp028` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m8b_31bbba_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m8b_31bbba_m11 m8b_31bbba_m12 m8b_31bbba_m22
      m8b_31bbba_m11Col m8b_31bbba_m12Col m8b_31bbba_m22Col
      m8b_31bbba_hsI m8b_31bbba_hσI m8b_31bbba_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4132 4136 10870 10875 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8b_31bbba_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m8b_31bbba_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m8b_31bbba_m11 m8b_31bbba_m12 m8b_31bbba_m22
    m8b_31bbba_m11Col m8b_31bbba_m12Col m8b_31bbba_m22Col
    (by decide) (by decide) (by decide) m8b_31bbba_mat_ok
    m8b_31bbba_m11Col_ok m8b_31bbba_m12Col_ok m8b_31bbba_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m8b_31bbba_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m8b_31bbba_pPos m8b_31bbba_pNeg
      m8b_31bbba_pPosCol m8b_31bbba_pNegCol
      4132 4136 10870 10875 8000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4132 4136 10870 10875 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_31bbba_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m8b_31bbba_δ0I.Mem s35_scale
      (((10870 + 10875 - (4132 + 4136) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m8b_31bbba_hδI.Mem s35_scale
      (((10875 - 10870 + (4136 - 4132) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m8b_31bbba_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m8b_31bbba_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m8b_31bbba_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m8b_31bbba_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m8b_31bbba_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m8b_31bbba_psi_ok
    m8b_31bbba_pPosCol_ok m8b_31bbba_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m8b_31bbba_ev0_g0_0 :
    m8b_31bbba_evBoxOk 0
      ⟨384, 385, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev0_g0_1 :
    m8b_31bbba_evBoxOk 0
      ⟨385, 386, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private def m8b_31bbba_ev0_g0_boxes : List EvenFastBox :=
  [⟨384, 385, 128, 23, 7, 1⟩, ⟨385, 386, 128, 23, 7, 1⟩]
private theorem m8b_31bbba_ev0_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m8b_31bbba_m11 m8b_31bbba_m12 m8b_31bbba_m22
      m8b_31bbba_m11Col m8b_31bbba_m12Col m8b_31bbba_m22Col
      m8b_31bbba_hsI m8b_31bbba_hσI m8b_31bbba_heI
      0 48 1 386 128 384 128 m8b_31bbba_ev0_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev0_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev0_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem m8b_31bbba_ev0_g0 :
    OnRect 4132 4136 10870 10875 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8b_31bbba_alpha 48 1 0
        384 128 386 128) :=
  m8b_31bbba_gEvenSeg 0 384 128 (by decide) 386 128 (by decide)
    m8b_31bbba_ev0_g0_boxes rfl m8b_31bbba_ev0_g0_ok

private theorem m8b_31bbba_ev2_g0_0 :
    m8b_31bbba_evBoxOk 2
      ⟨384, 385, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g0_1 :
    m8b_31bbba_evBoxOk 2
      ⟨385, 386, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private def m8b_31bbba_ev2_g0_boxes : List EvenFastBox :=
  [⟨384, 385, 128, 23, 7, 1⟩, ⟨385, 386, 128, 23, 7, 1⟩]
private theorem m8b_31bbba_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m8b_31bbba_m11 m8b_31bbba_m12 m8b_31bbba_m22
      m8b_31bbba_m11Col m8b_31bbba_m12Col m8b_31bbba_m22Col
      m8b_31bbba_hsI m8b_31bbba_hσI m8b_31bbba_heI
      2 48 1 386 128 384 128 m8b_31bbba_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem m8b_31bbba_ev2_g0 :
    OnRect 4132 4136 10870 10875 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8b_31bbba_alpha 48 1 2
        384 128 386 128) :=
  m8b_31bbba_gEvenSeg 2 384 128 (by decide) 386 128 (by decide)
    m8b_31bbba_ev2_g0_boxes rfl m8b_31bbba_ev2_g0_ok

private theorem m8b_31bbba_ev2_g1_0 :
    m8b_31bbba_evBoxOk 2
      ⟨2632, 2637, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_1 :
    m8b_31bbba_evBoxOk 2
      ⟨2637, 2642, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_2 :
    m8b_31bbba_evBoxOk 2
      ⟨2642, 2647, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_3 :
    m8b_31bbba_evBoxOk 2
      ⟨2647, 2652, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_4 :
    m8b_31bbba_evBoxOk 2
      ⟨2652, 2657, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_5 :
    m8b_31bbba_evBoxOk 2
      ⟨2657, 2662, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_6 :
    m8b_31bbba_evBoxOk 2
      ⟨2662, 2667, 512, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_7 :
    m8b_31bbba_evBoxOk 2
      ⟨2667, 2672, 512, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_8 :
    m8b_31bbba_evBoxOk 2
      ⟨2672, 2677, 512, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_9 :
    m8b_31bbba_evBoxOk 2
      ⟨2677, 2682, 512, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_10 :
    m8b_31bbba_evBoxOk 2
      ⟨5364, 5369, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_11 :
    m8b_31bbba_evBoxOk 2
      ⟨5369, 5374, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_12 :
    m8b_31bbba_evBoxOk 2
      ⟨5374, 5379, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_13 :
    m8b_31bbba_evBoxOk 2
      ⟨5379, 5384, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_14 :
    m8b_31bbba_evBoxOk 2
      ⟨5384, 5389, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_15 :
    m8b_31bbba_evBoxOk 2
      ⟨5389, 5394, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_16 :
    m8b_31bbba_evBoxOk 2
      ⟨5394, 5399, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_17 :
    m8b_31bbba_evBoxOk 2
      ⟨5399, 5404, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_18 :
    m8b_31bbba_evBoxOk 2
      ⟨5404, 5409, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_19 :
    m8b_31bbba_evBoxOk 2
      ⟨5409, 5414, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_20 :
    m8b_31bbba_evBoxOk 2
      ⟨5414, 5419, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_21 :
    m8b_31bbba_evBoxOk 2
      ⟨5419, 5424, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_22 :
    m8b_31bbba_evBoxOk 2
      ⟨5424, 5429, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_23 :
    m8b_31bbba_evBoxOk 2
      ⟨5429, 5434, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_24 :
    m8b_31bbba_evBoxOk 2
      ⟨5434, 5439, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_25 :
    m8b_31bbba_evBoxOk 2
      ⟨5439, 5444, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_26 :
    m8b_31bbba_evBoxOk 2
      ⟨5444, 5449, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_27 :
    m8b_31bbba_evBoxOk 2
      ⟨5449, 5454, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_28 :
    m8b_31bbba_evBoxOk 2
      ⟨5454, 5459, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_29 :
    m8b_31bbba_evBoxOk 2
      ⟨5459, 5464, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_30 :
    m8b_31bbba_evBoxOk 2
      ⟨5464, 5469, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_31 :
    m8b_31bbba_evBoxOk 2
      ⟨5469, 5474, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_32 :
    m8b_31bbba_evBoxOk 2
      ⟨5474, 5479, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_33 :
    m8b_31bbba_evBoxOk 2
      ⟨5479, 5484, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_34 :
    m8b_31bbba_evBoxOk 2
      ⟨5484, 5489, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_35 :
    m8b_31bbba_evBoxOk 2
      ⟨5489, 5494, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_36 :
    m8b_31bbba_evBoxOk 2
      ⟨5494, 5499, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_37 :
    m8b_31bbba_evBoxOk 2
      ⟨5499, 5504, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_38 :
    m8b_31bbba_evBoxOk 2
      ⟨5504, 5509, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_39 :
    m8b_31bbba_evBoxOk 2
      ⟨5509, 5519, 1024, 22, 9, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_40 :
    m8b_31bbba_evBoxOk 2
      ⟨5519, 5529, 1024, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_41 :
    m8b_31bbba_evBoxOk 2
      ⟨5529, 5539, 1024, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_42 :
    m8b_31bbba_evBoxOk 2
      ⟨5539, 5549, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_43 :
    m8b_31bbba_evBoxOk 2
      ⟨5549, 5559, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_44 :
    m8b_31bbba_evBoxOk 2
      ⟨5559, 5569, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_45 :
    m8b_31bbba_evBoxOk 2
      ⟨11138, 11153, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev2_g1_46 :
    m8b_31bbba_evBoxOk 2
      ⟨11153, 11168, 2048, 26, 7, 1⟩ = true := by
  decide +kernel
private def m8b_31bbba_ev2_g1_boxes : List EvenFastBox :=
  [⟨2632, 2637, 512, 22, 7, 1⟩, ⟨2637, 2642, 512, 22, 7, 1⟩, ⟨2642, 2647, 512, 22, 7, 1⟩,
   ⟨2647, 2652, 512, 22, 7, 1⟩, ⟨2652, 2657, 512, 22, 7, 1⟩, ⟨2657, 2662, 512, 22, 7, 1⟩,
   ⟨2662, 2667, 512, 22, 8, 1⟩, ⟨2667, 2672, 512, 22, 8, 1⟩, ⟨2672, 2677, 512, 22, 8, 1⟩,
   ⟨2677, 2682, 512, 22, 8, 1⟩, ⟨5364, 5369, 1024, 26, 7, 1⟩, ⟨5369, 5374, 1024, 26, 7, 1⟩,
   ⟨5374, 5379, 1024, 26, 7, 1⟩, ⟨5379, 5384, 1024, 26, 7, 1⟩, ⟨5384, 5389, 1024, 26, 7, 1⟩,
   ⟨5389, 5394, 1024, 26, 7, 1⟩, ⟨5394, 5399, 1024, 26, 7, 1⟩, ⟨5399, 5404, 1024, 26, 7, 1⟩,
   ⟨5404, 5409, 1024, 26, 7, 1⟩, ⟨5409, 5414, 1024, 26, 7, 1⟩, ⟨5414, 5419, 1024, 26, 7, 1⟩,
   ⟨5419, 5424, 1024, 26, 7, 1⟩, ⟨5424, 5429, 1024, 26, 7, 1⟩, ⟨5429, 5434, 1024, 26, 7, 1⟩,
   ⟨5434, 5439, 1024, 26, 7, 1⟩, ⟨5439, 5444, 1024, 26, 7, 1⟩, ⟨5444, 5449, 1024, 26, 7, 1⟩,
   ⟨5449, 5454, 1024, 26, 7, 1⟩, ⟨5454, 5459, 1024, 26, 7, 1⟩, ⟨5459, 5464, 1024, 26, 7, 1⟩,
   ⟨5464, 5469, 1024, 26, 7, 1⟩, ⟨5469, 5474, 1024, 26, 7, 1⟩, ⟨5474, 5479, 1024, 26, 7, 1⟩,
   ⟨5479, 5484, 1024, 26, 7, 1⟩, ⟨5484, 5489, 1024, 26, 7, 1⟩, ⟨5489, 5494, 1024, 26, 7, 1⟩,
   ⟨5494, 5499, 1024, 26, 7, 1⟩, ⟨5499, 5504, 1024, 26, 7, 1⟩, ⟨5504, 5509, 1024, 26, 7, 1⟩,
   ⟨5509, 5519, 1024, 22, 9, 1⟩, ⟨5519, 5529, 1024, 22, 8, 1⟩, ⟨5529, 5539, 1024, 22, 8, 1⟩,
   ⟨5539, 5549, 1024, 22, 7, 1⟩, ⟨5549, 5559, 1024, 22, 7, 1⟩, ⟨5559, 5569, 1024, 22, 7, 1⟩,
   ⟨11138, 11153, 2048, 26, 7, 1⟩, ⟨11153, 11168, 2048, 26, 7, 1⟩]
private theorem m8b_31bbba_ev2_g1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m8b_31bbba_m11 m8b_31bbba_m12 m8b_31bbba_m22
      m8b_31bbba_m11Col m8b_31bbba_m12Col m8b_31bbba_m22Col
      m8b_31bbba_hsI m8b_31bbba_hσI m8b_31bbba_heI
      2 48 1 11168 2048 2632 512 m8b_31bbba_ev2_g1_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_7 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_8 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_9 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_10 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_11 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_12 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_13 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_14 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_15 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_16 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_17 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_18 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_19 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_20 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_21 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_22 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_23 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_24 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_25 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_26 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_27 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_28 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_29 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_30 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_31 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_32 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_33 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_34 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_35 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_36 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_37 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_38 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_39 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_40 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_41 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_42 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_43 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_44 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_45 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev2_g1_46 <|
  checkEvenSegFast_nil (by decide)

private theorem m8b_31bbba_ev2_g1 :
    OnRect 4132 4136 10870 10875 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8b_31bbba_alpha 48 1 2
        2632 512 11168 2048) :=
  m8b_31bbba_gEvenSeg 2 2632 512 (by decide) 11168 2048 (by decide)
    m8b_31bbba_ev2_g1_boxes rfl m8b_31bbba_ev2_g1_ok

private theorem m8b_31bbba_ev4_g0_0 :
    m8b_31bbba_evBoxOk 4
      ⟨2683, 2688, 512, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g0_1 :
    m8b_31bbba_evBoxOk 4
      ⟨5376, 5381, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g0_2 :
    m8b_31bbba_evBoxOk 4
      ⟨5381, 5386, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g0_3 :
    m8b_31bbba_evBoxOk 4
      ⟨5386, 5391, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g0_4 :
    m8b_31bbba_evBoxOk 4
      ⟨5391, 5396, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g0_5 :
    m8b_31bbba_evBoxOk 4
      ⟨5396, 5401, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g0_6 :
    m8b_31bbba_evBoxOk 4
      ⟨5401, 5406, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g0_7 :
    m8b_31bbba_evBoxOk 4
      ⟨5406, 5411, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g0_8 :
    m8b_31bbba_evBoxOk 4
      ⟨5411, 5416, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g0_9 :
    m8b_31bbba_evBoxOk 4
      ⟨5416, 5421, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g0_10 :
    m8b_31bbba_evBoxOk 4
      ⟨5421, 5426, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g0_11 :
    m8b_31bbba_evBoxOk 4
      ⟨2713, 2718, 512, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g0_12 :
    m8b_31bbba_evBoxOk 4
      ⟨2718, 2723, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private def m8b_31bbba_ev4_g0_boxes : List EvenFastBox :=
  [⟨2683, 2688, 512, 22, 8, 1⟩, ⟨5376, 5381, 1024, 26, 7, 1⟩, ⟨5381, 5386, 1024, 26, 7, 1⟩,
   ⟨5386, 5391, 1024, 26, 7, 1⟩, ⟨5391, 5396, 1024, 26, 7, 1⟩, ⟨5396, 5401, 1024, 26, 7, 1⟩,
   ⟨5401, 5406, 1024, 26, 7, 1⟩, ⟨5406, 5411, 1024, 26, 7, 1⟩, ⟨5411, 5416, 1024, 26, 7, 1⟩,
   ⟨5416, 5421, 1024, 26, 7, 1⟩, ⟨5421, 5426, 1024, 26, 7, 1⟩, ⟨2713, 2718, 512, 22, 8, 1⟩,
   ⟨2718, 2723, 512, 22, 7, 1⟩]
private theorem m8b_31bbba_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m8b_31bbba_m11 m8b_31bbba_m12 m8b_31bbba_m22
      m8b_31bbba_m11Col m8b_31bbba_m12Col m8b_31bbba_m22Col
      m8b_31bbba_hsI m8b_31bbba_hσI m8b_31bbba_heI
      4 48 1 2723 512 2683 512 m8b_31bbba_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g0_12 <|
  checkEvenSegFast_nil (by decide)

private theorem m8b_31bbba_ev4_g0 :
    OnRect 4132 4136 10870 10875 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8b_31bbba_alpha 48 1 4
        2683 512 2723 512) :=
  m8b_31bbba_gEvenSeg 4 2683 512 (by decide) 2723 512 (by decide)
    m8b_31bbba_ev4_g0_boxes rfl m8b_31bbba_ev4_g0_ok

private theorem m8b_31bbba_ev4_g1_0 :
    m8b_31bbba_evBoxOk 4
      ⟨26960, 26989, 4096, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_1 :
    m8b_31bbba_evBoxOk 4
      ⟨26989, 27018, 4096, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_2 :
    m8b_31bbba_evBoxOk 4
      ⟨27018, 27047, 4096, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_3 :
    m8b_31bbba_evBoxOk 4
      ⟨27047, 27076, 4096, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_4 :
    m8b_31bbba_evBoxOk 4
      ⟨27076, 27105, 4096, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_5 :
    m8b_31bbba_evBoxOk 4
      ⟨27105, 27134, 4096, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_6 :
    m8b_31bbba_evBoxOk 4
      ⟨27134, 27163, 4096, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_7 :
    m8b_31bbba_evBoxOk 4
      ⟨27163, 27192, 4096, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_8 :
    m8b_31bbba_evBoxOk 4
      ⟨27192, 27221, 4096, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_9 :
    m8b_31bbba_evBoxOk 4
      ⟨27221, 27250, 4096, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_10 :
    m8b_31bbba_evBoxOk 4
      ⟨27250, 27279, 4096, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_11 :
    m8b_31bbba_evBoxOk 4
      ⟨27279, 27308, 4096, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_12 :
    m8b_31bbba_evBoxOk 4
      ⟨27308, 27337, 4096, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_13 :
    m8b_31bbba_evBoxOk 4
      ⟨27337, 27366, 4096, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_14 :
    m8b_31bbba_evBoxOk 4
      ⟨27366, 27395, 4096, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_15 :
    m8b_31bbba_evBoxOk 4
      ⟨27395, 27424, 4096, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_16 :
    m8b_31bbba_evBoxOk 4
      ⟨27424, 27453, 4096, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_17 :
    m8b_31bbba_evBoxOk 4
      ⟨27453, 27482, 4096, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_18 :
    m8b_31bbba_evBoxOk 4
      ⟨27482, 27511, 4096, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_19 :
    m8b_31bbba_evBoxOk 4
      ⟨27511, 27540, 4096, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_20 :
    m8b_31bbba_evBoxOk 4
      ⟨27540, 27569, 4096, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_21 :
    m8b_31bbba_evBoxOk 4
      ⟨27569, 27598, 4096, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_22 :
    m8b_31bbba_evBoxOk 4
      ⟨27598, 27627, 4096, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_23 :
    m8b_31bbba_evBoxOk 4
      ⟨27627, 27656, 4096, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_24 :
    m8b_31bbba_evBoxOk 4
      ⟨27656, 27685, 4096, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_25 :
    m8b_31bbba_evBoxOk 4
      ⟨27685, 27714, 4096, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_26 :
    m8b_31bbba_evBoxOk 4
      ⟨27714, 27743, 4096, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_27 :
    m8b_31bbba_evBoxOk 4
      ⟨27743, 27772, 4096, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_28 :
    m8b_31bbba_evBoxOk 4
      ⟨27772, 27801, 4096, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_29 :
    m8b_31bbba_evBoxOk 4
      ⟨27801, 27830, 4096, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_30 :
    m8b_31bbba_evBoxOk 4
      ⟨27830, 27859, 4096, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_31 :
    m8b_31bbba_evBoxOk 4
      ⟨27859, 27888, 4096, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_32 :
    m8b_31bbba_evBoxOk 4
      ⟨27888, 27917, 4096, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_33 :
    m8b_31bbba_evBoxOk 4
      ⟨27917, 27946, 4096, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_34 :
    m8b_31bbba_evBoxOk 4
      ⟨27946, 27975, 4096, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_35 :
    m8b_31bbba_evBoxOk 4
      ⟨27975, 28004, 4096, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_36 :
    m8b_31bbba_evBoxOk 4
      ⟨28004, 28033, 4096, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_37 :
    m8b_31bbba_evBoxOk 4
      ⟨28033, 28062, 4096, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_38 :
    m8b_31bbba_evBoxOk 4
      ⟨28062, 28091, 4096, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_39 :
    m8b_31bbba_evBoxOk 4
      ⟨28091, 28120, 4096, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_40 :
    m8b_31bbba_evBoxOk 4
      ⟨28120, 28149, 4096, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_41 :
    m8b_31bbba_evBoxOk 4
      ⟨28149, 28178, 4096, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_42 :
    m8b_31bbba_evBoxOk 4
      ⟨28178, 28207, 4096, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_43 :
    m8b_31bbba_evBoxOk 4
      ⟨28207, 28236, 4096, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_44 :
    m8b_31bbba_evBoxOk 4
      ⟨28236, 28265, 4096, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_45 :
    m8b_31bbba_evBoxOk 4
      ⟨28265, 28294, 4096, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_46 :
    m8b_31bbba_evBoxOk 4
      ⟨28294, 28323, 4096, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_47 :
    m8b_31bbba_evBoxOk 4
      ⟨28323, 28352, 4096, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_48 :
    m8b_31bbba_evBoxOk 4
      ⟨28352, 28381, 4096, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_49 :
    m8b_31bbba_evBoxOk 4
      ⟨28381, 28410, 4096, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_50 :
    m8b_31bbba_evBoxOk 4
      ⟨28410, 28439, 4096, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_51 :
    m8b_31bbba_evBoxOk 4
      ⟨28439, 28468, 4096, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_52 :
    m8b_31bbba_evBoxOk 4
      ⟨28468, 28497, 4096, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_53 :
    m8b_31bbba_evBoxOk 4
      ⟨28497, 28526, 4096, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_54 :
    m8b_31bbba_evBoxOk 4
      ⟨28526, 28555, 4096, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_55 :
    m8b_31bbba_evBoxOk 4
      ⟨28555, 28584, 4096, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_56 :
    m8b_31bbba_evBoxOk 4
      ⟨28584, 28613, 4096, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_57 :
    m8b_31bbba_evBoxOk 4
      ⟨28613, 28642, 4096, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_58 :
    m8b_31bbba_evBoxOk 4
      ⟨28642, 28671, 4096, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_59 :
    m8b_31bbba_evBoxOk 4
      ⟨28671, 28700, 4096, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_60 :
    m8b_31bbba_evBoxOk 4
      ⟨28700, 28729, 4096, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_61 :
    m8b_31bbba_evBoxOk 4
      ⟨28729, 28758, 4096, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_62 :
    m8b_31bbba_evBoxOk 4
      ⟨28758, 28787, 4096, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev4_g1_63 :
    m8b_31bbba_evBoxOk 4
      ⟨28787, 28816, 4096, 25, 6, 1⟩ = true := by
  decide +kernel
private def m8b_31bbba_ev4_g1_boxes : List EvenFastBox :=
  [⟨26960, 26989, 4096, 25, 6, 1⟩, ⟨26989, 27018, 4096, 25, 6, 1⟩, ⟨27018, 27047, 4096, 25, 6, 1⟩,
   ⟨27047, 27076, 4096, 25, 6, 1⟩, ⟨27076, 27105, 4096, 25, 6, 1⟩, ⟨27105, 27134, 4096, 25, 6, 1⟩,
   ⟨27134, 27163, 4096, 25, 6, 1⟩, ⟨27163, 27192, 4096, 25, 7, 1⟩, ⟨27192, 27221, 4096, 25, 7, 1⟩,
   ⟨27221, 27250, 4096, 25, 7, 1⟩, ⟨27250, 27279, 4096, 25, 7, 1⟩, ⟨27279, 27308, 4096, 25, 7, 1⟩,
   ⟨27308, 27337, 4096, 25, 7, 1⟩, ⟨27337, 27366, 4096, 25, 7, 1⟩, ⟨27366, 27395, 4096, 25, 7, 1⟩,
   ⟨27395, 27424, 4096, 25, 7, 1⟩, ⟨27424, 27453, 4096, 25, 7, 1⟩, ⟨27453, 27482, 4096, 25, 7, 1⟩,
   ⟨27482, 27511, 4096, 25, 7, 1⟩, ⟨27511, 27540, 4096, 25, 7, 1⟩, ⟨27540, 27569, 4096, 25, 7, 1⟩,
   ⟨27569, 27598, 4096, 25, 7, 1⟩, ⟨27598, 27627, 4096, 25, 7, 1⟩, ⟨27627, 27656, 4096, 25, 7, 1⟩,
   ⟨27656, 27685, 4096, 25, 7, 1⟩, ⟨27685, 27714, 4096, 25, 7, 1⟩, ⟨27714, 27743, 4096, 25, 7, 1⟩,
   ⟨27743, 27772, 4096, 25, 7, 1⟩, ⟨27772, 27801, 4096, 25, 7, 1⟩, ⟨27801, 27830, 4096, 25, 7, 1⟩,
   ⟨27830, 27859, 4096, 25, 7, 1⟩, ⟨27859, 27888, 4096, 25, 7, 1⟩, ⟨27888, 27917, 4096, 25, 7, 1⟩,
   ⟨27917, 27946, 4096, 25, 7, 1⟩, ⟨27946, 27975, 4096, 25, 7, 1⟩, ⟨27975, 28004, 4096, 25, 7, 1⟩,
   ⟨28004, 28033, 4096, 25, 7, 1⟩, ⟨28033, 28062, 4096, 25, 7, 1⟩, ⟨28062, 28091, 4096, 25, 7, 1⟩,
   ⟨28091, 28120, 4096, 25, 7, 1⟩, ⟨28120, 28149, 4096, 25, 7, 1⟩, ⟨28149, 28178, 4096, 25, 7, 1⟩,
   ⟨28178, 28207, 4096, 25, 6, 1⟩, ⟨28207, 28236, 4096, 25, 6, 1⟩, ⟨28236, 28265, 4096, 25, 6, 1⟩,
   ⟨28265, 28294, 4096, 25, 6, 1⟩, ⟨28294, 28323, 4096, 25, 6, 1⟩, ⟨28323, 28352, 4096, 25, 6, 1⟩,
   ⟨28352, 28381, 4096, 25, 6, 1⟩, ⟨28381, 28410, 4096, 25, 6, 1⟩, ⟨28410, 28439, 4096, 25, 6, 1⟩,
   ⟨28439, 28468, 4096, 25, 6, 1⟩, ⟨28468, 28497, 4096, 25, 6, 1⟩, ⟨28497, 28526, 4096, 25, 6, 1⟩,
   ⟨28526, 28555, 4096, 25, 6, 1⟩, ⟨28555, 28584, 4096, 25, 6, 1⟩, ⟨28584, 28613, 4096, 25, 6, 1⟩,
   ⟨28613, 28642, 4096, 25, 6, 1⟩, ⟨28642, 28671, 4096, 25, 6, 1⟩, ⟨28671, 28700, 4096, 25, 6, 1⟩,
   ⟨28700, 28729, 4096, 25, 6, 1⟩, ⟨28729, 28758, 4096, 25, 6, 1⟩, ⟨28758, 28787, 4096, 25, 6, 1⟩,
   ⟨28787, 28816, 4096, 25, 6, 1⟩]
private theorem m8b_31bbba_ev4_g1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m8b_31bbba_m11 m8b_31bbba_m12 m8b_31bbba_m22
      m8b_31bbba_m11Col m8b_31bbba_m12Col m8b_31bbba_m22Col
      m8b_31bbba_hsI m8b_31bbba_hσI m8b_31bbba_heI
      4 48 1 28816 4096 26960 4096 m8b_31bbba_ev4_g1_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_7 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_8 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_9 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_10 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_11 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_12 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_13 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_14 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_15 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_16 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_17 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_18 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_19 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_20 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_21 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_22 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_23 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_24 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_25 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_26 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_27 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_28 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_29 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_30 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_31 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_32 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_33 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_34 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_35 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_36 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_37 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_38 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_39 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_40 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_41 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_42 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_43 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_44 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_45 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_46 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_47 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_48 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_49 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_50 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_51 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_52 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_53 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_54 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_55 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_56 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_57 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_58 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_59 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_60 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_61 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_62 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev4_g1_63 <|
  checkEvenSegFast_nil (by decide)

private theorem m8b_31bbba_ev4_g1 :
    OnRect 4132 4136 10870 10875 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8b_31bbba_alpha 48 1 4
        26960 4096 28816 4096) :=
  m8b_31bbba_gEvenSeg 4 26960 4096 (by decide) 28816 4096 (by decide)
    m8b_31bbba_ev4_g1_boxes rfl m8b_31bbba_ev4_g1_ok

private theorem m8b_31bbba_ev6_g0_0 :
    m8b_31bbba_evBoxOk 6
      ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev6_g0_1 :
    m8b_31bbba_evBoxOk 6
      ⟨1793, 1795, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_ev6_g0_2 :
    m8b_31bbba_evBoxOk 6
      ⟨1795, 1796, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private def m8b_31bbba_ev6_g0_boxes : List EvenFastBox :=
  [⟨1792, 1793, 256, 25, 7, 1⟩, ⟨1793, 1795, 256, 21, 6, 1⟩, ⟨1795, 1796, 256, 25, 5, 1⟩]
private theorem m8b_31bbba_ev6_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m8b_31bbba_m11 m8b_31bbba_m12 m8b_31bbba_m22
      m8b_31bbba_m11Col m8b_31bbba_m12Col m8b_31bbba_m22Col
      m8b_31bbba_hsI m8b_31bbba_hσI m8b_31bbba_heI
      6 48 1 1796 256 1792 256 m8b_31bbba_ev6_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev6_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev6_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_31bbba_ev6_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem m8b_31bbba_ev6_g0 :
    OnRect 4132 4136 10870 10875 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8b_31bbba_alpha 48 1 6
        1792 256 1796 256) :=
  m8b_31bbba_gEvenSeg 6 1792 256 (by decide) 1796 256 (by decide)
    m8b_31bbba_ev6_g0_boxes rfl m8b_31bbba_ev6_g0_ok

private theorem m8b_31bbba_od0_g0_0 :
    m8b_31bbba_odBoxOk 0
      ⟨96, 97, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private def m8b_31bbba_od0_g0_boxes : List OddFastBox :=
  [⟨96, 97, 32, 45, 11, 1, false⟩]
private theorem m8b_31bbba_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_31bbba_pPos m8b_31bbba_pNeg m8b_31bbba_pPosCol m8b_31bbba_pNegCol
      4132 4136 10870 10875 8000 0 48 1 97 32 96 32 m8b_31bbba_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_31bbba_od0_g0 :
    OnRect 4132 4136 10870 10875 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_31bbba_alpha 48 1 0
        96 32 97 32) :=
  m8b_31bbba_gOddSeg 0 96 32 (by decide) 97 32 (by decide)
    m8b_31bbba_od0_g0_boxes rfl m8b_31bbba_od0_g0_ok

private theorem m8b_31bbba_od1_g0_0 :
    m8b_31bbba_odBoxOk 1
      ⟨128, 129, 64, 46, 12, 1, true⟩ = true := by
  decide +kernel
private def m8b_31bbba_od1_g0_boxes : List OddFastBox :=
  [⟨128, 129, 64, 46, 12, 1, true⟩]
private theorem m8b_31bbba_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_31bbba_pPos m8b_31bbba_pNeg m8b_31bbba_pPosCol m8b_31bbba_pNegCol
      4132 4136 10870 10875 8000 1 48 1 129 64 128 64 m8b_31bbba_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od1_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_31bbba_od1_g0 :
    OnRect 4132 4136 10870 10875 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_31bbba_alpha 48 1 1
        128 64 129 64) :=
  m8b_31bbba_gOddSeg 1 128 64 (by decide) 129 64 (by decide)
    m8b_31bbba_od1_g0_boxes rfl m8b_31bbba_od1_g0_ok

private theorem m8b_31bbba_od2_g0_0 :
    m8b_31bbba_odBoxOk 2
      ⟨849, 865, 256, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_1 :
    m8b_31bbba_odBoxOk 2
      ⟨865, 881, 256, 45, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_2 :
    m8b_31bbba_odBoxOk 2
      ⟨881, 889, 256, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_3 :
    m8b_31bbba_odBoxOk 2
      ⟨889, 897, 256, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_4 :
    m8b_31bbba_odBoxOk 2
      ⟨897, 901, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_5 :
    m8b_31bbba_odBoxOk 2
      ⟨901, 905, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_6 :
    m8b_31bbba_odBoxOk 2
      ⟨905, 909, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_7 :
    m8b_31bbba_odBoxOk 2
      ⟨909, 913, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_8 :
    m8b_31bbba_odBoxOk 2
      ⟨913, 917, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_9 :
    m8b_31bbba_odBoxOk 2
      ⟨917, 921, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_10 :
    m8b_31bbba_odBoxOk 2
      ⟨921, 925, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_11 :
    m8b_31bbba_odBoxOk 2
      ⟨925, 929, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_12 :
    m8b_31bbba_odBoxOk 2
      ⟨929, 933, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_13 :
    m8b_31bbba_odBoxOk 2
      ⟨933, 937, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_14 :
    m8b_31bbba_odBoxOk 2
      ⟨937, 941, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_15 :
    m8b_31bbba_odBoxOk 2
      ⟨941, 945, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_16 :
    m8b_31bbba_odBoxOk 2
      ⟨945, 949, 256, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_17 :
    m8b_31bbba_odBoxOk 2
      ⟨949, 953, 256, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_18 :
    m8b_31bbba_odBoxOk 2
      ⟨953, 955, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_19 :
    m8b_31bbba_odBoxOk 2
      ⟨955, 957, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_20 :
    m8b_31bbba_odBoxOk 2
      ⟨957, 959, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_21 :
    m8b_31bbba_odBoxOk 2
      ⟨959, 961, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_22 :
    m8b_31bbba_odBoxOk 2
      ⟨961, 963, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_23 :
    m8b_31bbba_odBoxOk 2
      ⟨963, 965, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_24 :
    m8b_31bbba_odBoxOk 2
      ⟨965, 967, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_25 :
    m8b_31bbba_odBoxOk 2
      ⟨967, 969, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_26 :
    m8b_31bbba_odBoxOk 2
      ⟨969, 971, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_27 :
    m8b_31bbba_odBoxOk 2
      ⟨971, 973, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_28 :
    m8b_31bbba_odBoxOk 2
      ⟨973, 975, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_29 :
    m8b_31bbba_odBoxOk 2
      ⟨975, 977, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_30 :
    m8b_31bbba_odBoxOk 2
      ⟨977, 979, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_31 :
    m8b_31bbba_odBoxOk 2
      ⟨979, 981, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_32 :
    m8b_31bbba_odBoxOk 2
      ⟨981, 983, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_33 :
    m8b_31bbba_odBoxOk 2
      ⟨983, 987, 256, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_34 :
    m8b_31bbba_odBoxOk 2
      ⟨987, 991, 256, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_35 :
    m8b_31bbba_odBoxOk 2
      ⟨991, 995, 256, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_36 :
    m8b_31bbba_odBoxOk 2
      ⟨995, 999, 256, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_37 :
    m8b_31bbba_odBoxOk 2
      ⟨999, 1003, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_38 :
    m8b_31bbba_odBoxOk 2
      ⟨1003, 1007, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_39 :
    m8b_31bbba_odBoxOk 2
      ⟨1007, 1011, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_40 :
    m8b_31bbba_odBoxOk 2
      ⟨1011, 1015, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_41 :
    m8b_31bbba_odBoxOk 2
      ⟨1015, 1019, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_42 :
    m8b_31bbba_odBoxOk 2
      ⟨1019, 1023, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_43 :
    m8b_31bbba_odBoxOk 2
      ⟨1023, 1027, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_44 :
    m8b_31bbba_odBoxOk 2
      ⟨1027, 1031, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_45 :
    m8b_31bbba_odBoxOk 2
      ⟨1031, 1035, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_46 :
    m8b_31bbba_odBoxOk 2
      ⟨1035, 1039, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_47 :
    m8b_31bbba_odBoxOk 2
      ⟨1039, 1043, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_48 :
    m8b_31bbba_odBoxOk 2
      ⟨1043, 1047, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_49 :
    m8b_31bbba_odBoxOk 2
      ⟨1047, 1051, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_50 :
    m8b_31bbba_odBoxOk 2
      ⟨1051, 1055, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_51 :
    m8b_31bbba_odBoxOk 2
      ⟨1055, 1059, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_52 :
    m8b_31bbba_odBoxOk 2
      ⟨1059, 1063, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_53 :
    m8b_31bbba_odBoxOk 2
      ⟨1063, 1067, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_54 :
    m8b_31bbba_odBoxOk 2
      ⟨1067, 1071, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_55 :
    m8b_31bbba_odBoxOk 2
      ⟨1071, 1075, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_56 :
    m8b_31bbba_odBoxOk 2
      ⟨1075, 1079, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_57 :
    m8b_31bbba_odBoxOk 2
      ⟨1079, 1083, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_58 :
    m8b_31bbba_odBoxOk 2
      ⟨1083, 1087, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_59 :
    m8b_31bbba_odBoxOk 2
      ⟨1087, 1091, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_60 :
    m8b_31bbba_odBoxOk 2
      ⟨1091, 1095, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_61 :
    m8b_31bbba_odBoxOk 2
      ⟨1095, 1099, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_62 :
    m8b_31bbba_odBoxOk 2
      ⟨1099, 1103, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_63 :
    m8b_31bbba_odBoxOk 2
      ⟨1103, 1107, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_64 :
    m8b_31bbba_odBoxOk 2
      ⟨1107, 1111, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_65 :
    m8b_31bbba_odBoxOk 2
      ⟨1111, 1115, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_66 :
    m8b_31bbba_odBoxOk 2
      ⟨1115, 1119, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_67 :
    m8b_31bbba_odBoxOk 2
      ⟨1119, 1123, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_68 :
    m8b_31bbba_odBoxOk 2
      ⟨1123, 1127, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_69 :
    m8b_31bbba_odBoxOk 2
      ⟨1127, 1131, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_70 :
    m8b_31bbba_odBoxOk 2
      ⟨1131, 1135, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_71 :
    m8b_31bbba_odBoxOk 2
      ⟨1135, 1139, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_72 :
    m8b_31bbba_odBoxOk 2
      ⟨1139, 1143, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_73 :
    m8b_31bbba_odBoxOk 2
      ⟨1143, 1147, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_74 :
    m8b_31bbba_odBoxOk 2
      ⟨1147, 1151, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_75 :
    m8b_31bbba_odBoxOk 2
      ⟨1151, 1155, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_76 :
    m8b_31bbba_odBoxOk 2
      ⟨1155, 1159, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_77 :
    m8b_31bbba_odBoxOk 2
      ⟨1159, 1163, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_78 :
    m8b_31bbba_odBoxOk 2
      ⟨1163, 1167, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_79 :
    m8b_31bbba_odBoxOk 2
      ⟨1167, 1171, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_80 :
    m8b_31bbba_odBoxOk 2
      ⟨1171, 1175, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_81 :
    m8b_31bbba_odBoxOk 2
      ⟨1175, 1179, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_82 :
    m8b_31bbba_odBoxOk 2
      ⟨1179, 1183, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_83 :
    m8b_31bbba_odBoxOk 2
      ⟨1183, 1187, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_84 :
    m8b_31bbba_odBoxOk 2
      ⟨1187, 1191, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_85 :
    m8b_31bbba_odBoxOk 2
      ⟨1191, 1195, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_86 :
    m8b_31bbba_odBoxOk 2
      ⟨1195, 1199, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_87 :
    m8b_31bbba_odBoxOk 2
      ⟨1199, 1203, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_88 :
    m8b_31bbba_odBoxOk 2
      ⟨1203, 1207, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_89 :
    m8b_31bbba_odBoxOk 2
      ⟨1207, 1211, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_90 :
    m8b_31bbba_odBoxOk 2
      ⟨1211, 1215, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_91 :
    m8b_31bbba_odBoxOk 2
      ⟨1215, 1219, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_92 :
    m8b_31bbba_odBoxOk 2
      ⟨1219, 1223, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_93 :
    m8b_31bbba_odBoxOk 2
      ⟨1223, 1227, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_94 :
    m8b_31bbba_odBoxOk 2
      ⟨1227, 1231, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_95 :
    m8b_31bbba_odBoxOk 2
      ⟨1231, 1235, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_96 :
    m8b_31bbba_odBoxOk 2
      ⟨1235, 1243, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_97 :
    m8b_31bbba_odBoxOk 2
      ⟨1243, 1251, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_98 :
    m8b_31bbba_odBoxOk 2
      ⟨1251, 1259, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_99 :
    m8b_31bbba_odBoxOk 2
      ⟨1259, 1267, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_100 :
    m8b_31bbba_odBoxOk 2
      ⟨1267, 1275, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_101 :
    m8b_31bbba_odBoxOk 2
      ⟨1275, 1283, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_102 :
    m8b_31bbba_odBoxOk 2
      ⟨1283, 1291, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_103 :
    m8b_31bbba_odBoxOk 2
      ⟨1291, 1299, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_104 :
    m8b_31bbba_odBoxOk 2
      ⟨1299, 1307, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_105 :
    m8b_31bbba_odBoxOk 2
      ⟨1307, 1315, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_106 :
    m8b_31bbba_odBoxOk 2
      ⟨1315, 1323, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_107 :
    m8b_31bbba_odBoxOk 2
      ⟨1323, 1331, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_108 :
    m8b_31bbba_odBoxOk 2
      ⟨1331, 1339, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_109 :
    m8b_31bbba_odBoxOk 2
      ⟨1339, 1347, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_110 :
    m8b_31bbba_odBoxOk 2
      ⟨1347, 1355, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_111 :
    m8b_31bbba_odBoxOk 2
      ⟨1355, 1363, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od2_g0_112 :
    m8b_31bbba_odBoxOk 2
      ⟨1363, 1377, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private def m8b_31bbba_od2_g0_boxes_c0 : List OddFastBox :=
  [⟨849, 865, 256, 45, 13, 1, true⟩, ⟨865, 881, 256, 45, 14, 4, true⟩,
   ⟨881, 889, 256, 45, 12, 1, true⟩, ⟨889, 897, 256, 45, 12, 1, true⟩,
   ⟨897, 901, 256, 45, 12, 1, false⟩, ⟨901, 905, 256, 45, 12, 1, false⟩,
   ⟨905, 909, 256, 45, 12, 1, false⟩, ⟨909, 913, 256, 45, 12, 1, false⟩,
   ⟨913, 917, 256, 45, 13, 1, false⟩, ⟨917, 921, 256, 45, 13, 1, false⟩,
   ⟨921, 925, 256, 45, 13, 1, false⟩, ⟨925, 929, 256, 45, 13, 1, false⟩,
   ⟨929, 933, 256, 45, 13, 1, false⟩, ⟨933, 937, 256, 45, 13, 1, false⟩,
   ⟨937, 941, 256, 45, 14, 1, false⟩, ⟨941, 945, 256, 45, 14, 1, false⟩,
   ⟨945, 949, 256, 45, 15, 1, false⟩, ⟨949, 953, 256, 45, 15, 1, false⟩,
   ⟨953, 955, 256, 45, 13, 1, false⟩, ⟨955, 957, 256, 45, 13, 1, false⟩,
   ⟨957, 959, 256, 45, 13, 1, false⟩, ⟨959, 961, 256, 45, 13, 1, false⟩,
   ⟨961, 963, 256, 45, 13, 1, false⟩, ⟨963, 965, 256, 45, 13, 1, false⟩,
   ⟨965, 967, 256, 45, 13, 1, false⟩, ⟨967, 969, 256, 45, 13, 1, false⟩,
   ⟨969, 971, 256, 45, 13, 1, false⟩, ⟨971, 973, 256, 45, 13, 1, false⟩,
   ⟨973, 975, 256, 45, 13, 1, false⟩, ⟨975, 977, 256, 45, 13, 1, false⟩,
   ⟨977, 979, 256, 45, 13, 1, false⟩, ⟨979, 981, 256, 45, 13, 1, false⟩,
   ⟨981, 983, 256, 45, 13, 1, false⟩, ⟨983, 987, 256, 45, 16, 1, false⟩,
   ⟨987, 991, 256, 45, 15, 1, false⟩, ⟨991, 995, 256, 45, 15, 1, false⟩,
   ⟨995, 999, 256, 45, 15, 1, false⟩, ⟨999, 1003, 256, 45, 14, 1, false⟩,
   ⟨1003, 1007, 256, 45, 14, 1, false⟩, ⟨1007, 1011, 256, 45, 14, 1, false⟩,
   ⟨1011, 1015, 256, 45, 14, 1, false⟩, ⟨1015, 1019, 256, 45, 13, 1, false⟩,
   ⟨1019, 1023, 256, 45, 13, 1, false⟩, ⟨1023, 1027, 256, 45, 13, 1, false⟩,
   ⟨1027, 1031, 256, 44, 13, 1, false⟩, ⟨1031, 1035, 256, 44, 13, 1, false⟩,
   ⟨1035, 1039, 256, 44, 13, 1, false⟩, ⟨1039, 1043, 256, 44, 13, 1, false⟩,
   ⟨1043, 1047, 256, 44, 13, 1, false⟩, ⟨1047, 1051, 256, 44, 13, 1, false⟩,
   ⟨1051, 1055, 256, 44, 13, 1, false⟩, ⟨1055, 1059, 256, 44, 13, 1, false⟩,
   ⟨1059, 1063, 256, 44, 13, 1, false⟩, ⟨1063, 1067, 256, 44, 13, 1, false⟩,
   ⟨1067, 1071, 256, 44, 13, 1, false⟩, ⟨1071, 1075, 256, 44, 13, 1, false⟩,
   ⟨1075, 1079, 256, 44, 13, 1, false⟩, ⟨1079, 1083, 256, 44, 13, 1, false⟩,
   ⟨1083, 1087, 256, 44, 13, 1, false⟩, ⟨1087, 1091, 256, 44, 13, 1, false⟩]
private def m8b_31bbba_od2_g0_boxes_c1 : List OddFastBox :=
  [⟨1091, 1095, 256, 44, 13, 1, false⟩, ⟨1095, 1099, 256, 44, 14, 1, false⟩,
   ⟨1099, 1103, 256, 44, 14, 1, false⟩, ⟨1103, 1107, 256, 44, 14, 1, false⟩,
   ⟨1107, 1111, 256, 44, 14, 1, false⟩, ⟨1111, 1115, 256, 44, 14, 1, false⟩,
   ⟨1115, 1119, 256, 44, 15, 1, false⟩, ⟨1119, 1123, 256, 44, 15, 1, false⟩,
   ⟨1123, 1127, 256, 44, 15, 1, false⟩, ⟨1127, 1131, 256, 44, 15, 1, false⟩,
   ⟨1131, 1135, 256, 44, 15, 1, false⟩, ⟨1135, 1139, 256, 44, 16, 1, false⟩,
   ⟨1139, 1143, 256, 44, 16, 1, false⟩, ⟨1143, 1147, 256, 44, 16, 1, false⟩,
   ⟨1147, 1151, 256, 44, 15, 1, false⟩, ⟨1151, 1155, 256, 44, 15, 1, false⟩,
   ⟨1155, 1159, 256, 44, 15, 1, false⟩, ⟨1159, 1163, 256, 44, 14, 1, false⟩,
   ⟨1163, 1167, 256, 44, 14, 1, false⟩, ⟨1167, 1171, 256, 44, 14, 1, false⟩,
   ⟨1171, 1175, 256, 44, 13, 1, false⟩, ⟨1175, 1179, 256, 44, 13, 1, false⟩,
   ⟨1179, 1183, 256, 44, 13, 1, false⟩, ⟨1183, 1187, 256, 44, 13, 1, false⟩,
   ⟨1187, 1191, 256, 44, 13, 1, false⟩, ⟨1191, 1195, 256, 44, 13, 1, false⟩,
   ⟨1195, 1199, 256, 44, 13, 1, false⟩, ⟨1199, 1203, 256, 44, 12, 1, false⟩,
   ⟨1203, 1207, 256, 44, 12, 1, false⟩, ⟨1207, 1211, 256, 44, 12, 1, false⟩,
   ⟨1211, 1215, 256, 44, 12, 1, false⟩, ⟨1215, 1219, 256, 44, 12, 1, false⟩,
   ⟨1219, 1223, 256, 44, 11, 1, false⟩, ⟨1223, 1227, 256, 44, 11, 1, false⟩,
   ⟨1227, 1231, 256, 44, 11, 1, false⟩, ⟨1231, 1235, 256, 44, 11, 1, false⟩,
   ⟨1235, 1243, 256, 44, 15, 1, false⟩, ⟨1243, 1251, 256, 44, 13, 1, false⟩,
   ⟨1251, 1259, 256, 44, 13, 1, false⟩, ⟨1259, 1267, 256, 44, 12, 1, false⟩,
   ⟨1267, 1275, 256, 44, 11, 1, false⟩, ⟨1275, 1283, 256, 44, 11, 1, false⟩,
   ⟨1283, 1291, 256, 43, 11, 1, false⟩, ⟨1291, 1299, 256, 43, 11, 1, false⟩,
   ⟨1299, 1307, 256, 43, 11, 1, false⟩, ⟨1307, 1315, 256, 43, 11, 1, false⟩,
   ⟨1315, 1323, 256, 43, 11, 1, false⟩, ⟨1323, 1331, 256, 43, 11, 1, false⟩,
   ⟨1331, 1339, 256, 43, 11, 1, false⟩, ⟨1339, 1347, 256, 43, 10, 1, false⟩,
   ⟨1347, 1355, 256, 43, 10, 1, false⟩, ⟨1355, 1363, 256, 43, 10, 1, false⟩,
   ⟨1363, 1377, 256, 43, 13, 1, false⟩]
private def m8b_31bbba_od2_g0_boxes : List OddFastBox :=
  m8b_31bbba_od2_g0_boxes_c0 ++ m8b_31bbba_od2_g0_boxes_c1
private theorem m8b_31bbba_od2_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_31bbba_pPos m8b_31bbba_pNeg m8b_31bbba_pPosCol m8b_31bbba_pNegCol
      4132 4136 10870 10875 8000 2 48 1 1377 256
      1091 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_31bbba_pPos m8b_31bbba_pNeg m8b_31bbba_pPosCol m8b_31bbba_pNegCol
      4132 4136 10870 10875 8000 2 48 1 1377 256
      849 256 (m8b_31bbba_od2_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_59 <|
  hr
private theorem m8b_31bbba_od2_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_31bbba_pPos m8b_31bbba_pNeg m8b_31bbba_pPosCol m8b_31bbba_pNegCol
      4132 4136 10870 10875 8000 2 48 1 1377 256
      1091 256 m8b_31bbba_od2_g0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_83 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_84 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_85 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_86 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_87 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_88 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_89 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_90 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_91 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_92 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_93 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_94 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_95 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_96 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_97 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_98 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_99 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_100 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_101 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_102 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_103 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_104 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_105 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_106 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_107 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_108 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_109 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_110 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_111 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od2_g0_112 <|
  checkOddSegFast_nil (by decide)
private theorem m8b_31bbba_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_31bbba_pPos m8b_31bbba_pNeg m8b_31bbba_pPosCol m8b_31bbba_pNegCol
      4132 4136 10870 10875 8000 2 48 1 1377 256
      849 256 m8b_31bbba_od2_g0_boxes = true :=
  m8b_31bbba_od2_g0_ok_s0 <|
  m8b_31bbba_od2_g0_ok_last

private theorem m8b_31bbba_od2_g0 :
    OnRect 4132 4136 10870 10875 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_31bbba_alpha 48 1 2
        849 256 1377 256) :=
  m8b_31bbba_gOddSeg 2 849 256 (by decide) 1377 256 (by decide)
    m8b_31bbba_od2_g0_boxes rfl m8b_31bbba_od2_g0_ok

private theorem m8b_31bbba_od3_g0_0 :
    m8b_31bbba_odBoxOk 3
      ⟨128, 129, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_1 :
    m8b_31bbba_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_2 :
    m8b_31bbba_odBoxOk 3
      ⟨130, 131, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_3 :
    m8b_31bbba_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_4 :
    m8b_31bbba_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_5 :
    m8b_31bbba_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_6 :
    m8b_31bbba_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_7 :
    m8b_31bbba_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_8 :
    m8b_31bbba_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_9 :
    m8b_31bbba_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_10 :
    m8b_31bbba_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_11 :
    m8b_31bbba_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_12 :
    m8b_31bbba_odBoxOk 3
      ⟨140, 141, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_13 :
    m8b_31bbba_odBoxOk 3
      ⟨141, 142, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_14 :
    m8b_31bbba_odBoxOk 3
      ⟨142, 143, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_15 :
    m8b_31bbba_odBoxOk 3
      ⟨143, 144, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_16 :
    m8b_31bbba_odBoxOk 3
      ⟨288, 289, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_17 :
    m8b_31bbba_odBoxOk 3
      ⟨289, 290, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_18 :
    m8b_31bbba_odBoxOk 3
      ⟨290, 291, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_19 :
    m8b_31bbba_odBoxOk 3
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_20 :
    m8b_31bbba_odBoxOk 3
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_21 :
    m8b_31bbba_odBoxOk 3
      ⟨293, 295, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_22 :
    m8b_31bbba_odBoxOk 3
      ⟨295, 297, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_23 :
    m8b_31bbba_odBoxOk 3
      ⟨297, 299, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_24 :
    m8b_31bbba_odBoxOk 3
      ⟨299, 301, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_25 :
    m8b_31bbba_odBoxOk 3
      ⟨301, 303, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_26 :
    m8b_31bbba_odBoxOk 3
      ⟨303, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_27 :
    m8b_31bbba_odBoxOk 3
      ⟨305, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_28 :
    m8b_31bbba_odBoxOk 3
      ⟨307, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_29 :
    m8b_31bbba_odBoxOk 3
      ⟨309, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_30 :
    m8b_31bbba_odBoxOk 3
      ⟨311, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_31 :
    m8b_31bbba_odBoxOk 3
      ⟨313, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_32 :
    m8b_31bbba_odBoxOk 3
      ⟨315, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_33 :
    m8b_31bbba_odBoxOk 3
      ⟨317, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_34 :
    m8b_31bbba_odBoxOk 3
      ⟨319, 321, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_35 :
    m8b_31bbba_odBoxOk 3
      ⟨321, 323, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_36 :
    m8b_31bbba_odBoxOk 3
      ⟨323, 325, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_37 :
    m8b_31bbba_odBoxOk 3
      ⟨325, 327, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_38 :
    m8b_31bbba_odBoxOk 3
      ⟨327, 329, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_39 :
    m8b_31bbba_odBoxOk 3
      ⟨329, 331, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_40 :
    m8b_31bbba_odBoxOk 3
      ⟨331, 333, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_41 :
    m8b_31bbba_odBoxOk 3
      ⟨333, 335, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_42 :
    m8b_31bbba_odBoxOk 3
      ⟨335, 337, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_43 :
    m8b_31bbba_odBoxOk 3
      ⟨337, 339, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_44 :
    m8b_31bbba_odBoxOk 3
      ⟨339, 341, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_45 :
    m8b_31bbba_odBoxOk 3
      ⟨341, 343, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_46 :
    m8b_31bbba_odBoxOk 3
      ⟨343, 345, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_47 :
    m8b_31bbba_odBoxOk 3
      ⟨345, 347, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_48 :
    m8b_31bbba_odBoxOk 3
      ⟨347, 349, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_49 :
    m8b_31bbba_odBoxOk 3
      ⟨349, 351, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_50 :
    m8b_31bbba_odBoxOk 3
      ⟨351, 353, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_51 :
    m8b_31bbba_odBoxOk 3
      ⟨353, 355, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_52 :
    m8b_31bbba_odBoxOk 3
      ⟨355, 359, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od3_g0_53 :
    m8b_31bbba_odBoxOk 3
      ⟨359, 361, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private def m8b_31bbba_od3_g0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 13, 1, true⟩, ⟨129, 130, 32, 44, 13, 1, true⟩,
   ⟨130, 131, 32, 44, 13, 1, true⟩, ⟨131, 132, 32, 44, 12, 1, true⟩,
   ⟨132, 133, 32, 44, 12, 1, true⟩, ⟨133, 134, 32, 44, 12, 1, true⟩,
   ⟨134, 135, 32, 44, 12, 1, true⟩, ⟨135, 136, 32, 44, 12, 1, true⟩,
   ⟨136, 137, 32, 44, 12, 1, true⟩, ⟨137, 138, 32, 44, 12, 1, true⟩,
   ⟨138, 139, 32, 44, 12, 1, true⟩, ⟨139, 140, 32, 44, 12, 1, true⟩,
   ⟨140, 141, 32, 44, 12, 1, true⟩, ⟨141, 142, 32, 44, 12, 1, true⟩,
   ⟨142, 143, 32, 44, 12, 1, true⟩, ⟨143, 144, 32, 44, 12, 1, true⟩,
   ⟨288, 289, 64, 44, 12, 1, false⟩, ⟨289, 290, 64, 44, 12, 1, false⟩,
   ⟨290, 291, 64, 44, 12, 1, false⟩, ⟨291, 292, 64, 44, 12, 1, false⟩,
   ⟨292, 293, 64, 44, 12, 1, false⟩, ⟨293, 295, 64, 44, 15, 1, false⟩,
   ⟨295, 297, 64, 44, 14, 1, false⟩, ⟨297, 299, 64, 44, 13, 1, false⟩,
   ⟨299, 301, 64, 44, 13, 1, false⟩, ⟨301, 303, 64, 44, 13, 1, false⟩,
   ⟨303, 305, 64, 44, 12, 1, false⟩, ⟨305, 307, 64, 44, 12, 1, false⟩,
   ⟨307, 309, 64, 44, 12, 1, false⟩, ⟨309, 311, 64, 44, 12, 1, false⟩,
   ⟨311, 313, 64, 44, 12, 1, false⟩, ⟨313, 315, 64, 44, 12, 1, false⟩,
   ⟨315, 317, 64, 44, 12, 1, false⟩, ⟨317, 319, 64, 44, 12, 1, false⟩,
   ⟨319, 321, 64, 44, 12, 1, false⟩, ⟨321, 323, 64, 43, 12, 1, false⟩,
   ⟨323, 325, 64, 43, 12, 1, false⟩, ⟨325, 327, 64, 43, 12, 1, false⟩,
   ⟨327, 329, 64, 43, 12, 1, false⟩, ⟨329, 331, 64, 43, 11, 1, false⟩,
   ⟨331, 333, 64, 43, 11, 1, false⟩, ⟨333, 335, 64, 43, 11, 1, false⟩,
   ⟨335, 337, 64, 43, 11, 1, false⟩, ⟨337, 339, 64, 43, 11, 1, false⟩,
   ⟨339, 341, 64, 43, 11, 1, false⟩, ⟨341, 343, 64, 43, 11, 1, false⟩,
   ⟨343, 345, 64, 43, 10, 1, false⟩, ⟨345, 347, 64, 43, 10, 1, false⟩,
   ⟨347, 349, 64, 43, 10, 1, false⟩, ⟨349, 351, 64, 43, 10, 1, false⟩,
   ⟨351, 353, 64, 43, 10, 1, false⟩, ⟨353, 355, 64, 43, 10, 1, false⟩,
   ⟨355, 359, 64, 43, 13, 1, false⟩, ⟨359, 361, 64, 43, 10, 1, false⟩]
private theorem m8b_31bbba_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_31bbba_pPos m8b_31bbba_pNeg m8b_31bbba_pPosCol m8b_31bbba_pNegCol
      4132 4136 10870 10875 8000 3 48 1 361 64 128 32 m8b_31bbba_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od3_g0_53 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_31bbba_od3_g0 :
    OnRect 4132 4136 10870 10875 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_31bbba_alpha 48 1 3
        128 32 361 64) :=
  m8b_31bbba_gOddSeg 3 128 32 (by decide) 361 64 (by decide)
    m8b_31bbba_od3_g0_boxes rfl m8b_31bbba_od3_g0_ok

private theorem m8b_31bbba_od4_g0_0 :
    m8b_31bbba_odBoxOk 4
      ⟨375, 377, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od4_g0_1 :
    m8b_31bbba_odBoxOk 4
      ⟨377, 379, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od4_g0_2 :
    m8b_31bbba_odBoxOk 4
      ⟨379, 381, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od4_g0_3 :
    m8b_31bbba_odBoxOk 4
      ⟨381, 382, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od4_g0_4 :
    m8b_31bbba_odBoxOk 4
      ⟨382, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od4_g0_5 :
    m8b_31bbba_odBoxOk 4
      ⟨383, 384, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od4_g0_6 :
    m8b_31bbba_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od4_g0_7 :
    m8b_31bbba_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od4_g0_8 :
    m8b_31bbba_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od4_g0_9 :
    m8b_31bbba_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od4_g0_10 :
    m8b_31bbba_odBoxOk 4
      ⟨776, 777, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od4_g0_11 :
    m8b_31bbba_odBoxOk 4
      ⟨777, 778, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od4_g0_12 :
    m8b_31bbba_odBoxOk 4
      ⟨778, 779, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od4_g0_13 :
    m8b_31bbba_odBoxOk 4
      ⟨779, 780, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od4_g0_14 :
    m8b_31bbba_odBoxOk 4
      ⟨780, 781, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od4_g0_15 :
    m8b_31bbba_odBoxOk 4
      ⟨781, 782, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od4_g0_16 :
    m8b_31bbba_odBoxOk 4
      ⟨782, 783, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od4_g0_17 :
    m8b_31bbba_odBoxOk 4
      ⟨783, 784, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od4_g0_18 :
    m8b_31bbba_odBoxOk 4
      ⟨784, 785, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od4_g0_19 :
    m8b_31bbba_odBoxOk 4
      ⟨785, 786, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od4_g0_20 :
    m8b_31bbba_odBoxOk 4
      ⟨786, 787, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od4_g0_21 :
    m8b_31bbba_odBoxOk 4
      ⟨787, 788, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od4_g0_22 :
    m8b_31bbba_odBoxOk 4
      ⟨788, 789, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od4_g0_23 :
    m8b_31bbba_odBoxOk 4
      ⟨789, 791, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od4_g0_24 :
    m8b_31bbba_odBoxOk 4
      ⟨791, 793, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od4_g0_25 :
    m8b_31bbba_odBoxOk 4
      ⟨793, 795, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od4_g0_26 :
    m8b_31bbba_odBoxOk 4
      ⟨795, 797, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od4_g0_27 :
    m8b_31bbba_odBoxOk 4
      ⟨797, 799, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od4_g0_28 :
    m8b_31bbba_odBoxOk 4
      ⟨799, 801, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od4_g0_29 :
    m8b_31bbba_odBoxOk 4
      ⟨801, 803, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od4_g0_30 :
    m8b_31bbba_odBoxOk 4
      ⟨803, 807, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od4_g0_31 :
    m8b_31bbba_odBoxOk 4
      ⟨1614, 1621, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od4_g0_32 :
    m8b_31bbba_odBoxOk 4
      ⟨1621, 1628, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private def m8b_31bbba_od4_g0_boxes : List OddFastBox :=
  [⟨375, 377, 64, 43, 11, 1, false⟩, ⟨377, 379, 64, 43, 11, 1, false⟩,
   ⟨379, 381, 64, 43, 12, 1, false⟩, ⟨381, 382, 64, 43, 10, 1, false⟩,
   ⟨382, 383, 64, 43, 11, 1, false⟩, ⟨383, 384, 64, 43, 11, 1, false⟩,
   ⟨384, 385, 64, 42, 11, 1, false⟩, ⟨385, 386, 64, 42, 11, 1, false⟩,
   ⟨386, 387, 64, 42, 12, 1, false⟩, ⟨387, 388, 64, 42, 13, 1, false⟩,
   ⟨776, 777, 128, 42, 12, 1, false⟩, ⟨777, 778, 128, 42, 12, 1, false⟩,
   ⟨778, 779, 128, 42, 13, 1, false⟩, ⟨779, 780, 128, 42, 13, 1, false⟩,
   ⟨780, 781, 128, 42, 14, 1, false⟩, ⟨781, 782, 128, 42, 14, 1, false⟩,
   ⟨782, 783, 128, 42, 15, 1, false⟩, ⟨783, 784, 128, 42, 15, 1, false⟩,
   ⟨784, 785, 128, 42, 14, 1, false⟩, ⟨785, 786, 128, 42, 13, 1, false⟩,
   ⟨786, 787, 128, 42, 13, 1, false⟩, ⟨787, 788, 128, 42, 12, 1, false⟩,
   ⟨788, 789, 128, 42, 12, 1, false⟩, ⟨789, 791, 128, 42, 14, 1, false⟩,
   ⟨791, 793, 128, 42, 12, 1, false⟩, ⟨793, 795, 128, 42, 11, 1, false⟩,
   ⟨795, 797, 128, 42, 11, 1, false⟩, ⟨797, 799, 128, 42, 11, 1, false⟩,
   ⟨799, 801, 128, 42, 11, 1, false⟩, ⟨801, 803, 128, 42, 10, 1, false⟩,
   ⟨803, 807, 128, 42, 12, 1, false⟩, ⟨1614, 1621, 256, 42, 11, 1, false⟩,
   ⟨1621, 1628, 256, 42, 10, 1, false⟩]
private theorem m8b_31bbba_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_31bbba_pPos m8b_31bbba_pNeg m8b_31bbba_pPosCol m8b_31bbba_pNegCol
      4132 4136 10870 10875 8000 4 48 1 1628 256 375 64 m8b_31bbba_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od4_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od4_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od4_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od4_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od4_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od4_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od4_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od4_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od4_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od4_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od4_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od4_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od4_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od4_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od4_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od4_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od4_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od4_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od4_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od4_g0_32 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_31bbba_od4_g0 :
    OnRect 4132 4136 10870 10875 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_31bbba_alpha 48 1 4
        375 64 1628 256) :=
  m8b_31bbba_gOddSeg 4 375 64 (by decide) 1628 256 (by decide)
    m8b_31bbba_od4_g0_boxes rfl m8b_31bbba_od4_g0_ok

private theorem m8b_31bbba_od5_g0_0 :
    m8b_31bbba_odBoxOk 5
      ⟨3435, 3449, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od5_g0_1 :
    m8b_31bbba_odBoxOk 5
      ⟨3449, 3463, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od5_g0_2 :
    m8b_31bbba_odBoxOk 5
      ⟨3463, 3477, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od5_g0_3 :
    m8b_31bbba_odBoxOk 5
      ⟨3477, 3491, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private def m8b_31bbba_od5_g0_boxes : List OddFastBox :=
  [⟨3435, 3449, 512, 42, 10, 1, false⟩, ⟨3449, 3463, 512, 42, 10, 1, false⟩,
   ⟨3463, 3477, 512, 42, 10, 1, false⟩, ⟨3477, 3491, 512, 42, 10, 1, false⟩]
private theorem m8b_31bbba_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_31bbba_pPos m8b_31bbba_pNeg m8b_31bbba_pPosCol m8b_31bbba_pNegCol
      4132 4136 10870 10875 8000 5 48 1 3491 512 3435 512 m8b_31bbba_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od5_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_31bbba_od5_g0 :
    OnRect 4132 4136 10870 10875 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_31bbba_alpha 48 1 5
        3435 512 3491 512) :=
  m8b_31bbba_gOddSeg 5 3435 512 (by decide) 3491 512 (by decide)
    m8b_31bbba_od5_g0_boxes rfl m8b_31bbba_od5_g0_ok

private theorem m8b_31bbba_od6_g0_0 :
    m8b_31bbba_odBoxOk 6
      ⟨3800, 3811, 512, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_g0_1 :
    m8b_31bbba_odBoxOk 6
      ⟨3811, 3822, 512, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_g0_2 :
    m8b_31bbba_odBoxOk 6
      ⟨3822, 3833, 512, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_g0_3 :
    m8b_31bbba_odBoxOk 6
      ⟨3833, 3844, 512, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_g0_4 :
    m8b_31bbba_odBoxOk 6
      ⟨7688, 7699, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_g0_5 :
    m8b_31bbba_odBoxOk 6
      ⟨7699, 7710, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_g0_6 :
    m8b_31bbba_odBoxOk 6
      ⟨7710, 7721, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_g0_7 :
    m8b_31bbba_odBoxOk 6
      ⟨7721, 7732, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_g0_8 :
    m8b_31bbba_odBoxOk 6
      ⟨7732, 7743, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_g0_9 :
    m8b_31bbba_odBoxOk 6
      ⟨7743, 7754, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_g0_10 :
    m8b_31bbba_odBoxOk 6
      ⟨7754, 7765, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_g0_11 :
    m8b_31bbba_odBoxOk 6
      ⟨15530, 15541, 2048, 47, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_g0_12 :
    m8b_31bbba_odBoxOk 6
      ⟨15541, 15552, 2048, 47, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_g0_13 :
    m8b_31bbba_odBoxOk 6
      ⟨15552, 15563, 2048, 47, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_g0_14 :
    m8b_31bbba_odBoxOk 6
      ⟨15563, 15574, 2048, 47, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_g0_15 :
    m8b_31bbba_odBoxOk 6
      ⟨7787, 7798, 1024, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_g0_16 :
    m8b_31bbba_odBoxOk 6
      ⟨7798, 7809, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_g0_17 :
    m8b_31bbba_odBoxOk 6
      ⟨7809, 7820, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_g0_18 :
    m8b_31bbba_odBoxOk 6
      ⟨7820, 7831, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_g0_19 :
    m8b_31bbba_odBoxOk 6
      ⟨7831, 7842, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_g0_20 :
    m8b_31bbba_odBoxOk 6
      ⟨7842, 7853, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_g0_21 :
    m8b_31bbba_odBoxOk 6
      ⟨7853, 7864, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_g0_22 :
    m8b_31bbba_odBoxOk 6
      ⟨7864, 7875, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_g0_23 :
    m8b_31bbba_odBoxOk 6
      ⟨7875, 7897, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_g0_24 :
    m8b_31bbba_odBoxOk 6
      ⟨7897, 7919, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_g0_25 :
    m8b_31bbba_odBoxOk 6
      ⟨15838, 15871, 2048, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_g0_26 :
    m8b_31bbba_odBoxOk 6
      ⟨15871, 15904, 2048, 41, 10, 1, false⟩ = true := by
  decide +kernel
private def m8b_31bbba_od6_g0_boxes : List OddFastBox :=
  [⟨3800, 3811, 512, 41, 10, 1, true⟩, ⟨3811, 3822, 512, 41, 11, 1, true⟩,
   ⟨3822, 3833, 512, 41, 11, 1, true⟩, ⟨3833, 3844, 512, 41, 13, 1, true⟩,
   ⟨7688, 7699, 1024, 41, 11, 1, false⟩, ⟨7699, 7710, 1024, 41, 11, 1, false⟩,
   ⟨7710, 7721, 1024, 41, 11, 1, false⟩, ⟨7721, 7732, 1024, 41, 12, 1, false⟩,
   ⟨7732, 7743, 1024, 41, 12, 1, false⟩, ⟨7743, 7754, 1024, 41, 13, 1, false⟩,
   ⟨7754, 7765, 1024, 41, 14, 1, false⟩, ⟨15530, 15541, 2048, 47, 12, 1, false⟩,
   ⟨15541, 15552, 2048, 47, 12, 1, false⟩, ⟨15552, 15563, 2048, 47, 12, 1, false⟩,
   ⟨15563, 15574, 2048, 47, 12, 1, false⟩, ⟨7787, 7798, 1024, 41, 15, 1, false⟩,
   ⟨7798, 7809, 1024, 41, 13, 1, false⟩, ⟨7809, 7820, 1024, 41, 13, 1, false⟩,
   ⟨7820, 7831, 1024, 41, 12, 1, false⟩, ⟨7831, 7842, 1024, 41, 11, 1, false⟩,
   ⟨7842, 7853, 1024, 41, 11, 1, false⟩, ⟨7853, 7864, 1024, 41, 11, 1, false⟩,
   ⟨7864, 7875, 1024, 41, 11, 1, false⟩, ⟨7875, 7897, 1024, 41, 12, 1, false⟩,
   ⟨7897, 7919, 1024, 41, 11, 1, false⟩, ⟨15838, 15871, 2048, 41, 10, 1, false⟩,
   ⟨15871, 15904, 2048, 41, 10, 1, false⟩]
private theorem m8b_31bbba_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_31bbba_pPos m8b_31bbba_pNeg m8b_31bbba_pPosCol m8b_31bbba_pNegCol
      4132 4136 10870 10875 8000 6 48 1 15904 2048 3800 512 m8b_31bbba_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od6_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od6_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od6_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od6_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od6_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od6_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od6_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od6_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od6_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od6_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od6_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od6_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od6_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od6_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od6_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od6_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od6_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od6_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od6_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od6_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od6_g0_26 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_31bbba_od6_g0 :
    OnRect 4132 4136 10870 10875 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_31bbba_alpha 48 1 6
        3800 512 15904 2048) :=
  m8b_31bbba_gOddSeg 6 3800 512 (by decide) 15904 2048 (by decide)
    m8b_31bbba_od6_g0_boxes rfl m8b_31bbba_od6_g0_ok

private theorem m8b_31bbba_od8_g0_0 :
    m8b_31bbba_odBoxOk 8
      ⟨5199, 5206, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od8_g0_1 :
    m8b_31bbba_odBoxOk 8
      ⟨5206, 5213, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od8_g0_2 :
    m8b_31bbba_odBoxOk 8
      ⟨5213, 5220, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od8_g0_3 :
    m8b_31bbba_odBoxOk 8
      ⟨5220, 5227, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od8_g0_4 :
    m8b_31bbba_odBoxOk 8
      ⟨5227, 5234, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od8_g0_5 :
    m8b_31bbba_odBoxOk 8
      ⟨5234, 5241, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od8_g0_6 :
    m8b_31bbba_odBoxOk 8
      ⟨5241, 5248, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od8_g0_7 :
    m8b_31bbba_odBoxOk 8
      ⟨5248, 5255, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
private def m8b_31bbba_od8_g0_boxes : List OddFastBox :=
  [⟨5199, 5206, 512, 38, 10, 1, false⟩, ⟨5206, 5213, 512, 38, 11, 1, false⟩,
   ⟨5213, 5220, 512, 38, 11, 1, false⟩, ⟨5220, 5227, 512, 38, 11, 1, false⟩,
   ⟨5227, 5234, 512, 38, 11, 1, false⟩, ⟨5234, 5241, 512, 38, 11, 1, false⟩,
   ⟨5241, 5248, 512, 38, 10, 1, false⟩, ⟨5248, 5255, 512, 38, 10, 1, false⟩]
private theorem m8b_31bbba_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_31bbba_pPos m8b_31bbba_pNeg m8b_31bbba_pPosCol m8b_31bbba_pNegCol
      4132 4136 10870 10875 8000 8 48 1 5255 512 5199 512 m8b_31bbba_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od8_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od8_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od8_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od8_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od8_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od8_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_31bbba_od8_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_31bbba_od8_g0 :
    OnRect 4132 4136 10870 10875 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_31bbba_alpha 48 1 8
        5199 512 5255 512) :=
  m8b_31bbba_gOddSeg 8 5199 512 (by decide) 5255 512 (by decide)
    m8b_31bbba_od8_g0_boxes rfl m8b_31bbba_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
