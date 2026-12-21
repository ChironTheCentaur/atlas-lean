/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B14bCore

/-!
# Tile-level gap boxes for `m8b_14b` (windows the parent `pcp028` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m8b_14b_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m8b_14b_m11 m8b_14b_m12 m8b_14b_m22
      m8b_14b_m11Col m8b_14b_m12Col m8b_14b_m22Col
      m8b_14b_hsI m8b_14b_hσI m8b_14b_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1030 1032 2705 2710 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8b_14b_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m8b_14b_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m8b_14b_m11 m8b_14b_m12 m8b_14b_m22
    m8b_14b_m11Col m8b_14b_m12Col m8b_14b_m22Col
    (by decide) (by decide) (by decide) m8b_14b_mat_ok
    m8b_14b_m11Col_ok m8b_14b_m12Col_ok m8b_14b_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m8b_14b_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m8b_14b_pPos m8b_14b_pNeg
      m8b_14b_pPosCol m8b_14b_pNegCol
      1030 1032 2705 2710 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1030 1032 2705 2710 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_14b_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m8b_14b_δ0I.Mem s35_scale
      (((2705 + 2710 - (1030 + 1032) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m8b_14b_hδI.Mem s35_scale
      (((2710 - 2705 + (1032 - 1030) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m8b_14b_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m8b_14b_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m8b_14b_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m8b_14b_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m8b_14b_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m8b_14b_psi_ok
    m8b_14b_pPosCol_ok m8b_14b_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m8b_14b_ev0_g0_0 :
    m8b_14b_evBoxOk 0
      ⟨192, 193, 64, 23, 7, 1⟩ = true := by
  decide +kernel
private def m8b_14b_ev0_g0_boxes : List EvenFastBox :=
  [⟨192, 193, 64, 23, 7, 1⟩]
private theorem m8b_14b_ev0_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m8b_14b_m11 m8b_14b_m12 m8b_14b_m22
      m8b_14b_m11Col m8b_14b_m12Col m8b_14b_m22Col
      m8b_14b_hsI m8b_14b_hσI m8b_14b_heI
      0 48 1 193 64 192 64 m8b_14b_ev0_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev0_g0_0 <|
  checkEvenSegFast_nil (by decide)

private theorem m8b_14b_ev0_g0 :
    OnRect 1030 1032 2705 2710 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8b_14b_alpha 48 1 0
        192 64 193 64) :=
  m8b_14b_gEvenSeg 0 192 64 (by decide) 193 64 (by decide)
    m8b_14b_ev0_g0_boxes rfl m8b_14b_ev0_g0_ok

private theorem m8b_14b_ev2_g0_0 :
    m8b_14b_evBoxOk 2
      ⟨192, 193, 64, 23, 7, 1⟩ = true := by
  decide +kernel
private def m8b_14b_ev2_g0_boxes : List EvenFastBox :=
  [⟨192, 193, 64, 23, 7, 1⟩]
private theorem m8b_14b_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m8b_14b_m11 m8b_14b_m12 m8b_14b_m22
      m8b_14b_m11Col m8b_14b_m12Col m8b_14b_m22Col
      m8b_14b_hsI m8b_14b_hσI m8b_14b_heI
      2 48 1 193 64 192 64 m8b_14b_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev2_g0_0 <|
  checkEvenSegFast_nil (by decide)

private theorem m8b_14b_ev2_g0 :
    OnRect 1030 1032 2705 2710 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8b_14b_alpha 48 1 2
        192 64 193 64) :=
  m8b_14b_gEvenSeg 2 192 64 (by decide) 193 64 (by decide)
    m8b_14b_ev2_g0_boxes rfl m8b_14b_ev2_g0_ok

private theorem m8b_14b_ev2_g1_0 :
    m8b_14b_evBoxOk 2
      ⟨2632, 2637, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev2_g1_1 :
    m8b_14b_evBoxOk 2
      ⟨2637, 2642, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev2_g1_2 :
    m8b_14b_evBoxOk 2
      ⟨2642, 2647, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev2_g1_3 :
    m8b_14b_evBoxOk 2
      ⟨2647, 2652, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev2_g1_4 :
    m8b_14b_evBoxOk 2
      ⟨2652, 2657, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev2_g1_5 :
    m8b_14b_evBoxOk 2
      ⟨2657, 2662, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev2_g1_6 :
    m8b_14b_evBoxOk 2
      ⟨2662, 2667, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev2_g1_7 :
    m8b_14b_evBoxOk 2
      ⟨2667, 2672, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev2_g1_8 :
    m8b_14b_evBoxOk 2
      ⟨2672, 2677, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev2_g1_9 :
    m8b_14b_evBoxOk 2
      ⟨2677, 2682, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev2_g1_10 :
    m8b_14b_evBoxOk 2
      ⟨2682, 2687, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev2_g1_11 :
    m8b_14b_evBoxOk 2
      ⟨2687, 2692, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev2_g1_12 :
    m8b_14b_evBoxOk 2
      ⟨2692, 2697, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev2_g1_13 :
    m8b_14b_evBoxOk 2
      ⟨2697, 2702, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev2_g1_14 :
    m8b_14b_evBoxOk 2
      ⟨2702, 2707, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev2_g1_15 :
    m8b_14b_evBoxOk 2
      ⟨2707, 2712, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev2_g1_16 :
    m8b_14b_evBoxOk 2
      ⟨2712, 2717, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev2_g1_17 :
    m8b_14b_evBoxOk 2
      ⟨2717, 2722, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev2_g1_18 :
    m8b_14b_evBoxOk 2
      ⟨2722, 2727, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev2_g1_19 :
    m8b_14b_evBoxOk 2
      ⟨2727, 2732, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev2_g1_20 :
    m8b_14b_evBoxOk 2
      ⟨2732, 2737, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev2_g1_21 :
    m8b_14b_evBoxOk 2
      ⟨2737, 2742, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev2_g1_22 :
    m8b_14b_evBoxOk 2
      ⟨2742, 2747, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev2_g1_23 :
    m8b_14b_evBoxOk 2
      ⟨2747, 2752, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev2_g1_24 :
    m8b_14b_evBoxOk 2
      ⟨2752, 2757, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev2_g1_25 :
    m8b_14b_evBoxOk 2
      ⟨2757, 2762, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev2_g1_26 :
    m8b_14b_evBoxOk 2
      ⟨2762, 2767, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev2_g1_27 :
    m8b_14b_evBoxOk 2
      ⟨2767, 2772, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev2_g1_28 :
    m8b_14b_evBoxOk 2
      ⟨2772, 2777, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev2_g1_29 :
    m8b_14b_evBoxOk 2
      ⟨2777, 2782, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev2_g1_30 :
    m8b_14b_evBoxOk 2
      ⟨2782, 2787, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev2_g1_31 :
    m8b_14b_evBoxOk 2
      ⟨2787, 2792, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private def m8b_14b_ev2_g1_boxes : List EvenFastBox :=
  [⟨2632, 2637, 512, 22, 7, 1⟩, ⟨2637, 2642, 512, 22, 7, 1⟩, ⟨2642, 2647, 512, 22, 7, 1⟩,
   ⟨2647, 2652, 512, 22, 7, 1⟩, ⟨2652, 2657, 512, 22, 7, 1⟩, ⟨2657, 2662, 512, 22, 7, 1⟩,
   ⟨2662, 2667, 512, 22, 7, 1⟩, ⟨2667, 2672, 512, 22, 7, 1⟩, ⟨2672, 2677, 512, 22, 7, 1⟩,
   ⟨2677, 2682, 512, 22, 7, 1⟩, ⟨2682, 2687, 512, 22, 7, 1⟩, ⟨2687, 2692, 512, 22, 7, 1⟩,
   ⟨2692, 2697, 512, 22, 7, 1⟩, ⟨2697, 2702, 512, 22, 7, 1⟩, ⟨2702, 2707, 512, 22, 7, 1⟩,
   ⟨2707, 2712, 512, 22, 7, 1⟩, ⟨2712, 2717, 512, 22, 7, 1⟩, ⟨2717, 2722, 512, 22, 7, 1⟩,
   ⟨2722, 2727, 512, 22, 7, 1⟩, ⟨2727, 2732, 512, 22, 7, 1⟩, ⟨2732, 2737, 512, 22, 7, 1⟩,
   ⟨2737, 2742, 512, 22, 7, 1⟩, ⟨2742, 2747, 512, 22, 7, 1⟩, ⟨2747, 2752, 512, 22, 7, 1⟩,
   ⟨2752, 2757, 512, 22, 7, 1⟩, ⟨2757, 2762, 512, 22, 7, 1⟩, ⟨2762, 2767, 512, 22, 7, 1⟩,
   ⟨2767, 2772, 512, 22, 7, 1⟩, ⟨2772, 2777, 512, 22, 7, 1⟩, ⟨2777, 2782, 512, 22, 7, 1⟩,
   ⟨2782, 2787, 512, 22, 7, 1⟩, ⟨2787, 2792, 512, 22, 7, 1⟩]
private theorem m8b_14b_ev2_g1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m8b_14b_m11 m8b_14b_m12 m8b_14b_m22
      m8b_14b_m11Col m8b_14b_m12Col m8b_14b_m22Col
      m8b_14b_hsI m8b_14b_hσI m8b_14b_heI
      2 48 1 2792 512 2632 512 m8b_14b_ev2_g1_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev2_g1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev2_g1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev2_g1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev2_g1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev2_g1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev2_g1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev2_g1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev2_g1_7 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev2_g1_8 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev2_g1_9 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev2_g1_10 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev2_g1_11 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev2_g1_12 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev2_g1_13 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev2_g1_14 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev2_g1_15 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev2_g1_16 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev2_g1_17 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev2_g1_18 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev2_g1_19 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev2_g1_20 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev2_g1_21 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev2_g1_22 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev2_g1_23 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev2_g1_24 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev2_g1_25 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev2_g1_26 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev2_g1_27 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev2_g1_28 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev2_g1_29 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev2_g1_30 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev2_g1_31 <|
  checkEvenSegFast_nil (by decide)

private theorem m8b_14b_ev2_g1 :
    OnRect 1030 1032 2705 2710 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8b_14b_alpha 48 1 2
        2632 512 2792 512) :=
  m8b_14b_gEvenSeg 2 2632 512 (by decide) 2792 512 (by decide)
    m8b_14b_ev2_g1_boxes rfl m8b_14b_ev2_g1_ok

private theorem m8b_14b_ev4_g0_0 :
    m8b_14b_evBoxOk 4
      ⟨2683, 2688, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev4_g0_1 :
    m8b_14b_evBoxOk 4
      ⟨2688, 2693, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev4_g0_2 :
    m8b_14b_evBoxOk 4
      ⟨2693, 2698, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev4_g0_3 :
    m8b_14b_evBoxOk 4
      ⟨2698, 2703, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev4_g0_4 :
    m8b_14b_evBoxOk 4
      ⟨2703, 2708, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev4_g0_5 :
    m8b_14b_evBoxOk 4
      ⟨2708, 2713, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev4_g0_6 :
    m8b_14b_evBoxOk 4
      ⟨2713, 2718, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev4_g0_7 :
    m8b_14b_evBoxOk 4
      ⟨2718, 2723, 512, 22, 7, 1⟩ = true := by
  decide +kernel
private def m8b_14b_ev4_g0_boxes : List EvenFastBox :=
  [⟨2683, 2688, 512, 22, 7, 1⟩, ⟨2688, 2693, 512, 22, 7, 1⟩, ⟨2693, 2698, 512, 22, 7, 1⟩,
   ⟨2698, 2703, 512, 22, 7, 1⟩, ⟨2703, 2708, 512, 22, 7, 1⟩, ⟨2708, 2713, 512, 22, 7, 1⟩,
   ⟨2713, 2718, 512, 22, 7, 1⟩, ⟨2718, 2723, 512, 22, 7, 1⟩]
private theorem m8b_14b_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m8b_14b_m11 m8b_14b_m12 m8b_14b_m22
      m8b_14b_m11Col m8b_14b_m12Col m8b_14b_m22Col
      m8b_14b_hsI m8b_14b_hσI m8b_14b_heI
      4 48 1 2723 512 2683 512 m8b_14b_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev4_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev4_g0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev4_g0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev4_g0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev4_g0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev4_g0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev4_g0_7 <|
  checkEvenSegFast_nil (by decide)

private theorem m8b_14b_ev4_g0 :
    OnRect 1030 1032 2705 2710 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8b_14b_alpha 48 1 4
        2683 512 2723 512) :=
  m8b_14b_gEvenSeg 4 2683 512 (by decide) 2723 512 (by decide)
    m8b_14b_ev4_g0_boxes rfl m8b_14b_ev4_g0_ok

private theorem m8b_14b_ev4_g1_0 :
    m8b_14b_evBoxOk 4
      ⟨13480, 13509, 2048, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev4_g1_1 :
    m8b_14b_evBoxOk 4
      ⟨13509, 13538, 2048, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev4_g1_2 :
    m8b_14b_evBoxOk 4
      ⟨13538, 13567, 2048, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev4_g1_3 :
    m8b_14b_evBoxOk 4
      ⟨13567, 13596, 2048, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev4_g1_4 :
    m8b_14b_evBoxOk 4
      ⟨13596, 13625, 2048, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev4_g1_5 :
    m8b_14b_evBoxOk 4
      ⟨13625, 13654, 2048, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev4_g1_6 :
    m8b_14b_evBoxOk 4
      ⟨13654, 13683, 2048, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev4_g1_7 :
    m8b_14b_evBoxOk 4
      ⟨13683, 13712, 2048, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev4_g1_8 :
    m8b_14b_evBoxOk 4
      ⟨13712, 13741, 2048, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev4_g1_9 :
    m8b_14b_evBoxOk 4
      ⟨13741, 13770, 2048, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev4_g1_10 :
    m8b_14b_evBoxOk 4
      ⟨13770, 13799, 2048, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev4_g1_11 :
    m8b_14b_evBoxOk 4
      ⟨13799, 13828, 2048, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev4_g1_12 :
    m8b_14b_evBoxOk 4
      ⟨13828, 13857, 2048, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev4_g1_13 :
    m8b_14b_evBoxOk 4
      ⟨13857, 13886, 2048, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev4_g1_14 :
    m8b_14b_evBoxOk 4
      ⟨13886, 13915, 2048, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev4_g1_15 :
    m8b_14b_evBoxOk 4
      ⟨13915, 13944, 2048, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev4_g1_16 :
    m8b_14b_evBoxOk 4
      ⟨13944, 13973, 2048, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev4_g1_17 :
    m8b_14b_evBoxOk 4
      ⟨13973, 14002, 2048, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev4_g1_18 :
    m8b_14b_evBoxOk 4
      ⟨14002, 14031, 2048, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev4_g1_19 :
    m8b_14b_evBoxOk 4
      ⟨14031, 14060, 2048, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev4_g1_20 :
    m8b_14b_evBoxOk 4
      ⟨14060, 14089, 2048, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev4_g1_21 :
    m8b_14b_evBoxOk 4
      ⟨14089, 14118, 2048, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev4_g1_22 :
    m8b_14b_evBoxOk 4
      ⟨14118, 14147, 2048, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev4_g1_23 :
    m8b_14b_evBoxOk 4
      ⟨14147, 14176, 2048, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev4_g1_24 :
    m8b_14b_evBoxOk 4
      ⟨14176, 14205, 2048, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev4_g1_25 :
    m8b_14b_evBoxOk 4
      ⟨14205, 14234, 2048, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev4_g1_26 :
    m8b_14b_evBoxOk 4
      ⟨14234, 14263, 2048, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev4_g1_27 :
    m8b_14b_evBoxOk 4
      ⟨14263, 14292, 2048, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev4_g1_28 :
    m8b_14b_evBoxOk 4
      ⟨14292, 14321, 2048, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev4_g1_29 :
    m8b_14b_evBoxOk 4
      ⟨14321, 14350, 2048, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev4_g1_30 :
    m8b_14b_evBoxOk 4
      ⟨14350, 14379, 2048, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev4_g1_31 :
    m8b_14b_evBoxOk 4
      ⟨14379, 14408, 2048, 21, 7, 1⟩ = true := by
  decide +kernel
private def m8b_14b_ev4_g1_boxes : List EvenFastBox :=
  [⟨13480, 13509, 2048, 21, 6, 1⟩, ⟨13509, 13538, 2048, 21, 6, 1⟩, ⟨13538, 13567, 2048, 21, 6, 1⟩,
   ⟨13567, 13596, 2048, 21, 7, 1⟩, ⟨13596, 13625, 2048, 21, 7, 1⟩, ⟨13625, 13654, 2048, 21, 7, 1⟩,
   ⟨13654, 13683, 2048, 21, 7, 1⟩, ⟨13683, 13712, 2048, 21, 7, 1⟩, ⟨13712, 13741, 2048, 21, 7, 1⟩,
   ⟨13741, 13770, 2048, 21, 7, 1⟩, ⟨13770, 13799, 2048, 21, 7, 1⟩, ⟨13799, 13828, 2048, 21, 7, 1⟩,
   ⟨13828, 13857, 2048, 21, 7, 1⟩, ⟨13857, 13886, 2048, 21, 7, 1⟩, ⟨13886, 13915, 2048, 21, 7, 1⟩,
   ⟨13915, 13944, 2048, 21, 7, 1⟩, ⟨13944, 13973, 2048, 21, 7, 1⟩, ⟨13973, 14002, 2048, 21, 7, 1⟩,
   ⟨14002, 14031, 2048, 21, 7, 1⟩, ⟨14031, 14060, 2048, 21, 7, 1⟩, ⟨14060, 14089, 2048, 21, 7, 1⟩,
   ⟨14089, 14118, 2048, 21, 7, 1⟩, ⟨14118, 14147, 2048, 21, 7, 1⟩, ⟨14147, 14176, 2048, 21, 7, 1⟩,
   ⟨14176, 14205, 2048, 21, 7, 1⟩, ⟨14205, 14234, 2048, 21, 7, 1⟩, ⟨14234, 14263, 2048, 21, 7, 1⟩,
   ⟨14263, 14292, 2048, 21, 7, 1⟩, ⟨14292, 14321, 2048, 21, 7, 1⟩, ⟨14321, 14350, 2048, 21, 7, 1⟩,
   ⟨14350, 14379, 2048, 21, 7, 1⟩, ⟨14379, 14408, 2048, 21, 7, 1⟩]
private theorem m8b_14b_ev4_g1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m8b_14b_m11 m8b_14b_m12 m8b_14b_m22
      m8b_14b_m11Col m8b_14b_m12Col m8b_14b_m22Col
      m8b_14b_hsI m8b_14b_hσI m8b_14b_heI
      4 48 1 14408 2048 13480 2048 m8b_14b_ev4_g1_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev4_g1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev4_g1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev4_g1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev4_g1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev4_g1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev4_g1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev4_g1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev4_g1_7 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev4_g1_8 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev4_g1_9 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev4_g1_10 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev4_g1_11 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev4_g1_12 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev4_g1_13 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev4_g1_14 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev4_g1_15 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev4_g1_16 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev4_g1_17 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev4_g1_18 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev4_g1_19 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev4_g1_20 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev4_g1_21 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev4_g1_22 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev4_g1_23 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev4_g1_24 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev4_g1_25 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev4_g1_26 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev4_g1_27 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev4_g1_28 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev4_g1_29 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev4_g1_30 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev4_g1_31 <|
  checkEvenSegFast_nil (by decide)

private theorem m8b_14b_ev4_g1 :
    OnRect 1030 1032 2705 2710 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8b_14b_alpha 48 1 4
        13480 2048 14408 2048) :=
  m8b_14b_gEvenSeg 4 13480 2048 (by decide) 14408 2048 (by decide)
    m8b_14b_ev4_g1_boxes rfl m8b_14b_ev4_g1_ok

private theorem m8b_14b_ev6_g0_0 :
    m8b_14b_evBoxOk 6
      ⟨896, 897, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_14b_ev6_g0_1 :
    m8b_14b_evBoxOk 6
      ⟨897, 898, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private def m8b_14b_ev6_g0_boxes : List EvenFastBox :=
  [⟨896, 897, 128, 21, 6, 1⟩, ⟨897, 898, 128, 21, 5, 1⟩]
private theorem m8b_14b_ev6_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m8b_14b_m11 m8b_14b_m12 m8b_14b_m22
      m8b_14b_m11Col m8b_14b_m12Col m8b_14b_m22Col
      m8b_14b_hsI m8b_14b_hσI m8b_14b_heI
      6 48 1 898 128 896 128 m8b_14b_ev6_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev6_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_14b_ev6_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem m8b_14b_ev6_g0 :
    OnRect 1030 1032 2705 2710 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8b_14b_alpha 48 1 6
        896 128 898 128) :=
  m8b_14b_gEvenSeg 6 896 128 (by decide) 898 128 (by decide)
    m8b_14b_ev6_g0_boxes rfl m8b_14b_ev6_g0_ok

private theorem m8b_14b_od0_g0_0 :
    m8b_14b_odBoxOk 0
      ⟨96, 97, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private def m8b_14b_od0_g0_boxes : List OddFastBox :=
  [⟨96, 97, 32, 45, 11, 1, false⟩]
private theorem m8b_14b_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_14b_pPos m8b_14b_pNeg m8b_14b_pPosCol m8b_14b_pNegCol
      1030 1032 2705 2710 2000 0 48 1 97 32 96 32 m8b_14b_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_14b_od0_g0 :
    OnRect 1030 1032 2705 2710 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_14b_alpha 48 1 0
        96 32 97 32) :=
  m8b_14b_gOddSeg 0 96 32 (by decide) 97 32 (by decide)
    m8b_14b_od0_g0_boxes rfl m8b_14b_od0_g0_ok

private theorem m8b_14b_od1_g0_0 :
    m8b_14b_odBoxOk 1
      ⟨128, 129, 64, 46, 12, 1, true⟩ = true := by
  decide +kernel
private def m8b_14b_od1_g0_boxes : List OddFastBox :=
  [⟨128, 129, 64, 46, 12, 1, true⟩]
private theorem m8b_14b_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_14b_pPos m8b_14b_pNeg m8b_14b_pPosCol m8b_14b_pNegCol
      1030 1032 2705 2710 2000 1 48 1 129 64 128 64 m8b_14b_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od1_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_14b_od1_g0 :
    OnRect 1030 1032 2705 2710 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_14b_alpha 48 1 1
        128 64 129 64) :=
  m8b_14b_gOddSeg 1 128 64 (by decide) 129 64 (by decide)
    m8b_14b_od1_g0_boxes rfl m8b_14b_od1_g0_ok

private theorem m8b_14b_od2_g0_0 :
    m8b_14b_odBoxOk 2
      ⟨849, 865, 256, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_1 :
    m8b_14b_odBoxOk 2
      ⟨865, 881, 256, 45, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_2 :
    m8b_14b_odBoxOk 2
      ⟨881, 889, 256, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_3 :
    m8b_14b_odBoxOk 2
      ⟨889, 897, 256, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_4 :
    m8b_14b_odBoxOk 2
      ⟨897, 901, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_5 :
    m8b_14b_odBoxOk 2
      ⟨901, 905, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_6 :
    m8b_14b_odBoxOk 2
      ⟨905, 909, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_7 :
    m8b_14b_odBoxOk 2
      ⟨909, 913, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_8 :
    m8b_14b_odBoxOk 2
      ⟨913, 917, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_9 :
    m8b_14b_odBoxOk 2
      ⟨917, 921, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_10 :
    m8b_14b_odBoxOk 2
      ⟨921, 925, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_11 :
    m8b_14b_odBoxOk 2
      ⟨925, 929, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_12 :
    m8b_14b_odBoxOk 2
      ⟨929, 933, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_13 :
    m8b_14b_odBoxOk 2
      ⟨933, 937, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_14 :
    m8b_14b_odBoxOk 2
      ⟨937, 941, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_15 :
    m8b_14b_odBoxOk 2
      ⟨941, 945, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_16 :
    m8b_14b_odBoxOk 2
      ⟨945, 949, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_17 :
    m8b_14b_odBoxOk 2
      ⟨949, 953, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_18 :
    m8b_14b_odBoxOk 2
      ⟨953, 957, 256, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_19 :
    m8b_14b_odBoxOk 2
      ⟨957, 961, 256, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_20 :
    m8b_14b_odBoxOk 2
      ⟨961, 965, 256, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_21 :
    m8b_14b_odBoxOk 2
      ⟨965, 969, 256, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_22 :
    m8b_14b_odBoxOk 2
      ⟨969, 973, 256, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_23 :
    m8b_14b_odBoxOk 2
      ⟨973, 977, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_24 :
    m8b_14b_odBoxOk 2
      ⟨977, 981, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_25 :
    m8b_14b_odBoxOk 2
      ⟨981, 985, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_26 :
    m8b_14b_odBoxOk 2
      ⟨985, 989, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_27 :
    m8b_14b_odBoxOk 2
      ⟨989, 993, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_28 :
    m8b_14b_odBoxOk 2
      ⟨993, 997, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_29 :
    m8b_14b_odBoxOk 2
      ⟨997, 1001, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_30 :
    m8b_14b_odBoxOk 2
      ⟨1001, 1005, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_31 :
    m8b_14b_odBoxOk 2
      ⟨1005, 1009, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_32 :
    m8b_14b_odBoxOk 2
      ⟨1009, 1013, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_33 :
    m8b_14b_odBoxOk 2
      ⟨1013, 1017, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_34 :
    m8b_14b_odBoxOk 2
      ⟨1017, 1021, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_35 :
    m8b_14b_odBoxOk 2
      ⟨1021, 1025, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_36 :
    m8b_14b_odBoxOk 2
      ⟨1025, 1029, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_37 :
    m8b_14b_odBoxOk 2
      ⟨1029, 1033, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_38 :
    m8b_14b_odBoxOk 2
      ⟨1033, 1037, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_39 :
    m8b_14b_odBoxOk 2
      ⟨1037, 1041, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_40 :
    m8b_14b_odBoxOk 2
      ⟨1041, 1045, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_41 :
    m8b_14b_odBoxOk 2
      ⟨1045, 1049, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_42 :
    m8b_14b_odBoxOk 2
      ⟨1049, 1053, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_43 :
    m8b_14b_odBoxOk 2
      ⟨1053, 1057, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_44 :
    m8b_14b_odBoxOk 2
      ⟨1057, 1061, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_45 :
    m8b_14b_odBoxOk 2
      ⟨1061, 1065, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_46 :
    m8b_14b_odBoxOk 2
      ⟨1065, 1069, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_47 :
    m8b_14b_odBoxOk 2
      ⟨1069, 1073, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_48 :
    m8b_14b_odBoxOk 2
      ⟨1073, 1077, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_49 :
    m8b_14b_odBoxOk 2
      ⟨1077, 1081, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_50 :
    m8b_14b_odBoxOk 2
      ⟨1081, 1085, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_51 :
    m8b_14b_odBoxOk 2
      ⟨1085, 1089, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_52 :
    m8b_14b_odBoxOk 2
      ⟨1089, 1093, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_53 :
    m8b_14b_odBoxOk 2
      ⟨1093, 1097, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_54 :
    m8b_14b_odBoxOk 2
      ⟨1097, 1101, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_55 :
    m8b_14b_odBoxOk 2
      ⟨1101, 1105, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_56 :
    m8b_14b_odBoxOk 2
      ⟨1105, 1109, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_57 :
    m8b_14b_odBoxOk 2
      ⟨1109, 1113, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_58 :
    m8b_14b_odBoxOk 2
      ⟨1113, 1117, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_59 :
    m8b_14b_odBoxOk 2
      ⟨1117, 1121, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_60 :
    m8b_14b_odBoxOk 2
      ⟨1121, 1125, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_61 :
    m8b_14b_odBoxOk 2
      ⟨1125, 1129, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_62 :
    m8b_14b_odBoxOk 2
      ⟨1129, 1133, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_63 :
    m8b_14b_odBoxOk 2
      ⟨1133, 1137, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_64 :
    m8b_14b_odBoxOk 2
      ⟨1137, 1141, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_65 :
    m8b_14b_odBoxOk 2
      ⟨1141, 1145, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_66 :
    m8b_14b_odBoxOk 2
      ⟨1145, 1149, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_67 :
    m8b_14b_odBoxOk 2
      ⟨1149, 1153, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_68 :
    m8b_14b_odBoxOk 2
      ⟨1153, 1157, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_69 :
    m8b_14b_odBoxOk 2
      ⟨1157, 1161, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_70 :
    m8b_14b_odBoxOk 2
      ⟨1161, 1165, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_71 :
    m8b_14b_odBoxOk 2
      ⟨1165, 1169, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_72 :
    m8b_14b_odBoxOk 2
      ⟨1169, 1173, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_73 :
    m8b_14b_odBoxOk 2
      ⟨1173, 1177, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_74 :
    m8b_14b_odBoxOk 2
      ⟨1177, 1181, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_75 :
    m8b_14b_odBoxOk 2
      ⟨1181, 1185, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_76 :
    m8b_14b_odBoxOk 2
      ⟨1185, 1189, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_77 :
    m8b_14b_odBoxOk 2
      ⟨1189, 1193, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_78 :
    m8b_14b_odBoxOk 2
      ⟨1193, 1197, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_79 :
    m8b_14b_odBoxOk 2
      ⟨1197, 1201, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_80 :
    m8b_14b_odBoxOk 2
      ⟨1201, 1205, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_81 :
    m8b_14b_odBoxOk 2
      ⟨1205, 1209, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_82 :
    m8b_14b_odBoxOk 2
      ⟨1209, 1213, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_83 :
    m8b_14b_odBoxOk 2
      ⟨1213, 1217, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_84 :
    m8b_14b_odBoxOk 2
      ⟨1217, 1221, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_85 :
    m8b_14b_odBoxOk 2
      ⟨1221, 1225, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_86 :
    m8b_14b_odBoxOk 2
      ⟨1225, 1229, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_87 :
    m8b_14b_odBoxOk 2
      ⟨1229, 1237, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_88 :
    m8b_14b_odBoxOk 2
      ⟨1237, 1245, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_89 :
    m8b_14b_odBoxOk 2
      ⟨1245, 1253, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_90 :
    m8b_14b_odBoxOk 2
      ⟨1253, 1261, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_91 :
    m8b_14b_odBoxOk 2
      ⟨1261, 1269, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_92 :
    m8b_14b_odBoxOk 2
      ⟨1269, 1277, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_93 :
    m8b_14b_odBoxOk 2
      ⟨1277, 1285, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_94 :
    m8b_14b_odBoxOk 2
      ⟨1285, 1293, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_95 :
    m8b_14b_odBoxOk 2
      ⟨1293, 1301, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_96 :
    m8b_14b_odBoxOk 2
      ⟨1301, 1309, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_97 :
    m8b_14b_odBoxOk 2
      ⟨1309, 1317, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_98 :
    m8b_14b_odBoxOk 2
      ⟨1317, 1325, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_99 :
    m8b_14b_odBoxOk 2
      ⟨1325, 1333, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_100 :
    m8b_14b_odBoxOk 2
      ⟨1333, 1341, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_101 :
    m8b_14b_odBoxOk 2
      ⟨1341, 1349, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_102 :
    m8b_14b_odBoxOk 2
      ⟨1349, 1357, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_103 :
    m8b_14b_odBoxOk 2
      ⟨1357, 1365, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od2_g0_104 :
    m8b_14b_odBoxOk 2
      ⟨1365, 1377, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private def m8b_14b_od2_g0_boxes_c0 : List OddFastBox :=
  [⟨849, 865, 256, 45, 13, 1, true⟩, ⟨865, 881, 256, 45, 14, 4, true⟩,
   ⟨881, 889, 256, 45, 12, 1, true⟩, ⟨889, 897, 256, 45, 12, 1, true⟩,
   ⟨897, 901, 256, 45, 12, 1, false⟩, ⟨901, 905, 256, 45, 12, 1, false⟩,
   ⟨905, 909, 256, 45, 12, 1, false⟩, ⟨909, 913, 256, 45, 13, 1, false⟩,
   ⟨913, 917, 256, 45, 13, 1, false⟩, ⟨917, 921, 256, 45, 13, 1, false⟩,
   ⟨921, 925, 256, 45, 13, 1, false⟩, ⟨925, 929, 256, 45, 13, 1, false⟩,
   ⟨929, 933, 256, 45, 13, 1, false⟩, ⟨933, 937, 256, 45, 13, 1, false⟩,
   ⟨937, 941, 256, 45, 14, 1, false⟩, ⟨941, 945, 256, 45, 14, 1, false⟩,
   ⟨945, 949, 256, 45, 14, 1, false⟩, ⟨949, 953, 256, 45, 14, 1, false⟩,
   ⟨953, 957, 256, 45, 15, 1, false⟩, ⟨957, 961, 256, 45, 15, 1, false⟩,
   ⟨961, 965, 256, 45, 15, 1, false⟩, ⟨965, 969, 256, 45, 15, 1, false⟩,
   ⟨969, 973, 256, 45, 15, 1, false⟩, ⟨973, 977, 256, 45, 14, 1, false⟩,
   ⟨977, 981, 256, 45, 14, 1, false⟩, ⟨981, 985, 256, 45, 14, 1, false⟩,
   ⟨985, 989, 256, 45, 14, 1, false⟩, ⟨989, 993, 256, 45, 14, 1, false⟩,
   ⟨993, 997, 256, 45, 14, 1, false⟩, ⟨997, 1001, 256, 45, 14, 1, false⟩,
   ⟨1001, 1005, 256, 45, 13, 1, false⟩, ⟨1005, 1009, 256, 45, 13, 1, false⟩,
   ⟨1009, 1013, 256, 45, 13, 1, false⟩, ⟨1013, 1017, 256, 45, 13, 1, false⟩,
   ⟨1017, 1021, 256, 45, 13, 1, false⟩, ⟨1021, 1025, 256, 45, 13, 1, false⟩,
   ⟨1025, 1029, 256, 44, 13, 1, false⟩, ⟨1029, 1033, 256, 44, 13, 1, false⟩,
   ⟨1033, 1037, 256, 44, 13, 1, false⟩, ⟨1037, 1041, 256, 44, 13, 1, false⟩,
   ⟨1041, 1045, 256, 44, 13, 1, false⟩, ⟨1045, 1049, 256, 44, 13, 1, false⟩,
   ⟨1049, 1053, 256, 44, 13, 1, false⟩, ⟨1053, 1057, 256, 44, 13, 1, false⟩,
   ⟨1057, 1061, 256, 44, 13, 1, false⟩, ⟨1061, 1065, 256, 44, 13, 1, false⟩,
   ⟨1065, 1069, 256, 44, 13, 1, false⟩, ⟨1069, 1073, 256, 44, 13, 1, false⟩,
   ⟨1073, 1077, 256, 44, 13, 1, false⟩, ⟨1077, 1081, 256, 44, 13, 1, false⟩,
   ⟨1081, 1085, 256, 44, 13, 1, false⟩, ⟨1085, 1089, 256, 44, 13, 1, false⟩,
   ⟨1089, 1093, 256, 44, 13, 1, false⟩, ⟨1093, 1097, 256, 44, 13, 1, false⟩,
   ⟨1097, 1101, 256, 44, 13, 1, false⟩, ⟨1101, 1105, 256, 44, 13, 1, false⟩,
   ⟨1105, 1109, 256, 44, 13, 1, false⟩, ⟨1109, 1113, 256, 44, 13, 1, false⟩,
   ⟨1113, 1117, 256, 44, 13, 1, false⟩, ⟨1117, 1121, 256, 44, 13, 1, false⟩]
private def m8b_14b_od2_g0_boxes_c1 : List OddFastBox :=
  [⟨1121, 1125, 256, 44, 13, 1, false⟩, ⟨1125, 1129, 256, 44, 13, 1, false⟩,
   ⟨1129, 1133, 256, 44, 13, 1, false⟩, ⟨1133, 1137, 256, 44, 13, 1, false⟩,
   ⟨1137, 1141, 256, 44, 13, 1, false⟩, ⟨1141, 1145, 256, 44, 13, 1, false⟩,
   ⟨1145, 1149, 256, 44, 13, 1, false⟩, ⟨1149, 1153, 256, 44, 13, 1, false⟩,
   ⟨1153, 1157, 256, 44, 13, 1, false⟩, ⟨1157, 1161, 256, 44, 13, 1, false⟩,
   ⟨1161, 1165, 256, 44, 13, 1, false⟩, ⟨1165, 1169, 256, 44, 13, 1, false⟩,
   ⟨1169, 1173, 256, 44, 13, 1, false⟩, ⟨1173, 1177, 256, 44, 13, 1, false⟩,
   ⟨1177, 1181, 256, 44, 13, 1, false⟩, ⟨1181, 1185, 256, 44, 13, 1, false⟩,
   ⟨1185, 1189, 256, 44, 13, 1, false⟩, ⟨1189, 1193, 256, 44, 13, 1, false⟩,
   ⟨1193, 1197, 256, 44, 13, 1, false⟩, ⟨1197, 1201, 256, 44, 13, 1, false⟩,
   ⟨1201, 1205, 256, 44, 12, 1, false⟩, ⟨1205, 1209, 256, 44, 12, 1, false⟩,
   ⟨1209, 1213, 256, 44, 12, 1, false⟩, ⟨1213, 1217, 256, 44, 12, 1, false⟩,
   ⟨1217, 1221, 256, 44, 12, 1, false⟩, ⟨1221, 1225, 256, 44, 12, 1, false⟩,
   ⟨1225, 1229, 256, 44, 11, 1, false⟩, ⟨1229, 1237, 256, 44, 15, 1, false⟩,
   ⟨1237, 1245, 256, 44, 13, 1, false⟩, ⟨1245, 1253, 256, 44, 13, 1, false⟩,
   ⟨1253, 1261, 256, 44, 12, 1, false⟩, ⟨1261, 1269, 256, 44, 12, 1, false⟩,
   ⟨1269, 1277, 256, 44, 11, 1, false⟩, ⟨1277, 1285, 256, 44, 11, 1, false⟩,
   ⟨1285, 1293, 256, 43, 11, 1, false⟩, ⟨1293, 1301, 256, 43, 11, 1, false⟩,
   ⟨1301, 1309, 256, 43, 11, 1, false⟩, ⟨1309, 1317, 256, 43, 11, 1, false⟩,
   ⟨1317, 1325, 256, 43, 11, 1, false⟩, ⟨1325, 1333, 256, 43, 11, 1, false⟩,
   ⟨1333, 1341, 256, 43, 11, 1, false⟩, ⟨1341, 1349, 256, 43, 11, 1, false⟩,
   ⟨1349, 1357, 256, 43, 10, 1, false⟩, ⟨1357, 1365, 256, 43, 10, 1, false⟩,
   ⟨1365, 1377, 256, 43, 11, 1, false⟩]
private def m8b_14b_od2_g0_boxes : List OddFastBox :=
  m8b_14b_od2_g0_boxes_c0 ++ m8b_14b_od2_g0_boxes_c1
private theorem m8b_14b_od2_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_14b_pPos m8b_14b_pNeg m8b_14b_pPosCol m8b_14b_pNegCol
      1030 1032 2705 2710 2000 2 48 1 1377 256
      1121 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_14b_pPos m8b_14b_pNeg m8b_14b_pPosCol m8b_14b_pNegCol
      1030 1032 2705 2710 2000 2 48 1 1377 256
      849 256 (m8b_14b_od2_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_59 <|
  hr
private theorem m8b_14b_od2_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_14b_pPos m8b_14b_pNeg m8b_14b_pPosCol m8b_14b_pNegCol
      1030 1032 2705 2710 2000 2 48 1 1377 256
      1121 256 m8b_14b_od2_g0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_83 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_84 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_85 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_86 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_87 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_88 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_89 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_90 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_91 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_92 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_93 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_94 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_95 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_96 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_97 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_98 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_99 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_100 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_101 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_102 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_103 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od2_g0_104 <|
  checkOddSegFast_nil (by decide)
private theorem m8b_14b_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_14b_pPos m8b_14b_pNeg m8b_14b_pPosCol m8b_14b_pNegCol
      1030 1032 2705 2710 2000 2 48 1 1377 256
      849 256 m8b_14b_od2_g0_boxes = true :=
  m8b_14b_od2_g0_ok_s0 <|
  m8b_14b_od2_g0_ok_last

private theorem m8b_14b_od2_g0 :
    OnRect 1030 1032 2705 2710 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_14b_alpha 48 1 2
        849 256 1377 256) :=
  m8b_14b_gOddSeg 2 849 256 (by decide) 1377 256 (by decide)
    m8b_14b_od2_g0_boxes rfl m8b_14b_od2_g0_ok

private theorem m8b_14b_od3_g0_0 :
    m8b_14b_odBoxOk 3
      ⟨128, 129, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_1 :
    m8b_14b_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_2 :
    m8b_14b_odBoxOk 3
      ⟨130, 131, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_3 :
    m8b_14b_odBoxOk 3
      ⟨131, 132, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_4 :
    m8b_14b_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_5 :
    m8b_14b_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_6 :
    m8b_14b_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_7 :
    m8b_14b_odBoxOk 3
      ⟨135, 136, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_8 :
    m8b_14b_odBoxOk 3
      ⟨136, 137, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_9 :
    m8b_14b_odBoxOk 3
      ⟨137, 138, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_10 :
    m8b_14b_odBoxOk 3
      ⟨138, 139, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_11 :
    m8b_14b_odBoxOk 3
      ⟨139, 140, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_12 :
    m8b_14b_odBoxOk 3
      ⟨140, 141, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_13 :
    m8b_14b_odBoxOk 3
      ⟨141, 142, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_14 :
    m8b_14b_odBoxOk 3
      ⟨142, 143, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_15 :
    m8b_14b_odBoxOk 3
      ⟨143, 144, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_16 :
    m8b_14b_odBoxOk 3
      ⟨288, 289, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_17 :
    m8b_14b_odBoxOk 3
      ⟨289, 290, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_18 :
    m8b_14b_odBoxOk 3
      ⟨290, 291, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_19 :
    m8b_14b_odBoxOk 3
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_20 :
    m8b_14b_odBoxOk 3
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_21 :
    m8b_14b_odBoxOk 3
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_22 :
    m8b_14b_odBoxOk 3
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_23 :
    m8b_14b_odBoxOk 3
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_24 :
    m8b_14b_odBoxOk 3
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_25 :
    m8b_14b_odBoxOk 3
      ⟨297, 298, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_26 :
    m8b_14b_odBoxOk 3
      ⟨298, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_27 :
    m8b_14b_odBoxOk 3
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_28 :
    m8b_14b_odBoxOk 3
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_29 :
    m8b_14b_odBoxOk 3
      ⟨301, 303, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_30 :
    m8b_14b_odBoxOk 3
      ⟨303, 305, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_31 :
    m8b_14b_odBoxOk 3
      ⟨305, 307, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_32 :
    m8b_14b_odBoxOk 3
      ⟨307, 309, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_33 :
    m8b_14b_odBoxOk 3
      ⟨309, 311, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_34 :
    m8b_14b_odBoxOk 3
      ⟨311, 313, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_35 :
    m8b_14b_odBoxOk 3
      ⟨313, 315, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_36 :
    m8b_14b_odBoxOk 3
      ⟨315, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_37 :
    m8b_14b_odBoxOk 3
      ⟨317, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_38 :
    m8b_14b_odBoxOk 3
      ⟨319, 321, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_39 :
    m8b_14b_odBoxOk 3
      ⟨321, 323, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_40 :
    m8b_14b_odBoxOk 3
      ⟨323, 325, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_41 :
    m8b_14b_odBoxOk 3
      ⟨325, 327, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_42 :
    m8b_14b_odBoxOk 3
      ⟨327, 329, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_43 :
    m8b_14b_odBoxOk 3
      ⟨329, 331, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_44 :
    m8b_14b_odBoxOk 3
      ⟨331, 333, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_45 :
    m8b_14b_odBoxOk 3
      ⟨333, 335, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_46 :
    m8b_14b_odBoxOk 3
      ⟨335, 337, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_47 :
    m8b_14b_odBoxOk 3
      ⟨337, 339, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_48 :
    m8b_14b_odBoxOk 3
      ⟨339, 341, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_49 :
    m8b_14b_odBoxOk 3
      ⟨341, 343, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_50 :
    m8b_14b_odBoxOk 3
      ⟨343, 345, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_51 :
    m8b_14b_odBoxOk 3
      ⟨345, 347, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_52 :
    m8b_14b_odBoxOk 3
      ⟨347, 349, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_53 :
    m8b_14b_odBoxOk 3
      ⟨349, 351, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_54 :
    m8b_14b_odBoxOk 3
      ⟨351, 353, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_55 :
    m8b_14b_odBoxOk 3
      ⟨353, 355, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_56 :
    m8b_14b_odBoxOk 3
      ⟨355, 359, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od3_g0_57 :
    m8b_14b_odBoxOk 3
      ⟨359, 361, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private def m8b_14b_od3_g0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 13, 1, true⟩, ⟨129, 130, 32, 44, 13, 1, true⟩,
   ⟨130, 131, 32, 44, 13, 1, true⟩, ⟨131, 132, 32, 44, 13, 1, true⟩,
   ⟨132, 133, 32, 44, 13, 1, true⟩, ⟨133, 134, 32, 44, 13, 1, true⟩,
   ⟨134, 135, 32, 44, 13, 1, true⟩, ⟨135, 136, 32, 44, 13, 1, true⟩,
   ⟨136, 137, 32, 44, 13, 1, true⟩, ⟨137, 138, 32, 44, 14, 1, true⟩,
   ⟨138, 139, 32, 44, 14, 1, true⟩, ⟨139, 140, 32, 44, 14, 1, true⟩,
   ⟨140, 141, 32, 44, 14, 1, true⟩, ⟨141, 142, 32, 44, 14, 1, true⟩,
   ⟨142, 143, 32, 44, 14, 1, true⟩, ⟨143, 144, 32, 44, 14, 1, true⟩,
   ⟨288, 289, 64, 44, 12, 1, false⟩, ⟨289, 290, 64, 44, 12, 1, false⟩,
   ⟨290, 291, 64, 44, 12, 1, false⟩, ⟨291, 292, 64, 44, 12, 1, false⟩,
   ⟨292, 293, 64, 44, 12, 1, false⟩, ⟨293, 294, 64, 44, 12, 1, false⟩,
   ⟨294, 295, 64, 44, 12, 1, false⟩, ⟨295, 296, 64, 44, 12, 1, false⟩,
   ⟨296, 297, 64, 44, 12, 1, false⟩, ⟨297, 298, 64, 44, 12, 1, false⟩,
   ⟨298, 299, 64, 44, 12, 1, false⟩, ⟨299, 300, 64, 44, 12, 1, false⟩,
   ⟨300, 301, 64, 44, 12, 1, false⟩, ⟨301, 303, 64, 44, 15, 1, false⟩,
   ⟨303, 305, 64, 44, 14, 1, false⟩, ⟨305, 307, 64, 44, 14, 1, false⟩,
   ⟨307, 309, 64, 44, 13, 1, false⟩, ⟨309, 311, 64, 44, 13, 1, false⟩,
   ⟨311, 313, 64, 44, 13, 1, false⟩, ⟨313, 315, 64, 44, 13, 1, false⟩,
   ⟨315, 317, 64, 44, 12, 1, false⟩, ⟨317, 319, 64, 44, 12, 1, false⟩,
   ⟨319, 321, 64, 44, 12, 1, false⟩, ⟨321, 323, 64, 43, 12, 1, false⟩,
   ⟨323, 325, 64, 43, 12, 1, false⟩, ⟨325, 327, 64, 43, 12, 1, false⟩,
   ⟨327, 329, 64, 43, 12, 1, false⟩, ⟨329, 331, 64, 43, 12, 1, false⟩,
   ⟨331, 333, 64, 43, 12, 1, false⟩, ⟨333, 335, 64, 43, 12, 1, false⟩,
   ⟨335, 337, 64, 43, 11, 1, false⟩, ⟨337, 339, 64, 43, 11, 1, false⟩,
   ⟨339, 341, 64, 43, 11, 1, false⟩, ⟨341, 343, 64, 43, 11, 1, false⟩,
   ⟨343, 345, 64, 43, 11, 1, false⟩, ⟨345, 347, 64, 43, 11, 1, false⟩,
   ⟨347, 349, 64, 43, 10, 1, false⟩, ⟨349, 351, 64, 43, 10, 1, false⟩,
   ⟨351, 353, 64, 43, 10, 1, false⟩, ⟨353, 355, 64, 43, 10, 1, false⟩,
   ⟨355, 359, 64, 43, 13, 1, false⟩, ⟨359, 361, 64, 43, 10, 1, false⟩]
private theorem m8b_14b_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_14b_pPos m8b_14b_pNeg m8b_14b_pPosCol m8b_14b_pNegCol
      1030 1032 2705 2710 2000 3 48 1 361 64 128 32 m8b_14b_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od3_g0_57 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_14b_od3_g0 :
    OnRect 1030 1032 2705 2710 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_14b_alpha 48 1 3
        128 32 361 64) :=
  m8b_14b_gOddSeg 3 128 32 (by decide) 361 64 (by decide)
    m8b_14b_od3_g0_boxes rfl m8b_14b_od3_g0_ok

private theorem m8b_14b_od4_g0_0 :
    m8b_14b_odBoxOk 4
      ⟨375, 377, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_g0_1 :
    m8b_14b_odBoxOk 4
      ⟨377, 379, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_g0_2 :
    m8b_14b_odBoxOk 4
      ⟨379, 381, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_g0_3 :
    m8b_14b_odBoxOk 4
      ⟨381, 382, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_g0_4 :
    m8b_14b_odBoxOk 4
      ⟨382, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_g0_5 :
    m8b_14b_odBoxOk 4
      ⟨383, 384, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_g0_6 :
    m8b_14b_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_g0_7 :
    m8b_14b_odBoxOk 4
      ⟨385, 386, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_g0_8 :
    m8b_14b_odBoxOk 4
      ⟨386, 387, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_g0_9 :
    m8b_14b_odBoxOk 4
      ⟨774, 775, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_g0_10 :
    m8b_14b_odBoxOk 4
      ⟨775, 776, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_g0_11 :
    m8b_14b_odBoxOk 4
      ⟨776, 777, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_g0_12 :
    m8b_14b_odBoxOk 4
      ⟨777, 778, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_g0_13 :
    m8b_14b_odBoxOk 4
      ⟨778, 779, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_g0_14 :
    m8b_14b_odBoxOk 4
      ⟨1558, 1559, 256, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_g0_15 :
    m8b_14b_odBoxOk 4
      ⟨1559, 1560, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_g0_16 :
    m8b_14b_odBoxOk 4
      ⟨1560, 1561, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_g0_17 :
    m8b_14b_odBoxOk 4
      ⟨1561, 1562, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_g0_18 :
    m8b_14b_odBoxOk 4
      ⟨1562, 1563, 256, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_g0_19 :
    m8b_14b_odBoxOk 4
      ⟨1563, 1564, 256, 48, 16, 2, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_g0_20 :
    m8b_14b_odBoxOk 4
      ⟨1564, 1565, 256, 48, 16, 2, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_g0_21 :
    m8b_14b_odBoxOk 4
      ⟨1565, 1566, 256, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_g0_22 :
    m8b_14b_odBoxOk 4
      ⟨1566, 1567, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_g0_23 :
    m8b_14b_odBoxOk 4
      ⟨1567, 1568, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_g0_24 :
    m8b_14b_odBoxOk 4
      ⟨1568, 1569, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_g0_25 :
    m8b_14b_odBoxOk 4
      ⟨1569, 1571, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_g0_26 :
    m8b_14b_odBoxOk 4
      ⟨1571, 1573, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_g0_27 :
    m8b_14b_odBoxOk 4
      ⟨1573, 1575, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_g0_28 :
    m8b_14b_odBoxOk 4
      ⟨1575, 1577, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_g0_29 :
    m8b_14b_odBoxOk 4
      ⟨1577, 1581, 256, 42, 15, 2, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_g0_30 :
    m8b_14b_odBoxOk 4
      ⟨1581, 1585, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_g0_31 :
    m8b_14b_odBoxOk 4
      ⟨1585, 1589, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_g0_32 :
    m8b_14b_odBoxOk 4
      ⟨1589, 1593, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_g0_33 :
    m8b_14b_odBoxOk 4
      ⟨1593, 1597, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_g0_34 :
    m8b_14b_odBoxOk 4
      ⟨1597, 1601, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_g0_35 :
    m8b_14b_odBoxOk 4
      ⟨1601, 1605, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_g0_36 :
    m8b_14b_odBoxOk 4
      ⟨1605, 1613, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_g0_37 :
    m8b_14b_odBoxOk 4
      ⟨3226, 3241, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od4_g0_38 :
    m8b_14b_odBoxOk 4
      ⟨3241, 3256, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private def m8b_14b_od4_g0_boxes : List OddFastBox :=
  [⟨375, 377, 64, 43, 11, 1, false⟩, ⟨377, 379, 64, 43, 11, 1, false⟩,
   ⟨379, 381, 64, 43, 12, 1, false⟩, ⟨381, 382, 64, 43, 11, 1, false⟩,
   ⟨382, 383, 64, 43, 11, 1, false⟩, ⟨383, 384, 64, 43, 11, 1, false⟩,
   ⟨384, 385, 64, 42, 11, 1, false⟩, ⟨385, 386, 64, 42, 12, 1, false⟩,
   ⟨386, 387, 64, 42, 13, 1, false⟩, ⟨774, 775, 128, 42, 12, 1, false⟩,
   ⟨775, 776, 128, 42, 12, 1, false⟩, ⟨776, 777, 128, 42, 13, 1, false⟩,
   ⟨777, 778, 128, 42, 13, 1, false⟩, ⟨778, 779, 128, 42, 14, 1, false⟩,
   ⟨1558, 1559, 256, 48, 13, 1, false⟩, ⟨1559, 1560, 256, 48, 14, 1, false⟩,
   ⟨1560, 1561, 256, 48, 14, 1, false⟩, ⟨1561, 1562, 256, 48, 15, 1, false⟩,
   ⟨1562, 1563, 256, 48, 17, 1, false⟩, ⟨1563, 1564, 256, 48, 16, 2, false⟩,
   ⟨1564, 1565, 256, 48, 16, 2, false⟩, ⟨1565, 1566, 256, 48, 17, 1, false⟩,
   ⟨1566, 1567, 256, 48, 15, 1, false⟩, ⟨1567, 1568, 256, 48, 14, 1, false⟩,
   ⟨1568, 1569, 256, 48, 14, 1, false⟩, ⟨1569, 1571, 256, 42, 15, 1, false⟩,
   ⟨1571, 1573, 256, 42, 13, 1, false⟩, ⟨1573, 1575, 256, 42, 13, 1, false⟩,
   ⟨1575, 1577, 256, 42, 12, 1, false⟩, ⟨1577, 1581, 256, 42, 15, 2, false⟩,
   ⟨1581, 1585, 256, 42, 13, 1, false⟩, ⟨1585, 1589, 256, 42, 12, 1, false⟩,
   ⟨1589, 1593, 256, 42, 11, 1, false⟩, ⟨1593, 1597, 256, 42, 11, 1, false⟩,
   ⟨1597, 1601, 256, 42, 11, 1, false⟩, ⟨1601, 1605, 256, 42, 11, 1, false⟩,
   ⟨1605, 1613, 256, 42, 12, 1, false⟩, ⟨3226, 3241, 512, 42, 11, 1, false⟩,
   ⟨3241, 3256, 512, 42, 11, 1, false⟩]
private theorem m8b_14b_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_14b_pPos m8b_14b_pNeg m8b_14b_pPosCol m8b_14b_pNegCol
      1030 1032 2705 2710 2000 4 48 1 3256 512 375 64 m8b_14b_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od4_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od4_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od4_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od4_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od4_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od4_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od4_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od4_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od4_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od4_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od4_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od4_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od4_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od4_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od4_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od4_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od4_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od4_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od4_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od4_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od4_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od4_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od4_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od4_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od4_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od4_g0_38 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_14b_od4_g0 :
    OnRect 1030 1032 2705 2710 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_14b_alpha 48 1 4
        375 64 3256 512) :=
  m8b_14b_gOddSeg 4 375 64 (by decide) 3256 512 (by decide)
    m8b_14b_od4_g0_boxes rfl m8b_14b_od4_g0_ok

private theorem m8b_14b_od5_g0_0 :
    m8b_14b_odBoxOk 5
      ⟨3435, 3449, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od5_g0_1 :
    m8b_14b_odBoxOk 5
      ⟨3449, 3463, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od5_g0_2 :
    m8b_14b_odBoxOk 5
      ⟨3463, 3477, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od5_g0_3 :
    m8b_14b_odBoxOk 5
      ⟨3477, 3491, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
private def m8b_14b_od5_g0_boxes : List OddFastBox :=
  [⟨3435, 3449, 512, 42, 10, 1, false⟩, ⟨3449, 3463, 512, 42, 10, 1, false⟩,
   ⟨3463, 3477, 512, 42, 10, 1, false⟩, ⟨3477, 3491, 512, 42, 10, 1, false⟩]
private theorem m8b_14b_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_14b_pPos m8b_14b_pNeg m8b_14b_pPosCol m8b_14b_pNegCol
      1030 1032 2705 2710 2000 5 48 1 3491 512 3435 512 m8b_14b_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od5_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_14b_od5_g0 :
    OnRect 1030 1032 2705 2710 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_14b_alpha 48 1 5
        3435 512 3491 512) :=
  m8b_14b_gOddSeg 5 3435 512 (by decide) 3491 512 (by decide)
    m8b_14b_od5_g0_boxes rfl m8b_14b_od5_g0_ok

private theorem m8b_14b_od6_g0_0 :
    m8b_14b_odBoxOk 6
      ⟨3800, 3811, 512, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_14b_od6_g0_1 :
    m8b_14b_odBoxOk 6
      ⟨3811, 3822, 512, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_14b_od6_g0_2 :
    m8b_14b_odBoxOk 6
      ⟨3822, 3833, 512, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_14b_od6_g0_3 :
    m8b_14b_odBoxOk 6
      ⟨3833, 3844, 512, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_14b_od6_g0_4 :
    m8b_14b_odBoxOk 6
      ⟨3844, 3855, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od6_g0_5 :
    m8b_14b_odBoxOk 6
      ⟨3855, 3866, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od6_g0_6 :
    m8b_14b_odBoxOk 6
      ⟨3866, 3877, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od6_g0_7 :
    m8b_14b_odBoxOk 6
      ⟨3877, 3888, 512, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od6_g0_8 :
    m8b_14b_odBoxOk 6
      ⟨3888, 3899, 512, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od6_g0_9 :
    m8b_14b_odBoxOk 6
      ⟨3899, 3910, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od6_g0_10 :
    m8b_14b_odBoxOk 6
      ⟨3910, 3921, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od6_g0_11 :
    m8b_14b_odBoxOk 6
      ⟨3921, 3932, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od6_g0_12 :
    m8b_14b_odBoxOk 6
      ⟨3932, 3943, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od6_g0_13 :
    m8b_14b_odBoxOk 6
      ⟨3943, 3954, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od6_g0_14 :
    m8b_14b_odBoxOk 6
      ⟨3954, 3965, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od6_g0_15 :
    m8b_14b_odBoxOk 6
      ⟨3965, 3976, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private def m8b_14b_od6_g0_boxes : List OddFastBox :=
  [⟨3800, 3811, 512, 41, 10, 1, true⟩, ⟨3811, 3822, 512, 41, 11, 1, true⟩,
   ⟨3822, 3833, 512, 41, 11, 1, true⟩, ⟨3833, 3844, 512, 41, 11, 1, true⟩,
   ⟨3844, 3855, 512, 41, 12, 1, false⟩, ⟨3855, 3866, 512, 41, 13, 1, false⟩,
   ⟨3866, 3877, 512, 41, 13, 1, false⟩, ⟨3877, 3888, 512, 41, 15, 1, false⟩,
   ⟨3888, 3899, 512, 41, 15, 1, false⟩, ⟨3899, 3910, 512, 41, 14, 1, false⟩,
   ⟨3910, 3921, 512, 41, 13, 1, false⟩, ⟨3921, 3932, 512, 41, 12, 1, false⟩,
   ⟨3932, 3943, 512, 41, 11, 1, false⟩, ⟨3943, 3954, 512, 41, 11, 1, false⟩,
   ⟨3954, 3965, 512, 41, 11, 1, false⟩, ⟨3965, 3976, 512, 41, 10, 1, false⟩]
private theorem m8b_14b_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_14b_pPos m8b_14b_pNeg m8b_14b_pPosCol m8b_14b_pNegCol
      1030 1032 2705 2710 2000 6 48 1 3976 512 3800 512 m8b_14b_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od6_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od6_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od6_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od6_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od6_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od6_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od6_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od6_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od6_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od6_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_14b_od6_g0 :
    OnRect 1030 1032 2705 2710 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_14b_alpha 48 1 6
        3800 512 3976 512) :=
  m8b_14b_gOddSeg 6 3800 512 (by decide) 3976 512 (by decide)
    m8b_14b_od6_g0_boxes rfl m8b_14b_od6_g0_ok

private theorem m8b_14b_od8_g0_0 :
    m8b_14b_odBoxOk 8
      ⟨5199, 5206, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od8_g0_1 :
    m8b_14b_odBoxOk 8
      ⟨5206, 5213, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od8_g0_2 :
    m8b_14b_odBoxOk 8
      ⟨5213, 5220, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od8_g0_3 :
    m8b_14b_odBoxOk 8
      ⟨5220, 5227, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od8_g0_4 :
    m8b_14b_odBoxOk 8
      ⟨5227, 5234, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od8_g0_5 :
    m8b_14b_odBoxOk 8
      ⟨5234, 5241, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_14b_od8_g0_6 :
    m8b_14b_odBoxOk 8
      ⟨5241, 5255, 512, 38, 15, 1, false⟩ = true := by
  decide +kernel
private def m8b_14b_od8_g0_boxes : List OddFastBox :=
  [⟨5199, 5206, 512, 38, 9, 1, false⟩, ⟨5206, 5213, 512, 38, 9, 1, false⟩,
   ⟨5213, 5220, 512, 38, 9, 1, false⟩, ⟨5220, 5227, 512, 38, 9, 1, false⟩,
   ⟨5227, 5234, 512, 38, 9, 1, false⟩, ⟨5234, 5241, 512, 38, 9, 1, false⟩,
   ⟨5241, 5255, 512, 38, 15, 1, false⟩]
private theorem m8b_14b_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_14b_pPos m8b_14b_pNeg m8b_14b_pPosCol m8b_14b_pNegCol
      1030 1032 2705 2710 2000 8 48 1 5255 512 5199 512 m8b_14b_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od8_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od8_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od8_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od8_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od8_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_14b_od8_g0_6 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_14b_od8_g0 :
    OnRect 1030 1032 2705 2710 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_14b_alpha 48 1 8
        5199 512 5255 512) :=
  m8b_14b_gOddSeg 8 5199 512 (by decide) 5255 512 (by decide)
    m8b_14b_od8_g0_boxes rfl m8b_14b_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
