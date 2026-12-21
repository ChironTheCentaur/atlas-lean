/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S202Core

/-!
# Tile-level gap boxes for `b6s2_02` (windows the parent `pcp062` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b6s2_02_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b6s2_02_m11 b6s2_02_m12 b6s2_02_m22
      b6s2_02_m11Col b6s2_02_m12Col b6s2_02_m22Col
      b6s2_02_hsI b6s2_02_hσI b6s2_02_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 5170 5177 13950 13955 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6s2_02_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6s2_02_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b6s2_02_m11 b6s2_02_m12 b6s2_02_m22
    b6s2_02_m11Col b6s2_02_m12Col b6s2_02_m22Col
    (by decide) (by decide) (by decide) b6s2_02_mat_ok
    b6s2_02_m11Col_ok b6s2_02_m12Col_ok b6s2_02_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b6s2_02_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b6s2_02_pPos b6s2_02_pNeg
      b6s2_02_pPosCol b6s2_02_pNegCol
      5170 5177 13950 13955 10000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 5170 5177 13950 13955 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6s2_02_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b6s2_02_δ0I.Mem s35_scale
      (((13950 + 13955 - (5170 + 5177) : ℤ) : ℝ) / ((2 * 10000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b6s2_02_hδI.Mem s35_scale
      (((13955 - 13950 + (5177 - 5170) : ℤ) : ℝ) / ((2 * 10000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6s2_02_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6s2_02_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b6s2_02_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b6s2_02_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6s2_02_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b6s2_02_psi_ok
    b6s2_02_pPosCol_ok b6s2_02_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b6s2_02_od0_g0_0 :
    b6s2_02_odBoxOk 0
      ⟨192, 193, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private def b6s2_02_od0_g0_boxes : List OddFastBox :=
  [⟨192, 193, 64, 45, 13, 1, false⟩]
private theorem b6s2_02_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6s2_02_pPos b6s2_02_pNeg b6s2_02_pPosCol b6s2_02_pNegCol
      5170 5177 13950 13955 10000 0 48 1 193 64 192 64 b6s2_02_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b6s2_02_od0_g0 :
    OnRect 5170 5177 13950 13955 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6s2_02_alpha 48 1 0
        192 64 193 64) :=
  b6s2_02_gOddSeg 0 192 64 (by decide) 193 64 (by decide)
    b6s2_02_od0_g0_boxes rfl b6s2_02_od0_g0_ok

private theorem b6s2_02_od1_g0_0 :
    b6s2_02_odBoxOk 1
      ⟨128, 129, 64, 46, 16, 4, true⟩ = true := by
  decide +kernel
private def b6s2_02_od1_g0_boxes : List OddFastBox :=
  [⟨128, 129, 64, 46, 16, 4, true⟩]
private theorem b6s2_02_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6s2_02_pPos b6s2_02_pNeg b6s2_02_pPosCol b6s2_02_pNegCol
      5170 5177 13950 13955 10000 1 48 1 129 64 128 64 b6s2_02_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od1_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b6s2_02_od1_g0 :
    OnRect 5170 5177 13950 13955 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6s2_02_alpha 48 1 1
        128 64 129 64) :=
  b6s2_02_gOddSeg 1 128 64 (by decide) 129 64 (by decide)
    b6s2_02_od1_g0_boxes rfl b6s2_02_od1_g0_ok

private theorem b6s2_02_od2_g0_0 :
    b6s2_02_odBoxOk 2
      ⟨4093, 4107, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od2_g0_1 :
    b6s2_02_odBoxOk 2
      ⟨4107, 4121, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od2_g0_2 :
    b6s2_02_odBoxOk 2
      ⟨4121, 4135, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od2_g0_3 :
    b6s2_02_odBoxOk 2
      ⟨4135, 4149, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od2_g0_4 :
    b6s2_02_odBoxOk 2
      ⟨4149, 4163, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od2_g0_5 :
    b6s2_02_odBoxOk 2
      ⟨4163, 4177, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od2_g0_6 :
    b6s2_02_odBoxOk 2
      ⟨4177, 4191, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od2_g0_7 :
    b6s2_02_odBoxOk 2
      ⟨4191, 4205, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od2_g0_8 :
    b6s2_02_odBoxOk 2
      ⟨4205, 4219, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od2_g0_9 :
    b6s2_02_odBoxOk 2
      ⟨4219, 4233, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od2_g0_10 :
    b6s2_02_odBoxOk 2
      ⟨4233, 4247, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od2_g0_11 :
    b6s2_02_odBoxOk 2
      ⟨4247, 4261, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od2_g0_12 :
    b6s2_02_odBoxOk 2
      ⟨4261, 4275, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od2_g0_13 :
    b6s2_02_odBoxOk 2
      ⟨4275, 4289, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od2_g0_14 :
    b6s2_02_odBoxOk 2
      ⟨4289, 4303, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od2_g0_15 :
    b6s2_02_odBoxOk 2
      ⟨4303, 4317, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private def b6s2_02_od2_g0_boxes : List OddFastBox :=
  [⟨4093, 4107, 1024, 45, 13, 1, false⟩, ⟨4107, 4121, 1024, 44, 13, 1, false⟩,
   ⟨4121, 4135, 1024, 44, 13, 1, false⟩, ⟨4135, 4149, 1024, 44, 13, 1, false⟩,
   ⟨4149, 4163, 1024, 44, 14, 1, false⟩, ⟨4163, 4177, 1024, 44, 14, 1, false⟩,
   ⟨4177, 4191, 1024, 44, 14, 1, false⟩, ⟨4191, 4205, 1024, 44, 14, 1, false⟩,
   ⟨4205, 4219, 1024, 44, 14, 1, false⟩, ⟨4219, 4233, 1024, 44, 14, 1, false⟩,
   ⟨4233, 4247, 1024, 44, 13, 1, false⟩, ⟨4247, 4261, 1024, 44, 13, 1, false⟩,
   ⟨4261, 4275, 1024, 44, 13, 1, false⟩, ⟨4275, 4289, 1024, 44, 13, 1, false⟩,
   ⟨4289, 4303, 1024, 44, 13, 1, false⟩, ⟨4303, 4317, 1024, 44, 13, 1, false⟩]
private theorem b6s2_02_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6s2_02_pPos b6s2_02_pNeg b6s2_02_pPosCol b6s2_02_pNegCol
      5170 5177 13950 13955 10000 2 48 1 4317 1024 4093 1024 b6s2_02_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od2_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem b6s2_02_od2_g0 :
    OnRect 5170 5177 13950 13955 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6s2_02_alpha 48 1 2
        4093 1024 4317 1024) :=
  b6s2_02_gOddSeg 2 4093 1024 (by decide) 4317 1024 (by decide)
    b6s2_02_od2_g0_boxes rfl b6s2_02_od2_g0_ok

private theorem b6s2_02_od2_g1_0 :
    b6s2_02_odBoxOk 2
      ⟨2803, 2811, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od2_g1_1 :
    b6s2_02_odBoxOk 2
      ⟨2811, 2819, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od2_g1_2 :
    b6s2_02_odBoxOk 2
      ⟨2819, 2827, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od2_g1_3 :
    b6s2_02_odBoxOk 2
      ⟨2827, 2835, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od2_g1_4 :
    b6s2_02_odBoxOk 2
      ⟨2835, 2843, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od2_g1_5 :
    b6s2_02_odBoxOk 2
      ⟨2843, 2851, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od2_g1_6 :
    b6s2_02_odBoxOk 2
      ⟨2851, 2859, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od2_g1_7 :
    b6s2_02_odBoxOk 2
      ⟨2859, 2867, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private def b6s2_02_od2_g1_boxes : List OddFastBox :=
  [⟨2803, 2811, 512, 43, 13, 1, false⟩, ⟨2811, 2819, 512, 43, 13, 1, false⟩,
   ⟨2819, 2827, 512, 43, 13, 1, false⟩, ⟨2827, 2835, 512, 43, 13, 1, false⟩,
   ⟨2835, 2843, 512, 43, 13, 1, false⟩, ⟨2843, 2851, 512, 43, 13, 1, false⟩,
   ⟨2851, 2859, 512, 43, 13, 1, false⟩, ⟨2859, 2867, 512, 43, 13, 1, false⟩]
private theorem b6s2_02_od2_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6s2_02_pPos b6s2_02_pNeg b6s2_02_pPosCol b6s2_02_pNegCol
      5170 5177 13950 13955 10000 2 48 1 2867 512 2803 512 b6s2_02_od2_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od2_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od2_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od2_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od2_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od2_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od2_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od2_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od2_g1_7 <|
  checkOddSegFast_nil (by decide)

private theorem b6s2_02_od2_g1 :
    OnRect 5170 5177 13950 13955 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6s2_02_alpha 48 1 2
        2803 512 2867 512) :=
  b6s2_02_gOddSeg 2 2803 512 (by decide) 2867 512 (by decide)
    b6s2_02_od2_g1_boxes rfl b6s2_02_od2_g1_ok

private theorem b6s2_02_od3_g0_0 :
    b6s2_02_odBoxOk 3
      ⟨4651, 4657, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od3_g0_1 :
    b6s2_02_odBoxOk 3
      ⟨4657, 4663, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od3_g0_2 :
    b6s2_02_odBoxOk 3
      ⟨4663, 4669, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od3_g0_3 :
    b6s2_02_odBoxOk 3
      ⟨4669, 4675, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od3_g0_4 :
    b6s2_02_odBoxOk 3
      ⟨4675, 4681, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od3_g0_5 :
    b6s2_02_odBoxOk 3
      ⟨4681, 4687, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od3_g0_6 :
    b6s2_02_odBoxOk 3
      ⟨4687, 4693, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od3_g0_7 :
    b6s2_02_odBoxOk 3
      ⟨4693, 4699, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od3_g0_8 :
    b6s2_02_odBoxOk 3
      ⟨4699, 4705, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od3_g0_9 :
    b6s2_02_odBoxOk 3
      ⟨4705, 4711, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od3_g0_10 :
    b6s2_02_odBoxOk 3
      ⟨4711, 4717, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od3_g0_11 :
    b6s2_02_odBoxOk 3
      ⟨4717, 4723, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od3_g0_12 :
    b6s2_02_odBoxOk 3
      ⟨4723, 4729, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od3_g0_13 :
    b6s2_02_odBoxOk 3
      ⟨4729, 4735, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od3_g0_14 :
    b6s2_02_odBoxOk 3
      ⟨4735, 4741, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od3_g0_15 :
    b6s2_02_odBoxOk 3
      ⟨4741, 4747, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od3_g0_16 :
    b6s2_02_odBoxOk 3
      ⟨4747, 4753, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od3_g0_17 :
    b6s2_02_odBoxOk 3
      ⟨4753, 4759, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od3_g0_18 :
    b6s2_02_odBoxOk 3
      ⟨4759, 4765, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od3_g0_19 :
    b6s2_02_odBoxOk 3
      ⟨4765, 4771, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od3_g0_20 :
    b6s2_02_odBoxOk 3
      ⟨4771, 4777, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od3_g0_21 :
    b6s2_02_odBoxOk 3
      ⟨4777, 4783, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od3_g0_22 :
    b6s2_02_odBoxOk 3
      ⟨4783, 4789, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od3_g0_23 :
    b6s2_02_odBoxOk 3
      ⟨4789, 4795, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od3_g0_24 :
    b6s2_02_odBoxOk 3
      ⟨4795, 4801, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od3_g0_25 :
    b6s2_02_odBoxOk 3
      ⟨4801, 4807, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od3_g0_26 :
    b6s2_02_odBoxOk 3
      ⟨4807, 4819, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od3_g0_27 :
    b6s2_02_odBoxOk 3
      ⟨4819, 4831, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od3_g0_28 :
    b6s2_02_odBoxOk 3
      ⟨4831, 4843, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private def b6s2_02_od3_g0_boxes : List OddFastBox :=
  [⟨4651, 4657, 1024, 50, 14, 1, false⟩, ⟨4657, 4663, 1024, 50, 14, 1, false⟩,
   ⟨4663, 4669, 1024, 50, 14, 1, false⟩, ⟨4669, 4675, 1024, 50, 14, 1, false⟩,
   ⟨4675, 4681, 1024, 50, 14, 1, false⟩, ⟨4681, 4687, 1024, 50, 14, 1, false⟩,
   ⟨4687, 4693, 1024, 50, 14, 1, false⟩, ⟨4693, 4699, 1024, 50, 14, 1, false⟩,
   ⟨4699, 4705, 1024, 50, 14, 1, false⟩, ⟨4705, 4711, 1024, 50, 14, 1, false⟩,
   ⟨4711, 4717, 1024, 50, 14, 1, false⟩, ⟨4717, 4723, 1024, 50, 15, 1, false⟩,
   ⟨4723, 4729, 1024, 50, 15, 1, false⟩, ⟨4729, 4735, 1024, 50, 15, 1, false⟩,
   ⟨4735, 4741, 1024, 50, 15, 1, false⟩, ⟨4741, 4747, 1024, 50, 15, 1, false⟩,
   ⟨4747, 4753, 1024, 50, 15, 1, false⟩, ⟨4753, 4759, 1024, 50, 15, 1, false⟩,
   ⟨4759, 4765, 1024, 50, 15, 1, false⟩, ⟨4765, 4771, 1024, 50, 14, 1, false⟩,
   ⟨4771, 4777, 1024, 50, 14, 1, false⟩, ⟨4777, 4783, 1024, 50, 14, 1, false⟩,
   ⟨4783, 4789, 1024, 50, 14, 1, false⟩, ⟨4789, 4795, 1024, 50, 14, 1, false⟩,
   ⟨4795, 4801, 1024, 50, 14, 1, false⟩, ⟨4801, 4807, 1024, 50, 14, 1, false⟩,
   ⟨4807, 4819, 1024, 44, 16, 1, false⟩, ⟨4819, 4831, 1024, 44, 15, 1, false⟩,
   ⟨4831, 4843, 1024, 44, 14, 1, false⟩]
private theorem b6s2_02_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6s2_02_pPos b6s2_02_pNeg b6s2_02_pPosCol b6s2_02_pNegCol
      5170 5177 13950 13955 10000 3 48 1 4843 1024 4651 1024 b6s2_02_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od3_g0_28 <|
  checkOddSegFast_nil (by decide)

private theorem b6s2_02_od3_g0 :
    OnRect 5170 5177 13950 13955 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6s2_02_alpha 48 1 3
        4651 1024 4843 1024) :=
  b6s2_02_gOddSeg 3 4651 1024 (by decide) 4843 1024 (by decide)
    b6s2_02_od3_g0_boxes rfl b6s2_02_od3_g0_ok

private theorem b6s2_02_od4_g0_0 :
    b6s2_02_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_g0_1 :
    b6s2_02_odBoxOk 4
      ⟨783, 784, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_g0_2 :
    b6s2_02_odBoxOk 4
      ⟨784, 785, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_g0_3 :
    b6s2_02_odBoxOk 4
      ⟨785, 786, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_g0_4 :
    b6s2_02_odBoxOk 4
      ⟨786, 787, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_g0_5 :
    b6s2_02_odBoxOk 4
      ⟨787, 789, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od4_g0_6 :
    b6s2_02_odBoxOk 4
      ⟨789, 790, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def b6s2_02_od4_g0_boxes : List OddFastBox :=
  [⟨782, 783, 128, 42, 13, 1, false⟩, ⟨783, 784, 128, 42, 13, 1, false⟩,
   ⟨784, 785, 128, 42, 13, 1, false⟩, ⟨785, 786, 128, 42, 13, 1, false⟩,
   ⟨786, 787, 128, 42, 13, 1, false⟩, ⟨787, 789, 128, 42, 15, 1, false⟩,
   ⟨789, 790, 128, 42, 12, 1, false⟩]
private theorem b6s2_02_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6s2_02_pPos b6s2_02_pNeg b6s2_02_pPosCol b6s2_02_pNegCol
      5170 5177 13950 13955 10000 4 48 1 790 128 782 128 b6s2_02_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od4_g0_6 <|
  checkOddSegFast_nil (by decide)

private theorem b6s2_02_od4_g0 :
    OnRect 5170 5177 13950 13955 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6s2_02_alpha 48 1 4
        782 128 790 128) :=
  b6s2_02_gOddSeg 4 782 128 (by decide) 790 128 (by decide)
    b6s2_02_od4_g0_boxes rfl b6s2_02_od4_g0_ok

private theorem b6s2_02_od5_g0_0 :
    b6s2_02_odBoxOk 5
      ⟨3318, 3327, 512, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_g0_1 :
    b6s2_02_odBoxOk 5
      ⟨3327, 3336, 512, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_g0_2 :
    b6s2_02_odBoxOk 5
      ⟨6672, 6681, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_g0_3 :
    b6s2_02_odBoxOk 5
      ⟨6681, 6690, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_g0_4 :
    b6s2_02_odBoxOk 5
      ⟨6690, 6699, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_g0_5 :
    b6s2_02_odBoxOk 5
      ⟨6699, 6708, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_g0_6 :
    b6s2_02_odBoxOk 5
      ⟨6708, 6717, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_g0_7 :
    b6s2_02_odBoxOk 5
      ⟨6717, 6726, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_g0_8 :
    b6s2_02_odBoxOk 5
      ⟨6726, 6735, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_g0_9 :
    b6s2_02_odBoxOk 5
      ⟨6735, 6744, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_g0_10 :
    b6s2_02_odBoxOk 5
      ⟨6744, 6753, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_g0_11 :
    b6s2_02_odBoxOk 5
      ⟨6753, 6762, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_g0_12 :
    b6s2_02_odBoxOk 5
      ⟨6762, 6771, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_g0_13 :
    b6s2_02_odBoxOk 5
      ⟨6771, 6780, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def b6s2_02_od5_g0_boxes : List OddFastBox :=
  [⟨3318, 3327, 512, 42, 14, 1, true⟩, ⟨3327, 3336, 512, 42, 14, 1, true⟩,
   ⟨6672, 6681, 1024, 42, 13, 1, false⟩, ⟨6681, 6690, 1024, 42, 13, 1, false⟩,
   ⟨6690, 6699, 1024, 42, 13, 1, false⟩, ⟨6699, 6708, 1024, 42, 12, 1, false⟩,
   ⟨6708, 6717, 1024, 42, 12, 1, false⟩, ⟨6717, 6726, 1024, 42, 12, 1, false⟩,
   ⟨6726, 6735, 1024, 42, 12, 1, false⟩, ⟨6735, 6744, 1024, 42, 12, 1, false⟩,
   ⟨6744, 6753, 1024, 42, 12, 1, false⟩, ⟨6753, 6762, 1024, 42, 12, 1, false⟩,
   ⟨6762, 6771, 1024, 42, 12, 1, false⟩, ⟨6771, 6780, 1024, 42, 12, 1, false⟩]
private theorem b6s2_02_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6s2_02_pPos b6s2_02_pNeg b6s2_02_pPosCol b6s2_02_pNegCol
      5170 5177 13950 13955 10000 5 48 1 6780 1024 3318 512 b6s2_02_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od5_g0_13 <|
  checkOddSegFast_nil (by decide)

private theorem b6s2_02_od5_g0 :
    OnRect 5170 5177 13950 13955 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6s2_02_alpha 48 1 5
        3318 512 6780 1024) :=
  b6s2_02_gOddSeg 5 3318 512 (by decide) 6780 1024 (by decide)
    b6s2_02_od5_g0_boxes rfl b6s2_02_od5_g0_ok

private theorem b6s2_02_od5_g1_0 :
    b6s2_02_odBoxOk 5
      ⟨3513, 3518, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_g1_1 :
    b6s2_02_odBoxOk 5
      ⟨3518, 3523, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_g1_2 :
    b6s2_02_odBoxOk 5
      ⟨3523, 3528, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_g1_3 :
    b6s2_02_odBoxOk 5
      ⟨3528, 3533, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_g1_4 :
    b6s2_02_odBoxOk 5
      ⟨3533, 3538, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_g1_5 :
    b6s2_02_odBoxOk 5
      ⟨3538, 3543, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_g1_6 :
    b6s2_02_odBoxOk 5
      ⟨3543, 3548, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_g1_7 :
    b6s2_02_odBoxOk 5
      ⟨3548, 3553, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_g1_8 :
    b6s2_02_odBoxOk 5
      ⟨3553, 3558, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_g1_9 :
    b6s2_02_odBoxOk 5
      ⟨3558, 3563, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_g1_10 :
    b6s2_02_odBoxOk 5
      ⟨3563, 3568, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_g1_11 :
    b6s2_02_odBoxOk 5
      ⟨3568, 3573, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_g1_12 :
    b6s2_02_odBoxOk 5
      ⟨3573, 3578, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_g1_13 :
    b6s2_02_odBoxOk 5
      ⟨3578, 3583, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_g1_14 :
    b6s2_02_odBoxOk 5
      ⟨3583, 3588, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_g1_15 :
    b6s2_02_odBoxOk 5
      ⟨3588, 3593, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private def b6s2_02_od5_g1_boxes : List OddFastBox :=
  [⟨3513, 3518, 512, 42, 12, 1, false⟩, ⟨3518, 3523, 512, 42, 12, 1, false⟩,
   ⟨3523, 3528, 512, 42, 12, 1, false⟩, ⟨3528, 3533, 512, 42, 12, 1, false⟩,
   ⟨3533, 3538, 512, 42, 12, 1, false⟩, ⟨3538, 3543, 512, 42, 12, 1, false⟩,
   ⟨3543, 3548, 512, 42, 12, 1, false⟩, ⟨3548, 3553, 512, 42, 12, 1, false⟩,
   ⟨3553, 3558, 512, 42, 12, 1, false⟩, ⟨3558, 3563, 512, 42, 12, 1, false⟩,
   ⟨3563, 3568, 512, 42, 12, 1, false⟩, ⟨3568, 3573, 512, 42, 12, 1, false⟩,
   ⟨3573, 3578, 512, 42, 12, 1, false⟩, ⟨3578, 3583, 512, 42, 12, 1, false⟩,
   ⟨3583, 3588, 512, 42, 12, 1, false⟩, ⟨3588, 3593, 512, 41, 12, 1, false⟩]
private theorem b6s2_02_od5_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6s2_02_pPos b6s2_02_pNeg b6s2_02_pPosCol b6s2_02_pNegCol
      5170 5177 13950 13955 10000 5 48 1 3593 512 3513 512 b6s2_02_od5_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od5_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od5_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od5_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od5_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od5_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od5_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od5_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od5_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od5_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od5_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od5_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od5_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od5_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od5_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od5_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od5_g1_15 <|
  checkOddSegFast_nil (by decide)

private theorem b6s2_02_od5_g1 :
    OnRect 5170 5177 13950 13955 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6s2_02_alpha 48 1 5
        3513 512 3593 512) :=
  b6s2_02_gOddSeg 5 3513 512 (by decide) 3593 512 (by decide)
    b6s2_02_od5_g1_boxes rfl b6s2_02_od5_g1_ok

private theorem b6s2_02_od6_g0_0 :
    b6s2_02_odBoxOk 6
      ⟨2015, 2019, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_g0_1 :
    b6s2_02_odBoxOk 6
      ⟨2019, 2023, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private def b6s2_02_od6_g0_boxes : List OddFastBox :=
  [⟨2015, 2019, 256, 41, 12, 1, false⟩, ⟨2019, 2023, 256, 41, 12, 1, false⟩]
private theorem b6s2_02_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6s2_02_pPos b6s2_02_pNeg b6s2_02_pPosCol b6s2_02_pNegCol
      5170 5177 13950 13955 10000 6 48 1 2023 256 2015 256 b6s2_02_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od6_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6s2_02_od6_g0 :
    OnRect 5170 5177 13950 13955 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6s2_02_alpha 48 1 6
        2015 256 2023 256) :=
  b6s2_02_gOddSeg 6 2015 256 (by decide) 2023 256 (by decide)
    b6s2_02_od6_g0_boxes rfl b6s2_02_od6_g0_ok

private theorem b6s2_02_od8_g0_0 :
    b6s2_02_odBoxOk 8
      ⟨10407, 10423, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od8_g0_1 :
    b6s2_02_odBoxOk 8
      ⟨10423, 10439, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
private def b6s2_02_od8_g0_boxes : List OddFastBox :=
  [⟨10407, 10423, 1024, 38, 10, 1, false⟩, ⟨10423, 10439, 1024, 38, 10, 1, false⟩]
private theorem b6s2_02_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6s2_02_pPos b6s2_02_pNeg b6s2_02_pPosCol b6s2_02_pNegCol
      5170 5177 13950 13955 10000 8 48 1 10439 1024 10407 1024 b6s2_02_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6s2_02_od8_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6s2_02_od8_g0 :
    OnRect 5170 5177 13950 13955 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6s2_02_alpha 48 1 8
        10407 1024 10439 1024) :=
  b6s2_02_gOddSeg 8 10407 1024 (by decide) 10439 1024 (by decide)
    b6s2_02_od8_g0_boxes rfl b6s2_02_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
