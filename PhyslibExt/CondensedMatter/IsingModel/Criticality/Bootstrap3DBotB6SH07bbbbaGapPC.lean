/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07bbbbaCore

/-!
# Tile-level gap boxes for `b6sh_07bbbba` (windows the parent `pcp024` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b6sh_07bbbba_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b6sh_07bbbba_m11 b6sh_07bbbba_m12 b6sh_07bbbba_m22
      b6sh_07bbbba_m11Col b6sh_07bbbba_m12Col b6sh_07bbbba_m22Col
      b6sh_07bbbba_hsI b6sh_07bbbba_hσI b6sh_07bbbba_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 82825 82832 223660 223670 160000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6sh_07bbbba_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6sh_07bbbba_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b6sh_07bbbba_m11 b6sh_07bbbba_m12 b6sh_07bbbba_m22
    b6sh_07bbbba_m11Col b6sh_07bbbba_m12Col b6sh_07bbbba_m22Col
    (by decide) (by decide) (by decide) b6sh_07bbbba_mat_ok
    b6sh_07bbbba_m11Col_ok b6sh_07bbbba_m12Col_ok b6sh_07bbbba_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b6sh_07bbbba_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b6sh_07bbbba_pPos b6sh_07bbbba_pNeg
      b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 82825 82832 223660 223670 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6sh_07bbbba_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b6sh_07bbbba_δ0I.Mem s35_scale
      (((223660 + 223670 - (82825 + 82832) : ℤ) : ℝ) / ((2 * 160000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b6sh_07bbbba_hδI.Mem s35_scale
      (((223670 - 223660 + (82832 - 82825) : ℤ) : ℝ) / ((2 * 160000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6sh_07bbbba_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6sh_07bbbba_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b6sh_07bbbba_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b6sh_07bbbba_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6sh_07bbbba_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b6sh_07bbbba_psi_ok
    b6sh_07bbbba_pPosCol_ok b6sh_07bbbba_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b6sh_07bbbba_ev2_g0_0 :
    b6sh_07bbbba_evBoxOk 2
      ⟨768, 769, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_ev2_g0_1 :
    b6sh_07bbbba_evBoxOk 2
      ⟨769, 771, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_ev2_g0_2 :
    b6sh_07bbbba_evBoxOk 2
      ⟨771, 772, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private def b6sh_07bbbba_ev2_g0_boxes : List EvenFastBox :=
  [⟨768, 769, 256, 27, 8, 1⟩, ⟨769, 771, 256, 23, 7, 1⟩, ⟨771, 772, 256, 27, 6, 1⟩]
private theorem b6sh_07bbbba_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_m11 b6sh_07bbbba_m12 b6sh_07bbbba_m22
      b6sh_07bbbba_m11Col b6sh_07bbbba_m12Col b6sh_07bbbba_m22Col
      b6sh_07bbbba_hsI b6sh_07bbbba_hσI b6sh_07bbbba_heI
      2 48 1 772 256 768 256 b6sh_07bbbba_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b6sh_07bbbba_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b6sh_07bbbba_ev2_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b6sh_07bbbba_ev2_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem b6sh_07bbbba_ev2_g0 :
    OnRect 82825 82832 223660 223670 160000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6sh_07bbbba_alpha 48 1 2
        768 256 772 256) :=
  b6sh_07bbbba_gEvenSeg 2 768 256 (by decide) 772 256 (by decide)
    b6sh_07bbbba_ev2_g0_boxes rfl b6sh_07bbbba_ev2_g0_ok

private theorem b6sh_07bbbba_ev4_g0_0 :
    b6sh_07bbbba_evBoxOk 4
      ⟨1280, 1281, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_ev4_g0_1 :
    b6sh_07bbbba_evBoxOk 4
      ⟨1281, 1282, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_ev4_g0_2 :
    b6sh_07bbbba_evBoxOk 4
      ⟨641, 642, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private def b6sh_07bbbba_ev4_g0_boxes : List EvenFastBox :=
  [⟨1280, 1281, 256, 26, 7, 1⟩, ⟨1281, 1282, 256, 26, 7, 1⟩, ⟨641, 642, 128, 22, 8, 1⟩]
private theorem b6sh_07bbbba_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_m11 b6sh_07bbbba_m12 b6sh_07bbbba_m22
      b6sh_07bbbba_m11Col b6sh_07bbbba_m12Col b6sh_07bbbba_m22Col
      b6sh_07bbbba_hsI b6sh_07bbbba_hσI b6sh_07bbbba_heI
      4 48 1 642 128 1280 256 b6sh_07bbbba_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b6sh_07bbbba_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b6sh_07bbbba_ev4_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b6sh_07bbbba_ev4_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem b6sh_07bbbba_ev4_g0 :
    OnRect 82825 82832 223660 223670 160000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6sh_07bbbba_alpha 48 1 4
        1280 256 642 128) :=
  b6sh_07bbbba_gEvenSeg 4 1280 256 (by decide) 642 128 (by decide)
    b6sh_07bbbba_ev4_g0_boxes rfl b6sh_07bbbba_ev4_g0_ok

private theorem b6sh_07bbbba_od2_g0_0 :
    b6sh_07bbbba_odBoxOk 2
      ⟨4183, 4193, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_g0_1 :
    b6sh_07bbbba_odBoxOk 2
      ⟨4193, 4203, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_g0_2 :
    b6sh_07bbbba_odBoxOk 2
      ⟨4203, 4213, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_g0_3 :
    b6sh_07bbbba_odBoxOk 2
      ⟨4213, 4223, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_g0_4 :
    b6sh_07bbbba_odBoxOk 2
      ⟨4223, 4233, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_g0_5 :
    b6sh_07bbbba_odBoxOk 2
      ⟨4233, 4243, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_g0_6 :
    b6sh_07bbbba_odBoxOk 2
      ⟨4243, 4253, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_g0_7 :
    b6sh_07bbbba_odBoxOk 2
      ⟨4253, 4263, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private def b6sh_07bbbba_od2_g0_boxes : List OddFastBox :=
  [⟨4183, 4193, 1024, 44, 13, 1, false⟩, ⟨4193, 4203, 1024, 44, 13, 1, false⟩,
   ⟨4203, 4213, 1024, 44, 13, 1, false⟩, ⟨4213, 4223, 1024, 44, 13, 1, false⟩,
   ⟨4223, 4233, 1024, 44, 13, 1, false⟩, ⟨4233, 4243, 1024, 44, 13, 1, false⟩,
   ⟨4243, 4253, 1024, 44, 13, 1, false⟩, ⟨4253, 4263, 1024, 44, 13, 1, false⟩]
private theorem b6sh_07bbbba_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 2 48 1 4263 1024 4183 1024 b6sh_07bbbba_od2_g0_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od2_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem b6sh_07bbbba_od2_g0 :
    OnRect 82825 82832 223660 223670 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6sh_07bbbba_alpha 48 1 2
        4183 1024 4263 1024) :=
  b6sh_07bbbba_gOddSeg 2 4183 1024 (by decide) 4263 1024 (by decide)
    b6sh_07bbbba_od2_g0_boxes rfl b6sh_07bbbba_od2_g0_ok

private theorem b6sh_07bbbba_od2_g1_0 :
    b6sh_07bbbba_odBoxOk 2
      ⟨5889, 5901, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_g1_1 :
    b6sh_07bbbba_odBoxOk 2
      ⟨5901, 5913, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_g1_2 :
    b6sh_07bbbba_odBoxOk 2
      ⟨5913, 5925, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_g1_3 :
    b6sh_07bbbba_odBoxOk 2
      ⟨5925, 5937, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_g1_4 :
    b6sh_07bbbba_odBoxOk 2
      ⟨5937, 5949, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_g1_5 :
    b6sh_07bbbba_odBoxOk 2
      ⟨5949, 5961, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_g1_6 :
    b6sh_07bbbba_odBoxOk 2
      ⟨5961, 5973, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od2_g1_7 :
    b6sh_07bbbba_odBoxOk 2
      ⟨5973, 5985, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private def b6sh_07bbbba_od2_g1_boxes : List OddFastBox :=
  [⟨5889, 5901, 1024, 43, 14, 1, false⟩, ⟨5901, 5913, 1024, 43, 14, 1, false⟩,
   ⟨5913, 5925, 1024, 43, 14, 1, false⟩, ⟨5925, 5937, 1024, 43, 14, 1, false⟩,
   ⟨5937, 5949, 1024, 43, 14, 1, false⟩, ⟨5949, 5961, 1024, 43, 14, 1, false⟩,
   ⟨5961, 5973, 1024, 43, 14, 1, false⟩, ⟨5973, 5985, 1024, 43, 14, 1, false⟩]
private theorem b6sh_07bbbba_od2_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 2 48 1 5985 1024 5889 1024 b6sh_07bbbba_od2_g1_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od2_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od2_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od2_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od2_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od2_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od2_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od2_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od2_g1_7 <|
  checkOddSegFast_nil (by decide)

private theorem b6sh_07bbbba_od2_g1 :
    OnRect 82825 82832 223660 223670 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6sh_07bbbba_alpha 48 1 2
        5889 1024 5985 1024) :=
  b6sh_07bbbba_gOddSeg 2 5889 1024 (by decide) 5985 1024 (by decide)
    b6sh_07bbbba_od2_g1_boxes rfl b6sh_07bbbba_od2_g1_ok

private theorem b6sh_07bbbba_od3_g0_0 :
    b6sh_07bbbba_odBoxOk 3
      ⟨4725, 4729, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_g0_1 :
    b6sh_07bbbba_odBoxOk 3
      ⟨4729, 4733, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_g0_2 :
    b6sh_07bbbba_odBoxOk 3
      ⟨4733, 4737, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_g0_3 :
    b6sh_07bbbba_odBoxOk 3
      ⟨4737, 4741, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_g0_4 :
    b6sh_07bbbba_odBoxOk 3
      ⟨4741, 4745, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_g0_5 :
    b6sh_07bbbba_odBoxOk 3
      ⟨4745, 4747, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_g0_6 :
    b6sh_07bbbba_odBoxOk 3
      ⟨4747, 4749, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_g0_7 :
    b6sh_07bbbba_odBoxOk 3
      ⟨4749, 4751, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_g0_8 :
    b6sh_07bbbba_odBoxOk 3
      ⟨4751, 4753, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_g0_9 :
    b6sh_07bbbba_odBoxOk 3
      ⟨4753, 4755, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_g0_10 :
    b6sh_07bbbba_odBoxOk 3
      ⟨4755, 4757, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_g0_11 :
    b6sh_07bbbba_odBoxOk 3
      ⟨4757, 4759, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_g0_12 :
    b6sh_07bbbba_odBoxOk 3
      ⟨4759, 4761, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_g0_13 :
    b6sh_07bbbba_odBoxOk 3
      ⟨4761, 4763, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_g0_14 :
    b6sh_07bbbba_odBoxOk 3
      ⟨4763, 4765, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_g0_15 :
    b6sh_07bbbba_odBoxOk 3
      ⟨4765, 4769, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_g0_16 :
    b6sh_07bbbba_odBoxOk 3
      ⟨4769, 4773, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_g0_17 :
    b6sh_07bbbba_odBoxOk 3
      ⟨4773, 4777, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_g0_18 :
    b6sh_07bbbba_odBoxOk 3
      ⟨4777, 4781, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_g0_19 :
    b6sh_07bbbba_odBoxOk 3
      ⟨4781, 4785, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_g0_20 :
    b6sh_07bbbba_odBoxOk 3
      ⟨4785, 4789, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private def b6sh_07bbbba_od3_g0_boxes : List OddFastBox :=
  [⟨4725, 4729, 1024, 50, 14, 1, false⟩, ⟨4729, 4733, 1024, 50, 15, 1, false⟩,
   ⟨4733, 4737, 1024, 50, 15, 1, false⟩, ⟨4737, 4741, 1024, 50, 16, 1, false⟩,
   ⟨4741, 4745, 1024, 50, 17, 1, false⟩, ⟨4745, 4747, 1024, 50, 16, 1, false⟩,
   ⟨4747, 4749, 1024, 50, 16, 1, false⟩, ⟨4749, 4751, 1024, 50, 16, 1, false⟩,
   ⟨4751, 4753, 1024, 50, 16, 1, false⟩, ⟨4753, 4755, 1024, 50, 16, 1, false⟩,
   ⟨4755, 4757, 1024, 50, 16, 1, false⟩, ⟨4757, 4759, 1024, 50, 16, 1, false⟩,
   ⟨4759, 4761, 1024, 50, 16, 1, false⟩, ⟨4761, 4763, 1024, 50, 16, 1, false⟩,
   ⟨4763, 4765, 1024, 50, 16, 1, false⟩, ⟨4765, 4769, 1024, 50, 18, 1, false⟩,
   ⟨4769, 4773, 1024, 50, 16, 1, false⟩, ⟨4773, 4777, 1024, 50, 16, 1, false⟩,
   ⟨4777, 4781, 1024, 50, 15, 1, false⟩, ⟨4781, 4785, 1024, 50, 15, 1, false⟩,
   ⟨4785, 4789, 1024, 50, 14, 1, false⟩]
private theorem b6sh_07bbbba_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 3 48 1 4789 1024 4725 1024 b6sh_07bbbba_od3_g0_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od3_g0_20 <|
  checkOddSegFast_nil (by decide)

private theorem b6sh_07bbbba_od3_g0 :
    OnRect 82825 82832 223660 223670 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6sh_07bbbba_alpha 48 1 3
        4725 1024 4789 1024) :=
  b6sh_07bbbba_gOddSeg 3 4725 1024 (by decide) 4789 1024 (by decide)
    b6sh_07bbbba_od3_g0_boxes rfl b6sh_07bbbba_od3_g0_ok

private theorem b6sh_07bbbba_od4_g0_0 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1564, 1565, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_g0_1 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1565, 1566, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_g0_2 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1566, 1567, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_g0_3 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1567, 1568, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_g0_4 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1568, 1569, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_g0_5 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1569, 1570, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_g0_6 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1570, 1571, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od4_g0_7 :
    b6sh_07bbbba_odBoxOk 4
      ⟨1571, 1572, 256, 48, 13, 1, false⟩ = true := by
  decide +kernel
private def b6sh_07bbbba_od4_g0_boxes : List OddFastBox :=
  [⟨1564, 1565, 256, 48, 14, 1, false⟩, ⟨1565, 1566, 256, 48, 15, 1, false⟩,
   ⟨1566, 1567, 256, 48, 16, 1, false⟩, ⟨1567, 1568, 256, 48, 16, 1, false⟩,
   ⟨1568, 1569, 256, 48, 16, 1, false⟩, ⟨1569, 1570, 256, 48, 15, 1, false⟩,
   ⟨1570, 1571, 256, 48, 14, 1, false⟩, ⟨1571, 1572, 256, 48, 13, 1, false⟩]
private theorem b6sh_07bbbba_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 4 48 1 1572 256 1564 256 b6sh_07bbbba_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od4_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem b6sh_07bbbba_od4_g0 :
    OnRect 82825 82832 223660 223670 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6sh_07bbbba_alpha 48 1 4
        1564 256 1572 256) :=
  b6sh_07bbbba_gOddSeg 4 1564 256 (by decide) 1572 256 (by decide)
    b6sh_07bbbba_od4_g0_boxes rfl b6sh_07bbbba_od4_g0_ok

private theorem b6sh_07bbbba_od5_g0_0 :
    b6sh_07bbbba_odBoxOk 5
      ⟨6706, 6713, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od5_g0_1 :
    b6sh_07bbbba_odBoxOk 5
      ⟨6713, 6720, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od5_g0_2 :
    b6sh_07bbbba_odBoxOk 5
      ⟨6720, 6727, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od5_g0_3 :
    b6sh_07bbbba_odBoxOk 5
      ⟨6727, 6734, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od5_g0_4 :
    b6sh_07bbbba_odBoxOk 5
      ⟨6734, 6741, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od5_g0_5 :
    b6sh_07bbbba_odBoxOk 5
      ⟨6741, 6748, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od5_g0_6 :
    b6sh_07bbbba_odBoxOk 5
      ⟨6748, 6755, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od5_g0_7 :
    b6sh_07bbbba_odBoxOk 5
      ⟨6755, 6762, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od5_g0_8 :
    b6sh_07bbbba_odBoxOk 5
      ⟨6762, 6769, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od5_g0_9 :
    b6sh_07bbbba_odBoxOk 5
      ⟨6769, 6776, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od5_g0_10 :
    b6sh_07bbbba_odBoxOk 5
      ⟨6776, 6783, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od5_g0_11 :
    b6sh_07bbbba_odBoxOk 5
      ⟨6783, 6790, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od5_g0_12 :
    b6sh_07bbbba_odBoxOk 5
      ⟨6790, 6797, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od5_g0_13 :
    b6sh_07bbbba_odBoxOk 5
      ⟨6797, 6804, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od5_g0_14 :
    b6sh_07bbbba_odBoxOk 5
      ⟨6804, 6811, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od5_g0_15 :
    b6sh_07bbbba_odBoxOk 5
      ⟨6811, 6818, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private def b6sh_07bbbba_od5_g0_boxes : List OddFastBox :=
  [⟨6706, 6713, 1024, 48, 14, 1, false⟩, ⟨6713, 6720, 1024, 48, 14, 1, false⟩,
   ⟨6720, 6727, 1024, 48, 14, 1, false⟩, ⟨6727, 6734, 1024, 48, 14, 1, false⟩,
   ⟨6734, 6741, 1024, 48, 14, 1, false⟩, ⟨6741, 6748, 1024, 48, 14, 1, false⟩,
   ⟨6748, 6755, 1024, 48, 14, 1, false⟩, ⟨6755, 6762, 1024, 48, 14, 1, false⟩,
   ⟨6762, 6769, 1024, 48, 14, 1, false⟩, ⟨6769, 6776, 1024, 48, 14, 1, false⟩,
   ⟨6776, 6783, 1024, 48, 14, 1, false⟩, ⟨6783, 6790, 1024, 48, 14, 1, false⟩,
   ⟨6790, 6797, 1024, 48, 14, 1, false⟩, ⟨6797, 6804, 1024, 48, 14, 1, false⟩,
   ⟨6804, 6811, 1024, 48, 14, 1, false⟩, ⟨6811, 6818, 1024, 48, 14, 1, false⟩]
private theorem b6sh_07bbbba_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 5 48 1 6818 1024 6706 1024 b6sh_07bbbba_od5_g0_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od5_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem b6sh_07bbbba_od5_g0 :
    OnRect 82825 82832 223660 223670 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6sh_07bbbba_alpha 48 1 5
        6706 1024 6818 1024) :=
  b6sh_07bbbba_gOddSeg 5 6706 1024 (by decide) 6818 1024 (by decide)
    b6sh_07bbbba_od5_g0_boxes rfl b6sh_07bbbba_od5_g0_ok

private theorem b6sh_07bbbba_od5_g1_0 :
    b6sh_07bbbba_odBoxOk 5
      ⟨7065, 7072, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od5_g1_1 :
    b6sh_07bbbba_odBoxOk 5
      ⟨7072, 7079, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od5_g1_2 :
    b6sh_07bbbba_odBoxOk 5
      ⟨7079, 7086, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od5_g1_3 :
    b6sh_07bbbba_odBoxOk 5
      ⟨7086, 7093, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od5_g1_4 :
    b6sh_07bbbba_odBoxOk 5
      ⟨7093, 7100, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od5_g1_5 :
    b6sh_07bbbba_odBoxOk 5
      ⟨7100, 7107, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od5_g1_6 :
    b6sh_07bbbba_odBoxOk 5
      ⟨7107, 7114, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od5_g1_7 :
    b6sh_07bbbba_odBoxOk 5
      ⟨7114, 7121, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od5_g1_8 :
    b6sh_07bbbba_odBoxOk 5
      ⟨7121, 7128, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od5_g1_9 :
    b6sh_07bbbba_odBoxOk 5
      ⟨7128, 7135, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od5_g1_10 :
    b6sh_07bbbba_odBoxOk 5
      ⟨7135, 7142, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od5_g1_11 :
    b6sh_07bbbba_odBoxOk 5
      ⟨7142, 7149, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od5_g1_12 :
    b6sh_07bbbba_odBoxOk 5
      ⟨7149, 7156, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od5_g1_13 :
    b6sh_07bbbba_odBoxOk 5
      ⟨7156, 7163, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od5_g1_14 :
    b6sh_07bbbba_odBoxOk 5
      ⟨7163, 7170, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od5_g1_15 :
    b6sh_07bbbba_odBoxOk 5
      ⟨7170, 7177, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
private def b6sh_07bbbba_od5_g1_boxes : List OddFastBox :=
  [⟨7065, 7072, 1024, 48, 13, 1, false⟩, ⟨7072, 7079, 1024, 48, 13, 1, false⟩,
   ⟨7079, 7086, 1024, 48, 13, 1, false⟩, ⟨7086, 7093, 1024, 48, 13, 1, false⟩,
   ⟨7093, 7100, 1024, 48, 13, 1, false⟩, ⟨7100, 7107, 1024, 48, 13, 1, false⟩,
   ⟨7107, 7114, 1024, 48, 13, 1, false⟩, ⟨7114, 7121, 1024, 48, 13, 1, false⟩,
   ⟨7121, 7128, 1024, 48, 13, 1, false⟩, ⟨7128, 7135, 1024, 48, 13, 1, false⟩,
   ⟨7135, 7142, 1024, 48, 13, 1, false⟩, ⟨7142, 7149, 1024, 48, 13, 1, false⟩,
   ⟨7149, 7156, 1024, 48, 13, 1, false⟩, ⟨7156, 7163, 1024, 48, 13, 1, false⟩,
   ⟨7163, 7170, 1024, 48, 13, 1, false⟩, ⟨7170, 7177, 1024, 47, 13, 1, false⟩]
private theorem b6sh_07bbbba_od5_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 5 48 1 7177 1024 7065 1024 b6sh_07bbbba_od5_g1_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od5_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od5_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od5_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od5_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od5_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od5_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od5_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od5_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od5_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od5_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od5_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od5_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od5_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od5_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od5_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od5_g1_15 <|
  checkOddSegFast_nil (by decide)

private theorem b6sh_07bbbba_od5_g1 :
    OnRect 82825 82832 223660 223670 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6sh_07bbbba_alpha 48 1 5
        7065 1024 7177 1024) :=
  b6sh_07bbbba_gOddSeg 5 7065 1024 (by decide) 7177 1024 (by decide)
    b6sh_07bbbba_od5_g1_boxes rfl b6sh_07bbbba_od5_g1_ok

private theorem b6sh_07bbbba_od6_g0_0 :
    b6sh_07bbbba_odBoxOk 6
      ⟨8133, 8137, 1024, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_g0_1 :
    b6sh_07bbbba_odBoxOk 6
      ⟨8137, 8139, 1024, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_g0_2 :
    b6sh_07bbbba_odBoxOk 6
      ⟨8139, 8141, 1024, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_g0_3 :
    b6sh_07bbbba_odBoxOk 6
      ⟨8141, 8143, 1024, 47, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_g0_4 :
    b6sh_07bbbba_odBoxOk 6
      ⟨8143, 8145, 1024, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_g0_5 :
    b6sh_07bbbba_odBoxOk 6
      ⟨8145, 8149, 1024, 47, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_g0_6 :
    b6sh_07bbbba_odBoxOk 6
      ⟨8149, 8153, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_g0_7 :
    b6sh_07bbbba_odBoxOk 6
      ⟨8153, 8161, 1024, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od6_g0_8 :
    b6sh_07bbbba_odBoxOk 6
      ⟨8161, 8165, 1024, 47, 12, 1, false⟩ = true := by
  decide +kernel
private def b6sh_07bbbba_od6_g0_boxes : List OddFastBox :=
  [⟨8133, 8137, 1024, 47, 15, 1, false⟩, ⟨8137, 8139, 1024, 47, 15, 1, false⟩,
   ⟨8139, 8141, 1024, 47, 15, 1, false⟩, ⟨8141, 8143, 1024, 47, 16, 1, false⟩,
   ⟨8143, 8145, 1024, 47, 15, 1, false⟩, ⟨8145, 8149, 1024, 47, 16, 1, false⟩,
   ⟨8149, 8153, 1024, 47, 14, 1, false⟩, ⟨8153, 8161, 1024, 41, 15, 1, false⟩,
   ⟨8161, 8165, 1024, 47, 12, 1, false⟩]
private theorem b6sh_07bbbba_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 6 48 1 8165 1024 8133 1024 b6sh_07bbbba_od6_g0_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od6_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od6_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od6_g0_8 <|
  checkOddSegFast_nil (by decide)

private theorem b6sh_07bbbba_od6_g0 :
    OnRect 82825 82832 223660 223670 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6sh_07bbbba_alpha 48 1 6
        8133 1024 8165 1024) :=
  b6sh_07bbbba_gOddSeg 6 8133 1024 (by decide) 8165 1024 (by decide)
    b6sh_07bbbba_od6_g0_boxes rfl b6sh_07bbbba_od6_g0_ok

private theorem b6sh_07bbbba_od7_g0_0 :
    b6sh_07bbbba_odBoxOk 7
      ⟨4527, 4529, 512, 46, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_g0_1 :
    b6sh_07bbbba_odBoxOk 7
      ⟨4529, 4531, 512, 46, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_g0_2 :
    b6sh_07bbbba_odBoxOk 7
      ⟨4531, 4533, 512, 46, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od7_g0_3 :
    b6sh_07bbbba_odBoxOk 7
      ⟨4533, 4535, 512, 46, 12, 1, false⟩ = true := by
  decide +kernel
private def b6sh_07bbbba_od7_g0_boxes : List OddFastBox :=
  [⟨4527, 4529, 512, 46, 14, 1, false⟩, ⟨4529, 4531, 512, 46, 14, 1, false⟩,
   ⟨4531, 4533, 512, 46, 13, 1, false⟩, ⟨4533, 4535, 512, 46, 12, 1, false⟩]
private theorem b6sh_07bbbba_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 7 48 1 4535 512 4527 512 b6sh_07bbbba_od7_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od7_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od7_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od7_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od7_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b6sh_07bbbba_od7_g0 :
    OnRect 82825 82832 223660 223670 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6sh_07bbbba_alpha 48 1 7
        4527 512 4535 512) :=
  b6sh_07bbbba_gOddSeg 7 4527 512 (by decide) 4535 512 (by decide)
    b6sh_07bbbba_od7_g0_boxes rfl b6sh_07bbbba_od7_g0_ok

private theorem b6sh_07bbbba_od8_g0_0 :
    b6sh_07bbbba_odBoxOk 8
      ⟨10371, 10387, 1024, 38, 13, 1, false⟩ = true := by
  decide +kernel
private def b6sh_07bbbba_od8_g0_boxes : List OddFastBox :=
  [⟨10371, 10387, 1024, 38, 13, 1, false⟩]
private theorem b6sh_07bbbba_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 8 48 1 10387 1024 10371 1024 b6sh_07bbbba_od8_g0_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b6sh_07bbbba_od8_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b6sh_07bbbba_od8_g0 :
    OnRect 82825 82832 223660 223670 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6sh_07bbbba_alpha 48 1 8
        10371 1024 10387 1024) :=
  b6sh_07bbbba_gOddSeg 8 10371 1024 (by decide) 10387 1024 (by decide)
    b6sh_07bbbba_od8_g0_boxes rfl b6sh_07bbbba_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
