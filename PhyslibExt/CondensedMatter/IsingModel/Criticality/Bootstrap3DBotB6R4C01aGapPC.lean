/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4C01aCore

/-!
# Tile-level gap boxes for `b6r4c_01a` (windows the parent `pcp049` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b6r4c_01a_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b6r4c_01a_m11 b6r4c_01a_m12 b6r4c_01a_m22
      b6r4c_01a_m11Col b6r4c_01a_m12Col b6r4c_01a_m22Col
      b6r4c_01a_hsI b6r4c_01a_hσI b6r4c_01a_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 20680 20687 55952 55960 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r4c_01a_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6r4c_01a_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b6r4c_01a_m11 b6r4c_01a_m12 b6r4c_01a_m22
    b6r4c_01a_m11Col b6r4c_01a_m12Col b6r4c_01a_m22Col
    (by decide) (by decide) (by decide) b6r4c_01a_mat_ok
    b6r4c_01a_m11Col_ok b6r4c_01a_m12Col_ok b6r4c_01a_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b6r4c_01a_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b6r4c_01a_pPos b6r4c_01a_pNeg
      b6r4c_01a_pPosCol b6r4c_01a_pNegCol
      20680 20687 55952 55960 40000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 20680 20687 55952 55960 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r4c_01a_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b6r4c_01a_δ0I.Mem s35_scale
      (((55952 + 55960 - (20680 + 20687) : ℤ) : ℝ) / ((2 * 40000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b6r4c_01a_hδI.Mem s35_scale
      (((55960 - 55952 + (20687 - 20680) : ℤ) : ℝ) / ((2 * 40000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r4c_01a_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r4c_01a_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b6r4c_01a_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b6r4c_01a_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6r4c_01a_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b6r4c_01a_psi_ok
    b6r4c_01a_pPosCol_ok b6r4c_01a_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b6r4c_01a_ev2_g0_0 :
    b6r4c_01a_evBoxOk 2
      ⟨768, 769, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_ev2_g0_1 :
    b6r4c_01a_evBoxOk 2
      ⟨769, 771, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_ev2_g0_2 :
    b6r4c_01a_evBoxOk 2
      ⟨771, 772, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private def b6r4c_01a_ev2_g0_boxes : List EvenFastBox :=
  [⟨768, 769, 256, 27, 8, 1⟩, ⟨769, 771, 256, 23, 7, 1⟩, ⟨771, 772, 256, 27, 7, 1⟩]
private theorem b6r4c_01a_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b6r4c_01a_m11 b6r4c_01a_m12 b6r4c_01a_m22
      b6r4c_01a_m11Col b6r4c_01a_m12Col b6r4c_01a_m22Col
      b6r4c_01a_hsI b6r4c_01a_hσI b6r4c_01a_heI
      2 48 1 772 256 768 256 b6r4c_01a_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b6r4c_01a_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r4c_01a_ev2_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r4c_01a_ev2_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem b6r4c_01a_ev2_g0 :
    OnRect 20680 20687 55952 55960 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r4c_01a_alpha 48 1 2
        768 256 772 256) :=
  b6r4c_01a_gEvenSeg 2 768 256 (by decide) 772 256 (by decide)
    b6r4c_01a_ev2_g0_boxes rfl b6r4c_01a_ev2_g0_ok

private theorem b6r4c_01a_od0_g0_0 :
    b6r4c_01a_odBoxOk 0
      ⟨6439, 6447, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od0_g0_1 :
    b6r4c_01a_odBoxOk 0
      ⟨6447, 6455, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od0_g0_2 :
    b6r4c_01a_odBoxOk 0
      ⟨6455, 6471, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private def b6r4c_01a_od0_g0_boxes : List OddFastBox :=
  [⟨6439, 6447, 1024, 42, 13, 1, false⟩, ⟨6447, 6455, 1024, 42, 13, 1, false⟩,
   ⟨6455, 6471, 1024, 42, 15, 1, false⟩]
private theorem b6r4c_01a_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r4c_01a_pPos b6r4c_01a_pNeg b6r4c_01a_pPosCol b6r4c_01a_pNegCol
      20680 20687 55952 55960 40000 0 48 1 6471 1024 6439 1024 b6r4c_01a_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od0_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od0_g0_2 <|
  checkOddSegFast_nil (by decide)

private theorem b6r4c_01a_od0_g0 :
    OnRect 20680 20687 55952 55960 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r4c_01a_alpha 48 1 0
        6439 1024 6471 1024) :=
  b6r4c_01a_gOddSeg 0 6439 1024 (by decide) 6471 1024 (by decide)
    b6r4c_01a_od0_g0_boxes rfl b6r4c_01a_od0_g0_ok

private theorem b6r4c_01a_od2_g0_0 :
    b6r4c_01a_odBoxOk 2
      ⟨2097, 2105, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od2_g0_1 :
    b6r4c_01a_odBoxOk 2
      ⟨2105, 2113, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od2_g0_2 :
    b6r4c_01a_odBoxOk 2
      ⟨2113, 2121, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od2_g0_3 :
    b6r4c_01a_odBoxOk 2
      ⟨2121, 2129, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private def b6r4c_01a_od2_g0_boxes : List OddFastBox :=
  [⟨2097, 2105, 512, 44, 15, 1, false⟩, ⟨2105, 2113, 512, 44, 15, 1, false⟩,
   ⟨2113, 2121, 512, 44, 15, 1, false⟩, ⟨2121, 2129, 512, 44, 15, 1, false⟩]
private theorem b6r4c_01a_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r4c_01a_pPos b6r4c_01a_pNeg b6r4c_01a_pPosCol b6r4c_01a_pNegCol
      20680 20687 55952 55960 40000 2 48 1 2129 512 2097 512 b6r4c_01a_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od2_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b6r4c_01a_od2_g0 :
    OnRect 20680 20687 55952 55960 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r4c_01a_alpha 48 1 2
        2097 512 2129 512) :=
  b6r4c_01a_gOddSeg 2 2097 512 (by decide) 2129 512 (by decide)
    b6r4c_01a_od2_g0_boxes rfl b6r4c_01a_od2_g0_ok

private theorem b6r4c_01a_od2_g1_0 :
    b6r4c_01a_odBoxOk 2
      ⟨5909, 5919, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od2_g1_1 :
    b6r4c_01a_odBoxOk 2
      ⟨5919, 5929, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od2_g1_2 :
    b6r4c_01a_odBoxOk 2
      ⟨5929, 5939, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od2_g1_3 :
    b6r4c_01a_odBoxOk 2
      ⟨5939, 5949, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od2_g1_4 :
    b6r4c_01a_odBoxOk 2
      ⟨5949, 5959, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od2_g1_5 :
    b6r4c_01a_odBoxOk 2
      ⟨5959, 5969, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od2_g1_6 :
    b6r4c_01a_odBoxOk 2
      ⟨5969, 5979, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od2_g1_7 :
    b6r4c_01a_odBoxOk 2
      ⟨5979, 5989, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private def b6r4c_01a_od2_g1_boxes : List OddFastBox :=
  [⟨5909, 5919, 1024, 43, 13, 1, false⟩, ⟨5919, 5929, 1024, 43, 13, 1, false⟩,
   ⟨5929, 5939, 1024, 43, 13, 1, false⟩, ⟨5939, 5949, 1024, 43, 13, 1, false⟩,
   ⟨5949, 5959, 1024, 43, 13, 1, false⟩, ⟨5959, 5969, 1024, 43, 13, 1, false⟩,
   ⟨5969, 5979, 1024, 43, 13, 1, false⟩, ⟨5979, 5989, 1024, 43, 13, 1, false⟩]
private theorem b6r4c_01a_od2_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r4c_01a_pPos b6r4c_01a_pNeg b6r4c_01a_pPosCol b6r4c_01a_pNegCol
      20680 20687 55952 55960 40000 2 48 1 5989 1024 5909 1024 b6r4c_01a_od2_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od2_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od2_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od2_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od2_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od2_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od2_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od2_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od2_g1_7 <|
  checkOddSegFast_nil (by decide)

private theorem b6r4c_01a_od2_g1 :
    OnRect 20680 20687 55952 55960 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r4c_01a_alpha 48 1 2
        5909 1024 5989 1024) :=
  b6r4c_01a_gOddSeg 2 5909 1024 (by decide) 5989 1024 (by decide)
    b6r4c_01a_od2_g1_boxes rfl b6r4c_01a_od2_g1_ok

private theorem b6r4c_01a_od3_g0_0 :
    b6r4c_01a_odBoxOk 3
      ⟨2370, 2373, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od3_g0_1 :
    b6r4c_01a_odBoxOk 3
      ⟨2373, 2376, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od3_g0_2 :
    b6r4c_01a_odBoxOk 3
      ⟨2376, 2379, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od3_g0_3 :
    b6r4c_01a_odBoxOk 3
      ⟨2379, 2382, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od3_g0_4 :
    b6r4c_01a_odBoxOk 3
      ⟨2382, 2385, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od3_g0_5 :
    b6r4c_01a_odBoxOk 3
      ⟨2385, 2388, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od3_g0_6 :
    b6r4c_01a_odBoxOk 3
      ⟨2388, 2391, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od3_g0_7 :
    b6r4c_01a_odBoxOk 3
      ⟨2391, 2394, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r4c_01a_od3_g0_boxes : List OddFastBox :=
  [⟨2370, 2373, 512, 50, 14, 1, false⟩, ⟨2373, 2376, 512, 50, 14, 1, false⟩,
   ⟨2376, 2379, 512, 50, 14, 1, false⟩, ⟨2379, 2382, 512, 50, 14, 1, false⟩,
   ⟨2382, 2385, 512, 50, 14, 1, false⟩, ⟨2385, 2388, 512, 50, 14, 1, false⟩,
   ⟨2388, 2391, 512, 50, 14, 1, false⟩, ⟨2391, 2394, 512, 50, 14, 1, false⟩]
private theorem b6r4c_01a_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r4c_01a_pPos b6r4c_01a_pNeg b6r4c_01a_pPosCol b6r4c_01a_pNegCol
      20680 20687 55952 55960 40000 3 48 1 2394 512 2370 512 b6r4c_01a_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od3_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem b6r4c_01a_od3_g0 :
    OnRect 20680 20687 55952 55960 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r4c_01a_alpha 48 1 3
        2370 512 2394 512) :=
  b6r4c_01a_gOddSeg 3 2370 512 (by decide) 2394 512 (by decide)
    b6r4c_01a_od3_g0_boxes rfl b6r4c_01a_od3_g0_ok

private theorem b6r4c_01a_od4_g0_0 :
    b6r4c_01a_odBoxOk 4
      ⟨783, 784, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od4_g0_1 :
    b6r4c_01a_odBoxOk 4
      ⟨784, 785, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r4c_01a_od4_g0_boxes : List OddFastBox :=
  [⟨783, 784, 128, 42, 14, 1, false⟩, ⟨784, 785, 128, 42, 14, 1, false⟩]
private theorem b6r4c_01a_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r4c_01a_pPos b6r4c_01a_pNeg b6r4c_01a_pPosCol b6r4c_01a_pNegCol
      20680 20687 55952 55960 40000 4 48 1 785 128 783 128 b6r4c_01a_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od4_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6r4c_01a_od4_g0 :
    OnRect 20680 20687 55952 55960 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r4c_01a_alpha 48 1 4
        783 128 785 128) :=
  b6r4c_01a_gOddSeg 4 783 128 (by decide) 785 128 (by decide)
    b6r4c_01a_od4_g0_boxes rfl b6r4c_01a_od4_g0_ok

private theorem b6r4c_01a_od5_g0_0 :
    b6r4c_01a_odBoxOk 5
      ⟨6747, 6757, 1024, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od5_g0_1 :
    b6r4c_01a_odBoxOk 5
      ⟨6757, 6767, 1024, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od5_g0_2 :
    b6r4c_01a_odBoxOk 5
      ⟨6767, 6777, 1024, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od5_g0_3 :
    b6r4c_01a_odBoxOk 5
      ⟨6777, 6787, 1024, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od5_g0_4 :
    b6r4c_01a_odBoxOk 5
      ⟨6787, 6797, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od5_g0_5 :
    b6r4c_01a_odBoxOk 5
      ⟨6797, 6807, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od5_g0_6 :
    b6r4c_01a_odBoxOk 5
      ⟨6807, 6817, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od5_g0_7 :
    b6r4c_01a_odBoxOk 5
      ⟨6817, 6827, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private def b6r4c_01a_od5_g0_boxes : List OddFastBox :=
  [⟨6747, 6757, 1024, 42, 16, 1, false⟩, ⟨6757, 6767, 1024, 42, 16, 1, false⟩,
   ⟨6767, 6777, 1024, 42, 16, 1, false⟩, ⟨6777, 6787, 1024, 42, 16, 1, false⟩,
   ⟨6787, 6797, 1024, 42, 15, 1, false⟩, ⟨6797, 6807, 1024, 42, 15, 1, false⟩,
   ⟨6807, 6817, 1024, 42, 15, 1, false⟩, ⟨6817, 6827, 1024, 42, 15, 1, false⟩]
private theorem b6r4c_01a_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r4c_01a_pPos b6r4c_01a_pNeg b6r4c_01a_pPosCol b6r4c_01a_pNegCol
      20680 20687 55952 55960 40000 5 48 1 6827 1024 6747 1024 b6r4c_01a_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od5_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem b6r4c_01a_od5_g0 :
    OnRect 20680 20687 55952 55960 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r4c_01a_alpha 48 1 5
        6747 1024 6827 1024) :=
  b6r4c_01a_gOddSeg 5 6747 1024 (by decide) 6827 1024 (by decide)
    b6r4c_01a_od5_g0_boxes rfl b6r4c_01a_od5_g0_ok

private theorem b6r4c_01a_od5_g1_0 :
    b6r4c_01a_odBoxOk 5
      ⟨3586, 3589, 512, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od5_g1_1 :
    b6r4c_01a_odBoxOk 5
      ⟨3589, 3592, 512, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od5_g1_2 :
    b6r4c_01a_odBoxOk 5
      ⟨3592, 3595, 512, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od5_g1_3 :
    b6r4c_01a_odBoxOk 5
      ⟨3595, 3598, 512, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od5_g1_4 :
    b6r4c_01a_odBoxOk 5
      ⟨3598, 3601, 512, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od5_g1_5 :
    b6r4c_01a_odBoxOk 5
      ⟨3601, 3604, 512, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od5_g1_6 :
    b6r4c_01a_odBoxOk 5
      ⟨3604, 3607, 512, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od5_g1_7 :
    b6r4c_01a_odBoxOk 5
      ⟨3607, 3610, 512, 47, 13, 1, false⟩ = true := by
  decide +kernel
private def b6r4c_01a_od5_g1_boxes : List OddFastBox :=
  [⟨3586, 3589, 512, 47, 13, 1, false⟩, ⟨3589, 3592, 512, 47, 13, 1, false⟩,
   ⟨3592, 3595, 512, 47, 13, 1, false⟩, ⟨3595, 3598, 512, 47, 13, 1, false⟩,
   ⟨3598, 3601, 512, 47, 13, 1, false⟩, ⟨3601, 3604, 512, 47, 13, 1, false⟩,
   ⟨3604, 3607, 512, 47, 13, 1, false⟩, ⟨3607, 3610, 512, 47, 13, 1, false⟩]
private theorem b6r4c_01a_od5_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r4c_01a_pPos b6r4c_01a_pNeg b6r4c_01a_pPosCol b6r4c_01a_pNegCol
      20680 20687 55952 55960 40000 5 48 1 3610 512 3586 512 b6r4c_01a_od5_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od5_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od5_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od5_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od5_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od5_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od5_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od5_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od5_g1_7 <|
  checkOddSegFast_nil (by decide)

private theorem b6r4c_01a_od5_g1 :
    OnRect 20680 20687 55952 55960 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r4c_01a_alpha 48 1 5
        3586 512 3610 512) :=
  b6r4c_01a_gOddSeg 5 3586 512 (by decide) 3610 512 (by decide)
    b6r4c_01a_od5_g1_boxes rfl b6r4c_01a_od5_g1_ok

private theorem b6r4c_01a_od6_g0_0 :
    b6r4c_01a_odBoxOk 6
      ⟨8141, 8149, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od6_g0_1 :
    b6r4c_01a_odBoxOk 6
      ⟨8149, 8157, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private def b6r4c_01a_od6_g0_boxes : List OddFastBox :=
  [⟨8141, 8149, 1024, 41, 13, 1, false⟩, ⟨8149, 8157, 1024, 41, 13, 1, false⟩]
private theorem b6r4c_01a_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r4c_01a_pPos b6r4c_01a_pNeg b6r4c_01a_pPosCol b6r4c_01a_pNegCol
      20680 20687 55952 55960 40000 6 48 1 8157 1024 8141 1024 b6r4c_01a_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od6_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6r4c_01a_od6_g0 :
    OnRect 20680 20687 55952 55960 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r4c_01a_alpha 48 1 6
        8141 1024 8157 1024) :=
  b6r4c_01a_gOddSeg 6 8141 1024 (by decide) 8157 1024 (by decide)
    b6r4c_01a_od6_g0_boxes rfl b6r4c_01a_od6_g0_ok

private theorem b6r4c_01a_od8_g0_0 :
    b6r4c_01a_odBoxOk 8
      ⟨10377, 10393, 1024, 38, 12, 1, false⟩ = true := by
  decide +kernel
private def b6r4c_01a_od8_g0_boxes : List OddFastBox :=
  [⟨10377, 10393, 1024, 38, 12, 1, false⟩]
private theorem b6r4c_01a_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r4c_01a_pPos b6r4c_01a_pNeg b6r4c_01a_pPosCol b6r4c_01a_pNegCol
      20680 20687 55952 55960 40000 8 48 1 10393 1024 10377 1024 b6r4c_01a_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r4c_01a_od8_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b6r4c_01a_od8_g0 :
    OnRect 20680 20687 55952 55960 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r4c_01a_alpha 48 1 8
        10377 1024 10393 1024) :=
  b6r4c_01a_gOddSeg 8 10377 1024 (by decide) 10393 1024 (by decide)
    b6r4c_01a_od8_g0_boxes rfl b6r4c_01a_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
