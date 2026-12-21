/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5CX00aCore

/-!
# Tile-level gap boxes for `b6r5cx_00a` (windows the parent `pcp003` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b6r5cx_00a_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b6r5cx_00a_m11 b6r5cx_00a_m12 b6r5cx_00a_m22
      b6r5cx_00a_m11Col b6r5cx_00a_m12Col b6r5cx_00a_m22Col
      b6r5cx_00a_hsI b6r5cx_00a_hσI b6r5cx_00a_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 20680 20687 55968 55972 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r5cx_00a_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6r5cx_00a_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b6r5cx_00a_m11 b6r5cx_00a_m12 b6r5cx_00a_m22
    b6r5cx_00a_m11Col b6r5cx_00a_m12Col b6r5cx_00a_m22Col
    (by decide) (by decide) (by decide) b6r5cx_00a_mat_ok
    b6r5cx_00a_m11Col_ok b6r5cx_00a_m12Col_ok b6r5cx_00a_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b6r5cx_00a_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b6r5cx_00a_pPos b6r5cx_00a_pNeg
      b6r5cx_00a_pPosCol b6r5cx_00a_pNegCol
      20680 20687 55968 55972 40000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 20680 20687 55968 55972 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r5cx_00a_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b6r5cx_00a_δ0I.Mem s35_scale
      (((55968 + 55972 - (20680 + 20687) : ℤ) : ℝ) / ((2 * 40000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b6r5cx_00a_hδI.Mem s35_scale
      (((55972 - 55968 + (20687 - 20680) : ℤ) : ℝ) / ((2 * 40000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r5cx_00a_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r5cx_00a_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b6r5cx_00a_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b6r5cx_00a_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6r5cx_00a_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b6r5cx_00a_psi_ok
    b6r5cx_00a_pPosCol_ok b6r5cx_00a_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b6r5cx_00a_ev2_g0_0 :
    b6r5cx_00a_evBoxOk 2
      ⟨768, 769, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r5cx_00a_ev2_g0_1 :
    b6r5cx_00a_evBoxOk 2
      ⟨769, 771, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r5cx_00a_ev2_g0_2 :
    b6r5cx_00a_evBoxOk 2
      ⟨771, 772, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private def b6r5cx_00a_ev2_g0_boxes : List EvenFastBox :=
  [⟨768, 769, 256, 27, 8, 1⟩, ⟨769, 771, 256, 23, 7, 1⟩, ⟨771, 772, 256, 27, 7, 1⟩]
private theorem b6r5cx_00a_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b6r5cx_00a_m11 b6r5cx_00a_m12 b6r5cx_00a_m22
      b6r5cx_00a_m11Col b6r5cx_00a_m12Col b6r5cx_00a_m22Col
      b6r5cx_00a_hsI b6r5cx_00a_hσI b6r5cx_00a_heI
      2 48 1 772 256 768 256 b6r5cx_00a_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b6r5cx_00a_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r5cx_00a_ev2_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r5cx_00a_ev2_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem b6r5cx_00a_ev2_g0 :
    OnRect 20680 20687 55968 55972 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r5cx_00a_alpha 48 1 2
        768 256 772 256) :=
  b6r5cx_00a_gEvenSeg 2 768 256 (by decide) 772 256 (by decide)
    b6r5cx_00a_ev2_g0_boxes rfl b6r5cx_00a_ev2_g0_ok

private theorem b6r5cx_00a_ev4_g0_0 :
    b6r5cx_00a_evBoxOk 4
      ⟨2560, 2561, 512, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem b6r5cx_00a_ev4_g0_1 :
    b6r5cx_00a_evBoxOk 4
      ⟨2561, 2562, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r5cx_00a_ev4_g0_2 :
    b6r5cx_00a_evBoxOk 4
      ⟨2562, 2563, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r5cx_00a_ev4_g0_3 :
    b6r5cx_00a_evBoxOk 4
      ⟨2563, 2564, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r5cx_00a_ev4_g0_4 :
    b6r5cx_00a_evBoxOk 4
      ⟨2564, 2565, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r5cx_00a_ev4_g0_5 :
    b6r5cx_00a_evBoxOk 4
      ⟨2565, 2566, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r5cx_00a_ev4_g0_6 :
    b6r5cx_00a_evBoxOk 4
      ⟨2566, 2567, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r5cx_00a_ev4_g0_7 :
    b6r5cx_00a_evBoxOk 4
      ⟨2567, 2568, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private def b6r5cx_00a_ev4_g0_boxes : List EvenFastBox :=
  [⟨2560, 2561, 512, 26, 9, 1⟩, ⟨2561, 2562, 512, 26, 8, 1⟩, ⟨2562, 2563, 512, 26, 8, 1⟩,
   ⟨2563, 2564, 512, 26, 8, 1⟩, ⟨2564, 2565, 512, 26, 8, 1⟩, ⟨2565, 2566, 512, 26, 8, 1⟩,
   ⟨2566, 2567, 512, 26, 8, 1⟩, ⟨2567, 2568, 512, 26, 8, 1⟩]
private theorem b6r5cx_00a_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b6r5cx_00a_m11 b6r5cx_00a_m12 b6r5cx_00a_m22
      b6r5cx_00a_m11Col b6r5cx_00a_m12Col b6r5cx_00a_m22Col
      b6r5cx_00a_hsI b6r5cx_00a_hσI b6r5cx_00a_heI
      4 48 1 2568 512 2560 512 b6r5cx_00a_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b6r5cx_00a_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r5cx_00a_ev4_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r5cx_00a_ev4_g0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r5cx_00a_ev4_g0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r5cx_00a_ev4_g0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r5cx_00a_ev4_g0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r5cx_00a_ev4_g0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r5cx_00a_ev4_g0_7 <|
  checkEvenSegFast_nil (by decide)

private theorem b6r5cx_00a_ev4_g0 :
    OnRect 20680 20687 55968 55972 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r5cx_00a_alpha 48 1 4
        2560 512 2568 512) :=
  b6r5cx_00a_gEvenSeg 4 2560 512 (by decide) 2568 512 (by decide)
    b6r5cx_00a_ev4_g0_boxes rfl b6r5cx_00a_ev4_g0_ok

private theorem b6r5cx_00a_od0_g0_0 :
    b6r5cx_00a_odBoxOk 0
      ⟨3215, 3223, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r5cx_00a_od0_g0_boxes : List OddFastBox :=
  [⟨3215, 3223, 512, 42, 14, 1, false⟩]
private theorem b6r5cx_00a_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r5cx_00a_pPos b6r5cx_00a_pNeg b6r5cx_00a_pPosCol b6r5cx_00a_pNegCol
      20680 20687 55968 55972 40000 0 48 1 3223 512 3215 512 b6r5cx_00a_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r5cx_00a_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b6r5cx_00a_od0_g0 :
    OnRect 20680 20687 55968 55972 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r5cx_00a_alpha 48 1 0
        3215 512 3223 512) :=
  b6r5cx_00a_gOddSeg 0 3215 512 (by decide) 3223 512 (by decide)
    b6r5cx_00a_od0_g0_boxes rfl b6r5cx_00a_od0_g0_ok

private theorem b6r5cx_00a_od2_g0_0 :
    b6r5cx_00a_odBoxOk 2
      ⟨4201, 4217, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00a_od2_g0_1 :
    b6r5cx_00a_odBoxOk 2
      ⟨4217, 4233, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00a_od2_g0_2 :
    b6r5cx_00a_odBoxOk 2
      ⟨4233, 4249, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00a_od2_g0_3 :
    b6r5cx_00a_odBoxOk 2
      ⟨4249, 4265, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r5cx_00a_od2_g0_boxes : List OddFastBox :=
  [⟨4201, 4217, 1024, 44, 14, 1, false⟩, ⟨4217, 4233, 1024, 44, 14, 1, false⟩,
   ⟨4233, 4249, 1024, 44, 14, 1, false⟩, ⟨4249, 4265, 1024, 44, 14, 1, false⟩]
private theorem b6r5cx_00a_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r5cx_00a_pPos b6r5cx_00a_pNeg b6r5cx_00a_pPosCol b6r5cx_00a_pNegCol
      20680 20687 55968 55972 40000 2 48 1 4265 1024 4201 1024 b6r5cx_00a_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r5cx_00a_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5cx_00a_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5cx_00a_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5cx_00a_od2_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b6r5cx_00a_od2_g0 :
    OnRect 20680 20687 55968 55972 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r5cx_00a_alpha 48 1 2
        4201 1024 4265 1024) :=
  b6r5cx_00a_gOddSeg 2 4201 1024 (by decide) 4265 1024 (by decide)
    b6r5cx_00a_od2_g0_boxes rfl b6r5cx_00a_od2_g0_ok

private theorem b6r5cx_00a_od2_g1_0 :
    b6r5cx_00a_odBoxOk 2
      ⟨1475, 1478, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00a_od2_g1_1 :
    b6r5cx_00a_odBoxOk 2
      ⟨1478, 1481, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00a_od2_g1_2 :
    b6r5cx_00a_odBoxOk 2
      ⟨1481, 1484, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00a_od2_g1_3 :
    b6r5cx_00a_odBoxOk 2
      ⟨1484, 1487, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private def b6r5cx_00a_od2_g1_boxes : List OddFastBox :=
  [⟨1475, 1478, 256, 43, 13, 1, false⟩, ⟨1478, 1481, 256, 43, 13, 1, false⟩,
   ⟨1481, 1484, 256, 43, 13, 1, false⟩, ⟨1484, 1487, 256, 43, 13, 1, false⟩]
private theorem b6r5cx_00a_od2_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r5cx_00a_pPos b6r5cx_00a_pNeg b6r5cx_00a_pPosCol b6r5cx_00a_pNegCol
      20680 20687 55968 55972 40000 2 48 1 1487 256 1475 256 b6r5cx_00a_od2_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r5cx_00a_od2_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5cx_00a_od2_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5cx_00a_od2_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5cx_00a_od2_g1_3 <|
  checkOddSegFast_nil (by decide)

private theorem b6r5cx_00a_od2_g1 :
    OnRect 20680 20687 55968 55972 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r5cx_00a_alpha 48 1 2
        1475 256 1487 256) :=
  b6r5cx_00a_gOddSeg 2 1475 256 (by decide) 1487 256 (by decide)
    b6r5cx_00a_od2_g1_boxes rfl b6r5cx_00a_od2_g1_ok

private theorem b6r5cx_00a_od3_g0_0 :
    b6r5cx_00a_odBoxOk 3
      ⟨2371, 2375, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00a_od3_g0_1 :
    b6r5cx_00a_odBoxOk 3
      ⟨2375, 2379, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00a_od3_g0_2 :
    b6r5cx_00a_odBoxOk 3
      ⟨2379, 2383, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00a_od3_g0_3 :
    b6r5cx_00a_odBoxOk 3
      ⟨2383, 2387, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r5cx_00a_od3_g0_boxes : List OddFastBox :=
  [⟨2371, 2375, 512, 44, 14, 1, false⟩, ⟨2375, 2379, 512, 44, 14, 1, false⟩,
   ⟨2379, 2383, 512, 44, 14, 1, false⟩, ⟨2383, 2387, 512, 44, 14, 1, false⟩]
private theorem b6r5cx_00a_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r5cx_00a_pPos b6r5cx_00a_pNeg b6r5cx_00a_pPosCol b6r5cx_00a_pNegCol
      20680 20687 55968 55972 40000 3 48 1 2387 512 2371 512 b6r5cx_00a_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r5cx_00a_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5cx_00a_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5cx_00a_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5cx_00a_od3_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b6r5cx_00a_od3_g0 :
    OnRect 20680 20687 55968 55972 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r5cx_00a_alpha 48 1 3
        2371 512 2387 512) :=
  b6r5cx_00a_gOddSeg 3 2371 512 (by decide) 2387 512 (by decide)
    b6r5cx_00a_od3_g0_boxes rfl b6r5cx_00a_od3_g0_ok

private theorem b6r5cx_00a_od4_g0_0 :
    b6r5cx_00a_odBoxOk 4
      ⟨3131, 3135, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00a_od4_g0_1 :
    b6r5cx_00a_odBoxOk 4
      ⟨3135, 3139, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r5cx_00a_od4_g0_boxes : List OddFastBox :=
  [⟨3131, 3135, 512, 42, 14, 1, false⟩, ⟨3135, 3139, 512, 42, 14, 1, false⟩]
private theorem b6r5cx_00a_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r5cx_00a_pPos b6r5cx_00a_pNeg b6r5cx_00a_pPosCol b6r5cx_00a_pNegCol
      20680 20687 55968 55972 40000 4 48 1 3139 512 3131 512 b6r5cx_00a_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r5cx_00a_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5cx_00a_od4_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6r5cx_00a_od4_g0 :
    OnRect 20680 20687 55968 55972 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r5cx_00a_alpha 48 1 4
        3131 512 3139 512) :=
  b6r5cx_00a_gOddSeg 4 3131 512 (by decide) 3139 512 (by decide)
    b6r5cx_00a_od4_g0_boxes rfl b6r5cx_00a_od4_g0_ok

private theorem b6r5cx_00a_od5_g0_0 :
    b6r5cx_00a_odBoxOk 5
      ⟨3375, 3379, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00a_od5_g0_1 :
    b6r5cx_00a_odBoxOk 5
      ⟨3379, 3383, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00a_od5_g0_2 :
    b6r5cx_00a_odBoxOk 5
      ⟨3383, 3387, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00a_od5_g0_3 :
    b6r5cx_00a_odBoxOk 5
      ⟨3387, 3391, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00a_od5_g0_4 :
    b6r5cx_00a_odBoxOk 5
      ⟨3391, 3395, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00a_od5_g0_5 :
    b6r5cx_00a_odBoxOk 5
      ⟨3395, 3399, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00a_od5_g0_6 :
    b6r5cx_00a_odBoxOk 5
      ⟨3399, 3403, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00a_od5_g0_7 :
    b6r5cx_00a_odBoxOk 5
      ⟨3403, 3407, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r5cx_00a_od5_g0_boxes : List OddFastBox :=
  [⟨3375, 3379, 512, 42, 14, 1, false⟩, ⟨3379, 3383, 512, 42, 14, 1, false⟩,
   ⟨3383, 3387, 512, 42, 14, 1, false⟩, ⟨3387, 3391, 512, 42, 14, 1, false⟩,
   ⟨3391, 3395, 512, 42, 14, 1, false⟩, ⟨3395, 3399, 512, 42, 14, 1, false⟩,
   ⟨3399, 3403, 512, 42, 14, 1, false⟩, ⟨3403, 3407, 512, 42, 14, 1, false⟩]
private theorem b6r5cx_00a_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r5cx_00a_pPos b6r5cx_00a_pNeg b6r5cx_00a_pPosCol b6r5cx_00a_pNegCol
      20680 20687 55968 55972 40000 5 48 1 3407 512 3375 512 b6r5cx_00a_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r5cx_00a_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5cx_00a_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5cx_00a_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5cx_00a_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5cx_00a_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5cx_00a_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5cx_00a_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5cx_00a_od5_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem b6r5cx_00a_od5_g0 :
    OnRect 20680 20687 55968 55972 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r5cx_00a_alpha 48 1 5
        3375 512 3407 512) :=
  b6r5cx_00a_gOddSeg 5 3375 512 (by decide) 3407 512 (by decide)
    b6r5cx_00a_od5_g0_boxes rfl b6r5cx_00a_od5_g0_ok

private theorem b6r5cx_00a_od6_g0_0 :
    b6r5cx_00a_odBoxOk 6
      ⟨8141, 8149, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00a_od6_g0_1 :
    b6r5cx_00a_odBoxOk 6
      ⟨8149, 8157, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private def b6r5cx_00a_od6_g0_boxes : List OddFastBox :=
  [⟨8141, 8149, 1024, 41, 13, 1, false⟩, ⟨8149, 8157, 1024, 41, 13, 1, false⟩]
private theorem b6r5cx_00a_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r5cx_00a_pPos b6r5cx_00a_pNeg b6r5cx_00a_pPosCol b6r5cx_00a_pNegCol
      20680 20687 55968 55972 40000 6 48 1 8157 1024 8141 1024 b6r5cx_00a_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r5cx_00a_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r5cx_00a_od6_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6r5cx_00a_od6_g0 :
    OnRect 20680 20687 55968 55972 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r5cx_00a_alpha 48 1 6
        8141 1024 8157 1024) :=
  b6r5cx_00a_gOddSeg 6 8141 1024 (by decide) 8157 1024 (by decide)
    b6r5cx_00a_od6_g0_boxes rfl b6r5cx_00a_od6_g0_ok

private theorem b6r5cx_00a_od8_g0_0 :
    b6r5cx_00a_odBoxOk 8
      ⟨10377, 10393, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
private def b6r5cx_00a_od8_g0_boxes : List OddFastBox :=
  [⟨10377, 10393, 1024, 38, 11, 1, false⟩]
private theorem b6r5cx_00a_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r5cx_00a_pPos b6r5cx_00a_pNeg b6r5cx_00a_pPosCol b6r5cx_00a_pNegCol
      20680 20687 55968 55972 40000 8 48 1 10393 1024 10377 1024 b6r5cx_00a_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r5cx_00a_od8_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b6r5cx_00a_od8_g0 :
    OnRect 20680 20687 55968 55972 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r5cx_00a_alpha 48 1 8
        10377 1024 10393 1024) :=
  b6r5cx_00a_gOddSeg 8 10377 1024 (by decide) 10393 1024 (by decide)
    b6r5cx_00a_od8_g0_boxes rfl b6r5cx_00a_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
