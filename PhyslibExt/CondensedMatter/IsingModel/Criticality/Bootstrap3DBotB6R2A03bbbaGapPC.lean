/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2A03bbbaCore

/-!
# Tile-level gap boxes for `b6r2a_03bbba` (windows the parent `pcp007` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b6r2a_03bbba_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b6r2a_03bbba_m11 b6r2a_03bbba_m12 b6r2a_03bbba_m22
      b6r2a_03bbba_m11Col b6r2a_03bbba_m12Col b6r2a_03bbba_m22Col
      b6r2a_03bbba_hsI b6r2a_03bbba_hσI b6r2a_03bbba_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 41409 41416 111860 111870 80000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r2a_03bbba_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6r2a_03bbba_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b6r2a_03bbba_m11 b6r2a_03bbba_m12 b6r2a_03bbba_m22
    b6r2a_03bbba_m11Col b6r2a_03bbba_m12Col b6r2a_03bbba_m22Col
    (by decide) (by decide) (by decide) b6r2a_03bbba_mat_ok
    b6r2a_03bbba_m11Col_ok b6r2a_03bbba_m12Col_ok b6r2a_03bbba_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b6r2a_03bbba_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b6r2a_03bbba_pPos b6r2a_03bbba_pNeg
      b6r2a_03bbba_pPosCol b6r2a_03bbba_pNegCol
      41409 41416 111860 111870 80000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 41409 41416 111860 111870 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r2a_03bbba_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b6r2a_03bbba_δ0I.Mem s35_scale
      (((111860 + 111870 - (41409 + 41416) : ℤ) : ℝ) / ((2 * 80000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b6r2a_03bbba_hδI.Mem s35_scale
      (((111870 - 111860 + (41416 - 41409) : ℤ) : ℝ) / ((2 * 80000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r2a_03bbba_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r2a_03bbba_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b6r2a_03bbba_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b6r2a_03bbba_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6r2a_03bbba_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b6r2a_03bbba_psi_ok
    b6r2a_03bbba_pPosCol_ok b6r2a_03bbba_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b6r2a_03bbba_ev2_g0_0 :
    b6r2a_03bbba_evBoxOk 2
      ⟨768, 769, 256, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_ev2_g0_1 :
    b6r2a_03bbba_evBoxOk 2
      ⟨769, 771, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_ev2_g0_2 :
    b6r2a_03bbba_evBoxOk 2
      ⟨771, 772, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private def b6r2a_03bbba_ev2_g0_boxes : List EvenFastBox :=
  [⟨768, 769, 256, 27, 9, 1⟩, ⟨769, 771, 256, 23, 7, 1⟩, ⟨771, 772, 256, 27, 7, 1⟩]
private theorem b6r2a_03bbba_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b6r2a_03bbba_m11 b6r2a_03bbba_m12 b6r2a_03bbba_m22
      b6r2a_03bbba_m11Col b6r2a_03bbba_m12Col b6r2a_03bbba_m22Col
      b6r2a_03bbba_hsI b6r2a_03bbba_hσI b6r2a_03bbba_heI
      2 48 1 772 256 768 256 b6r2a_03bbba_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b6r2a_03bbba_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r2a_03bbba_ev2_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r2a_03bbba_ev2_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem b6r2a_03bbba_ev2_g0 :
    OnRect 41409 41416 111860 111870 80000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r2a_03bbba_alpha 48 1 2
        768 256 772 256) :=
  b6r2a_03bbba_gEvenSeg 2 768 256 (by decide) 772 256 (by decide)
    b6r2a_03bbba_ev2_g0_boxes rfl b6r2a_03bbba_ev2_g0_ok

private theorem b6r2a_03bbba_ev4_g0_0 :
    b6r2a_03bbba_evBoxOk 4
      ⟨1280, 1281, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_ev4_g0_1 :
    b6r2a_03bbba_evBoxOk 4
      ⟨1281, 1282, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_ev4_g0_2 :
    b6r2a_03bbba_evBoxOk 4
      ⟨1282, 1283, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_ev4_g0_3 :
    b6r2a_03bbba_evBoxOk 4
      ⟨1283, 1284, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private def b6r2a_03bbba_ev4_g0_boxes : List EvenFastBox :=
  [⟨1280, 1281, 256, 26, 8, 1⟩, ⟨1281, 1282, 256, 26, 7, 1⟩, ⟨1282, 1283, 256, 26, 7, 1⟩,
   ⟨1283, 1284, 256, 26, 7, 1⟩]
private theorem b6r2a_03bbba_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b6r2a_03bbba_m11 b6r2a_03bbba_m12 b6r2a_03bbba_m22
      b6r2a_03bbba_m11Col b6r2a_03bbba_m12Col b6r2a_03bbba_m22Col
      b6r2a_03bbba_hsI b6r2a_03bbba_hσI b6r2a_03bbba_heI
      4 48 1 1284 256 1280 256 b6r2a_03bbba_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b6r2a_03bbba_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r2a_03bbba_ev4_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r2a_03bbba_ev4_g0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r2a_03bbba_ev4_g0_3 <|
  checkEvenSegFast_nil (by decide)

private theorem b6r2a_03bbba_ev4_g0 :
    OnRect 41409 41416 111860 111870 80000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r2a_03bbba_alpha 48 1 4
        1280 256 1284 256) :=
  b6r2a_03bbba_gEvenSeg 4 1280 256 (by decide) 1284 256 (by decide)
    b6r2a_03bbba_ev4_g0_boxes rfl b6r2a_03bbba_ev4_g0_ok

private theorem b6r2a_03bbba_od0_g0_0 :
    b6r2a_03bbba_odBoxOk 0
      ⟨3257, 3261, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od0_g0_1 :
    b6r2a_03bbba_odBoxOk 0
      ⟨3261, 3265, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od0_g0_2 :
    b6r2a_03bbba_odBoxOk 0
      ⟨3265, 3269, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od0_g0_3 :
    b6r2a_03bbba_odBoxOk 0
      ⟨3269, 3273, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private def b6r2a_03bbba_od0_g0_boxes : List OddFastBox :=
  [⟨3257, 3261, 512, 42, 13, 1, false⟩, ⟨3261, 3265, 512, 42, 13, 1, false⟩,
   ⟨3265, 3269, 512, 42, 13, 1, false⟩, ⟨3269, 3273, 512, 42, 13, 1, false⟩]
private theorem b6r2a_03bbba_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r2a_03bbba_pPos b6r2a_03bbba_pNeg b6r2a_03bbba_pPosCol b6r2a_03bbba_pNegCol
      41409 41416 111860 111870 80000 0 48 1 3273 512 3257 512 b6r2a_03bbba_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od0_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od0_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od0_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b6r2a_03bbba_od0_g0 :
    OnRect 41409 41416 111860 111870 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r2a_03bbba_alpha 48 1 0
        3257 512 3273 512) :=
  b6r2a_03bbba_gOddSeg 0 3257 512 (by decide) 3273 512 (by decide)
    b6r2a_03bbba_od0_g0_boxes rfl b6r2a_03bbba_od0_g0_ok

private theorem b6r2a_03bbba_od2_g0_0 :
    b6r2a_03bbba_odBoxOk 2
      ⟨4153, 4163, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g0_1 :
    b6r2a_03bbba_odBoxOk 2
      ⟨4163, 4173, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g0_2 :
    b6r2a_03bbba_odBoxOk 2
      ⟨4173, 4183, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g0_3 :
    b6r2a_03bbba_odBoxOk 2
      ⟨4183, 4193, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g0_4 :
    b6r2a_03bbba_odBoxOk 2
      ⟨4193, 4203, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g0_5 :
    b6r2a_03bbba_odBoxOk 2
      ⟨4203, 4213, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g0_6 :
    b6r2a_03bbba_odBoxOk 2
      ⟨4213, 4223, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g0_7 :
    b6r2a_03bbba_odBoxOk 2
      ⟨4223, 4233, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g0_8 :
    b6r2a_03bbba_odBoxOk 2
      ⟨4233, 4243, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g0_9 :
    b6r2a_03bbba_odBoxOk 2
      ⟨4243, 4253, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g0_10 :
    b6r2a_03bbba_odBoxOk 2
      ⟨4253, 4263, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g0_11 :
    b6r2a_03bbba_odBoxOk 2
      ⟨4263, 4273, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g0_12 :
    b6r2a_03bbba_odBoxOk 2
      ⟨4273, 4283, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g0_13 :
    b6r2a_03bbba_odBoxOk 2
      ⟨4283, 4293, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g0_14 :
    b6r2a_03bbba_odBoxOk 2
      ⟨4293, 4303, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g0_15 :
    b6r2a_03bbba_odBoxOk 2
      ⟨4303, 4313, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r2a_03bbba_od2_g0_boxes : List OddFastBox :=
  [⟨4153, 4163, 1024, 44, 15, 1, false⟩, ⟨4163, 4173, 1024, 44, 15, 1, false⟩,
   ⟨4173, 4183, 1024, 44, 15, 1, false⟩, ⟨4183, 4193, 1024, 44, 15, 1, false⟩,
   ⟨4193, 4203, 1024, 44, 15, 1, false⟩, ⟨4203, 4213, 1024, 44, 15, 1, false⟩,
   ⟨4213, 4223, 1024, 44, 15, 1, false⟩, ⟨4223, 4233, 1024, 44, 15, 1, false⟩,
   ⟨4233, 4243, 1024, 44, 15, 1, false⟩, ⟨4243, 4253, 1024, 44, 15, 1, false⟩,
   ⟨4253, 4263, 1024, 44, 15, 1, false⟩, ⟨4263, 4273, 1024, 44, 15, 1, false⟩,
   ⟨4273, 4283, 1024, 44, 14, 1, false⟩, ⟨4283, 4293, 1024, 44, 14, 1, false⟩,
   ⟨4293, 4303, 1024, 44, 14, 1, false⟩, ⟨4303, 4313, 1024, 44, 14, 1, false⟩]
private theorem b6r2a_03bbba_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r2a_03bbba_pPos b6r2a_03bbba_pNeg b6r2a_03bbba_pPosCol b6r2a_03bbba_pNegCol
      41409 41416 111860 111870 80000 2 48 1 4313 1024 4153 1024 b6r2a_03bbba_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem b6r2a_03bbba_od2_g0 :
    OnRect 41409 41416 111860 111870 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r2a_03bbba_alpha 48 1 2
        4153 1024 4313 1024) :=
  b6r2a_03bbba_gOddSeg 2 4153 1024 (by decide) 4313 1024 (by decide)
    b6r2a_03bbba_od2_g0_boxes rfl b6r2a_03bbba_od2_g0_ok

private theorem b6r2a_03bbba_od2_g1_0 :
    b6r2a_03bbba_odBoxOk 2
      ⟨11660, 11675, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g1_1 :
    b6r2a_03bbba_odBoxOk 2
      ⟨11675, 11690, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g1_2 :
    b6r2a_03bbba_odBoxOk 2
      ⟨11690, 11705, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g1_3 :
    b6r2a_03bbba_odBoxOk 2
      ⟨11705, 11720, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g1_4 :
    b6r2a_03bbba_odBoxOk 2
      ⟨11720, 11735, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g1_5 :
    b6r2a_03bbba_odBoxOk 2
      ⟨11735, 11750, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g1_6 :
    b6r2a_03bbba_odBoxOk 2
      ⟨11750, 11765, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g1_7 :
    b6r2a_03bbba_odBoxOk 2
      ⟨11765, 11780, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g1_8 :
    b6r2a_03bbba_odBoxOk 2
      ⟨11780, 11795, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g1_9 :
    b6r2a_03bbba_odBoxOk 2
      ⟨11795, 11810, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g1_10 :
    b6r2a_03bbba_odBoxOk 2
      ⟨11810, 11825, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g1_11 :
    b6r2a_03bbba_odBoxOk 2
      ⟨11825, 11840, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g1_12 :
    b6r2a_03bbba_odBoxOk 2
      ⟨11840, 11855, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g1_13 :
    b6r2a_03bbba_odBoxOk 2
      ⟨11855, 11870, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g1_14 :
    b6r2a_03bbba_odBoxOk 2
      ⟨11870, 11885, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g1_15 :
    b6r2a_03bbba_odBoxOk 2
      ⟨11885, 11900, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g1_16 :
    b6r2a_03bbba_odBoxOk 2
      ⟨11900, 11915, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g1_17 :
    b6r2a_03bbba_odBoxOk 2
      ⟨11915, 11930, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g1_18 :
    b6r2a_03bbba_odBoxOk 2
      ⟨11930, 11945, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g1_19 :
    b6r2a_03bbba_odBoxOk 2
      ⟨11945, 11960, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g1_20 :
    b6r2a_03bbba_odBoxOk 2
      ⟨11960, 11975, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g1_21 :
    b6r2a_03bbba_odBoxOk 2
      ⟨11975, 11990, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g1_22 :
    b6r2a_03bbba_odBoxOk 2
      ⟨11990, 12005, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g1_23 :
    b6r2a_03bbba_odBoxOk 2
      ⟨12005, 12020, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g1_24 :
    b6r2a_03bbba_odBoxOk 2
      ⟨12020, 12035, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g1_25 :
    b6r2a_03bbba_odBoxOk 2
      ⟨12035, 12050, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g1_26 :
    b6r2a_03bbba_odBoxOk 2
      ⟨12050, 12065, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g1_27 :
    b6r2a_03bbba_odBoxOk 2
      ⟨12065, 12080, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g1_28 :
    b6r2a_03bbba_odBoxOk 2
      ⟨12080, 12095, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g1_29 :
    b6r2a_03bbba_odBoxOk 2
      ⟨12095, 12110, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g1_30 :
    b6r2a_03bbba_odBoxOk 2
      ⟨12110, 12125, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od2_g1_31 :
    b6r2a_03bbba_odBoxOk 2
      ⟨12125, 12140, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r2a_03bbba_od2_g1_boxes : List OddFastBox :=
  [⟨11660, 11675, 2048, 49, 14, 1, false⟩, ⟨11675, 11690, 2048, 49, 14, 1, false⟩,
   ⟨11690, 11705, 2048, 49, 14, 1, false⟩, ⟨11705, 11720, 2048, 49, 14, 1, false⟩,
   ⟨11720, 11735, 2048, 49, 14, 1, false⟩, ⟨11735, 11750, 2048, 49, 14, 1, false⟩,
   ⟨11750, 11765, 2048, 49, 14, 1, false⟩, ⟨11765, 11780, 2048, 49, 14, 1, false⟩,
   ⟨11780, 11795, 2048, 49, 15, 1, false⟩, ⟨11795, 11810, 2048, 49, 15, 1, false⟩,
   ⟨11810, 11825, 2048, 49, 15, 1, false⟩, ⟨11825, 11840, 2048, 49, 15, 1, false⟩,
   ⟨11840, 11855, 2048, 49, 15, 1, false⟩, ⟨11855, 11870, 2048, 49, 15, 1, false⟩,
   ⟨11870, 11885, 2048, 49, 15, 1, false⟩, ⟨11885, 11900, 2048, 49, 15, 1, false⟩,
   ⟨11900, 11915, 2048, 49, 15, 1, false⟩, ⟨11915, 11930, 2048, 49, 15, 1, false⟩,
   ⟨11930, 11945, 2048, 49, 15, 1, false⟩, ⟨11945, 11960, 2048, 49, 15, 1, false⟩,
   ⟨11960, 11975, 2048, 49, 15, 1, false⟩, ⟨11975, 11990, 2048, 49, 15, 1, false⟩,
   ⟨11990, 12005, 2048, 49, 15, 1, false⟩, ⟨12005, 12020, 2048, 49, 15, 1, false⟩,
   ⟨12020, 12035, 2048, 49, 15, 1, false⟩, ⟨12035, 12050, 2048, 49, 15, 1, false⟩,
   ⟨12050, 12065, 2048, 49, 15, 1, false⟩, ⟨12065, 12080, 2048, 49, 15, 1, false⟩,
   ⟨12080, 12095, 2048, 49, 15, 1, false⟩, ⟨12095, 12110, 2048, 49, 14, 1, false⟩,
   ⟨12110, 12125, 2048, 49, 14, 1, false⟩, ⟨12125, 12140, 2048, 49, 14, 1, false⟩]
private theorem b6r2a_03bbba_od2_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r2a_03bbba_pPos b6r2a_03bbba_pNeg b6r2a_03bbba_pPosCol b6r2a_03bbba_pNegCol
      41409 41416 111860 111870 80000 2 48 1 12140 2048 11660 2048 b6r2a_03bbba_od2_g1_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g1_27 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g1_28 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g1_29 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g1_30 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od2_g1_31 <|
  checkOddSegFast_nil (by decide)

private theorem b6r2a_03bbba_od2_g1 :
    OnRect 41409 41416 111860 111870 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r2a_03bbba_alpha 48 1 2
        11660 2048 12140 2048) :=
  b6r2a_03bbba_gOddSeg 2 11660 2048 (by decide) 12140 2048 (by decide)
    b6r2a_03bbba_od2_g1_boxes rfl b6r2a_03bbba_od2_g1_ok

private theorem b6r2a_03bbba_od3_g0_0 :
    b6r2a_03bbba_odBoxOk 3
      ⟨2354, 2357, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od3_g0_1 :
    b6r2a_03bbba_odBoxOk 3
      ⟨2357, 2360, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od3_g0_2 :
    b6r2a_03bbba_odBoxOk 3
      ⟨4720, 4723, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od3_g0_3 :
    b6r2a_03bbba_odBoxOk 3
      ⟨4723, 4726, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od3_g0_4 :
    b6r2a_03bbba_odBoxOk 3
      ⟨4726, 4729, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od3_g0_5 :
    b6r2a_03bbba_odBoxOk 3
      ⟨4729, 4732, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od3_g0_6 :
    b6r2a_03bbba_odBoxOk 3
      ⟨4732, 4735, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od3_g0_7 :
    b6r2a_03bbba_odBoxOk 3
      ⟨4735, 4738, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od3_g0_8 :
    b6r2a_03bbba_odBoxOk 3
      ⟨4738, 4741, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od3_g0_9 :
    b6r2a_03bbba_odBoxOk 3
      ⟨4741, 4744, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od3_g0_10 :
    b6r2a_03bbba_odBoxOk 3
      ⟨4744, 4747, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od3_g0_11 :
    b6r2a_03bbba_odBoxOk 3
      ⟨4747, 4750, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od3_g0_12 :
    b6r2a_03bbba_odBoxOk 3
      ⟨9500, 9503, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od3_g0_13 :
    b6r2a_03bbba_odBoxOk 3
      ⟨9503, 9506, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od3_g0_14 :
    b6r2a_03bbba_odBoxOk 3
      ⟨9506, 9509, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od3_g0_15 :
    b6r2a_03bbba_odBoxOk 3
      ⟨9509, 9512, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od3_g0_16 :
    b6r2a_03bbba_odBoxOk 3
      ⟨9512, 9515, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od3_g0_17 :
    b6r2a_03bbba_odBoxOk 3
      ⟨9515, 9518, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od3_g0_18 :
    b6r2a_03bbba_odBoxOk 3
      ⟨9518, 9521, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od3_g0_19 :
    b6r2a_03bbba_odBoxOk 3
      ⟨9521, 9524, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od3_g0_20 :
    b6r2a_03bbba_odBoxOk 3
      ⟨9524, 9527, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od3_g0_21 :
    b6r2a_03bbba_odBoxOk 3
      ⟨9527, 9530, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od3_g0_22 :
    b6r2a_03bbba_odBoxOk 3
      ⟨4765, 4768, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od3_g0_23 :
    b6r2a_03bbba_odBoxOk 3
      ⟨4768, 4771, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od3_g0_24 :
    b6r2a_03bbba_odBoxOk 3
      ⟨4771, 4774, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od3_g0_25 :
    b6r2a_03bbba_odBoxOk 3
      ⟨4774, 4777, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od3_g0_26 :
    b6r2a_03bbba_odBoxOk 3
      ⟨4777, 4780, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od3_g0_27 :
    b6r2a_03bbba_odBoxOk 3
      ⟨4780, 4783, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od3_g0_28 :
    b6r2a_03bbba_odBoxOk 3
      ⟨4783, 4786, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od3_g0_29 :
    b6r2a_03bbba_odBoxOk 3
      ⟨4786, 4789, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od3_g0_30 :
    b6r2a_03bbba_odBoxOk 3
      ⟨4789, 4795, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od3_g0_31 :
    b6r2a_03bbba_odBoxOk 3
      ⟨9590, 9599, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od3_g0_32 :
    b6r2a_03bbba_odBoxOk 3
      ⟨9599, 9608, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private def b6r2a_03bbba_od3_g0_boxes : List OddFastBox :=
  [⟨2354, 2357, 512, 50, 16, 1, false⟩, ⟨2357, 2360, 512, 50, 16, 1, false⟩,
   ⟨4720, 4723, 1024, 50, 15, 1, false⟩, ⟨4723, 4726, 1024, 50, 15, 1, false⟩,
   ⟨4726, 4729, 1024, 50, 15, 1, false⟩, ⟨4729, 4732, 1024, 50, 15, 1, false⟩,
   ⟨4732, 4735, 1024, 50, 16, 1, false⟩, ⟨4735, 4738, 1024, 50, 16, 1, false⟩,
   ⟨4738, 4741, 1024, 50, 16, 1, false⟩, ⟨4741, 4744, 1024, 50, 16, 1, false⟩,
   ⟨4744, 4747, 1024, 50, 17, 1, false⟩, ⟨4747, 4750, 1024, 50, 18, 1, false⟩,
   ⟨9500, 9503, 2048, 50, 16, 1, false⟩, ⟨9503, 9506, 2048, 50, 16, 1, false⟩,
   ⟨9506, 9509, 2048, 50, 16, 1, false⟩, ⟨9509, 9512, 2048, 50, 16, 1, false⟩,
   ⟨9512, 9515, 2048, 50, 16, 1, false⟩, ⟨9515, 9518, 2048, 50, 16, 1, false⟩,
   ⟨9518, 9521, 2048, 50, 16, 1, false⟩, ⟨9521, 9524, 2048, 50, 16, 1, false⟩,
   ⟨9524, 9527, 2048, 50, 16, 1, false⟩, ⟨9527, 9530, 2048, 50, 16, 1, false⟩,
   ⟨4765, 4768, 1024, 50, 18, 1, false⟩, ⟨4768, 4771, 1024, 50, 17, 1, false⟩,
   ⟨4771, 4774, 1024, 50, 16, 1, false⟩, ⟨4774, 4777, 1024, 50, 16, 1, false⟩,
   ⟨4777, 4780, 1024, 50, 16, 1, false⟩, ⟨4780, 4783, 1024, 50, 16, 1, false⟩,
   ⟨4783, 4786, 1024, 50, 15, 1, false⟩, ⟨4786, 4789, 1024, 50, 15, 1, false⟩,
   ⟨4789, 4795, 1024, 50, 17, 1, false⟩, ⟨9590, 9599, 2048, 50, 15, 1, false⟩,
   ⟨9599, 9608, 2048, 50, 15, 1, false⟩]
private theorem b6r2a_03bbba_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r2a_03bbba_pPos b6r2a_03bbba_pNeg b6r2a_03bbba_pPosCol b6r2a_03bbba_pNegCol
      41409 41416 111860 111870 80000 3 48 1 9608 2048 2354 512 b6r2a_03bbba_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od3_g0_32 <|
  checkOddSegFast_nil (by decide)

private theorem b6r2a_03bbba_od3_g0 :
    OnRect 41409 41416 111860 111870 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r2a_03bbba_alpha 48 1 3
        2354 512 9608 2048) :=
  b6r2a_03bbba_gOddSeg 3 2354 512 (by decide) 9608 2048 (by decide)
    b6r2a_03bbba_od3_g0_boxes rfl b6r2a_03bbba_od3_g0_ok

private theorem b6r2a_03bbba_od4_g0_0 :
    b6r2a_03bbba_odBoxOk 4
      ⟨1564, 1565, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_g0_1 :
    b6r2a_03bbba_odBoxOk 4
      ⟨1565, 1566, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_g0_2 :
    b6r2a_03bbba_odBoxOk 4
      ⟨1566, 1567, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_g0_3 :
    b6r2a_03bbba_odBoxOk 4
      ⟨1567, 1568, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_g0_4 :
    b6r2a_03bbba_odBoxOk 4
      ⟨1568, 1569, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_g0_5 :
    b6r2a_03bbba_odBoxOk 4
      ⟨1569, 1570, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od4_g0_6 :
    b6r2a_03bbba_odBoxOk 4
      ⟨785, 786, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private def b6r2a_03bbba_od4_g0_boxes : List OddFastBox :=
  [⟨1564, 1565, 256, 48, 14, 1, false⟩, ⟨1565, 1566, 256, 48, 15, 1, false⟩,
   ⟨1566, 1567, 256, 48, 15, 1, false⟩, ⟨1567, 1568, 256, 48, 15, 1, false⟩,
   ⟨1568, 1569, 256, 48, 15, 1, false⟩, ⟨1569, 1570, 256, 48, 15, 1, false⟩,
   ⟨785, 786, 128, 42, 16, 1, false⟩]
private theorem b6r2a_03bbba_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r2a_03bbba_pPos b6r2a_03bbba_pNeg b6r2a_03bbba_pPosCol b6r2a_03bbba_pNegCol
      41409 41416 111860 111870 80000 4 48 1 786 128 1564 256 b6r2a_03bbba_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od4_g0_6 <|
  checkOddSegFast_nil (by decide)

private theorem b6r2a_03bbba_od4_g0 :
    OnRect 41409 41416 111860 111870 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r2a_03bbba_alpha 48 1 4
        1564 256 786 128) :=
  b6r2a_03bbba_gOddSeg 4 1564 256 (by decide) 786 128 (by decide)
    b6r2a_03bbba_od4_g0_boxes rfl b6r2a_03bbba_od4_g0_ok

private theorem b6r2a_03bbba_od5_g0_0 :
    b6r2a_03bbba_odBoxOk 5
      ⟨6727, 6734, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od5_g0_1 :
    b6r2a_03bbba_odBoxOk 5
      ⟨6734, 6741, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od5_g0_2 :
    b6r2a_03bbba_odBoxOk 5
      ⟨6741, 6748, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od5_g0_3 :
    b6r2a_03bbba_odBoxOk 5
      ⟨6748, 6755, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od5_g0_4 :
    b6r2a_03bbba_odBoxOk 5
      ⟨6755, 6762, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od5_g0_5 :
    b6r2a_03bbba_odBoxOk 5
      ⟨6762, 6769, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od5_g0_6 :
    b6r2a_03bbba_odBoxOk 5
      ⟨6769, 6776, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od5_g0_7 :
    b6r2a_03bbba_odBoxOk 5
      ⟨6776, 6783, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od5_g0_8 :
    b6r2a_03bbba_odBoxOk 5
      ⟨6783, 6790, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od5_g0_9 :
    b6r2a_03bbba_odBoxOk 5
      ⟨6790, 6797, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od5_g0_10 :
    b6r2a_03bbba_odBoxOk 5
      ⟨6797, 6804, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od5_g0_11 :
    b6r2a_03bbba_odBoxOk 5
      ⟨6804, 6811, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od5_g0_12 :
    b6r2a_03bbba_odBoxOk 5
      ⟨6811, 6818, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od5_g0_13 :
    b6r2a_03bbba_odBoxOk 5
      ⟨6818, 6825, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od5_g0_14 :
    b6r2a_03bbba_odBoxOk 5
      ⟨6825, 6832, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od5_g0_15 :
    b6r2a_03bbba_odBoxOk 5
      ⟨6832, 6839, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r2a_03bbba_od5_g0_boxes : List OddFastBox :=
  [⟨6727, 6734, 1024, 48, 14, 1, false⟩, ⟨6734, 6741, 1024, 48, 14, 1, false⟩,
   ⟨6741, 6748, 1024, 48, 14, 1, false⟩, ⟨6748, 6755, 1024, 48, 14, 1, false⟩,
   ⟨6755, 6762, 1024, 48, 14, 1, false⟩, ⟨6762, 6769, 1024, 48, 14, 1, false⟩,
   ⟨6769, 6776, 1024, 48, 14, 1, false⟩, ⟨6776, 6783, 1024, 48, 14, 1, false⟩,
   ⟨6783, 6790, 1024, 48, 14, 1, false⟩, ⟨6790, 6797, 1024, 48, 14, 1, false⟩,
   ⟨6797, 6804, 1024, 48, 14, 1, false⟩, ⟨6804, 6811, 1024, 48, 14, 1, false⟩,
   ⟨6811, 6818, 1024, 48, 14, 1, false⟩, ⟨6818, 6825, 1024, 48, 14, 1, false⟩,
   ⟨6825, 6832, 1024, 48, 14, 1, false⟩, ⟨6832, 6839, 1024, 48, 14, 1, false⟩]
private theorem b6r2a_03bbba_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r2a_03bbba_pPos b6r2a_03bbba_pNeg b6r2a_03bbba_pPosCol b6r2a_03bbba_pNegCol
      41409 41416 111860 111870 80000 5 48 1 6839 1024 6727 1024 b6r2a_03bbba_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od5_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem b6r2a_03bbba_od5_g0 :
    OnRect 41409 41416 111860 111870 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r2a_03bbba_alpha 48 1 5
        6727 1024 6839 1024) :=
  b6r2a_03bbba_gOddSeg 5 6727 1024 (by decide) 6839 1024 (by decide)
    b6r2a_03bbba_od5_g0_boxes rfl b6r2a_03bbba_od5_g0_ok

private theorem b6r2a_03bbba_od5_g1_0 :
    b6r2a_03bbba_odBoxOk 5
      ⟨3553, 3557, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od5_g1_1 :
    b6r2a_03bbba_odBoxOk 5
      ⟨3557, 3561, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od5_g1_2 :
    b6r2a_03bbba_odBoxOk 5
      ⟨3561, 3565, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od5_g1_3 :
    b6r2a_03bbba_odBoxOk 5
      ⟨3565, 3569, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od5_g1_4 :
    b6r2a_03bbba_odBoxOk 5
      ⟨3569, 3573, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od5_g1_5 :
    b6r2a_03bbba_odBoxOk 5
      ⟨3573, 3577, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od5_g1_6 :
    b6r2a_03bbba_odBoxOk 5
      ⟨3577, 3581, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od5_g1_7 :
    b6r2a_03bbba_odBoxOk 5
      ⟨3581, 3585, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od5_g1_8 :
    b6r2a_03bbba_odBoxOk 5
      ⟨3585, 3589, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od5_g1_9 :
    b6r2a_03bbba_odBoxOk 5
      ⟨3589, 3593, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od5_g1_10 :
    b6r2a_03bbba_odBoxOk 5
      ⟨3593, 3597, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od5_g1_11 :
    b6r2a_03bbba_odBoxOk 5
      ⟨3597, 3601, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od5_g1_12 :
    b6r2a_03bbba_odBoxOk 5
      ⟨3601, 3605, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od5_g1_13 :
    b6r2a_03bbba_odBoxOk 5
      ⟨3605, 3609, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od5_g1_14 :
    b6r2a_03bbba_odBoxOk 5
      ⟨3609, 3613, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od5_g1_15 :
    b6r2a_03bbba_odBoxOk 5
      ⟨3613, 3617, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r2a_03bbba_od5_g1_boxes : List OddFastBox :=
  [⟨3553, 3557, 512, 42, 14, 1, false⟩, ⟨3557, 3561, 512, 42, 14, 1, false⟩,
   ⟨3561, 3565, 512, 42, 14, 1, false⟩, ⟨3565, 3569, 512, 42, 14, 1, false⟩,
   ⟨3569, 3573, 512, 42, 14, 1, false⟩, ⟨3573, 3577, 512, 42, 14, 1, false⟩,
   ⟨3577, 3581, 512, 42, 14, 1, false⟩, ⟨3581, 3585, 512, 42, 14, 1, false⟩,
   ⟨3585, 3589, 512, 41, 14, 1, false⟩, ⟨3589, 3593, 512, 41, 14, 1, false⟩,
   ⟨3593, 3597, 512, 41, 14, 1, false⟩, ⟨3597, 3601, 512, 41, 14, 1, false⟩,
   ⟨3601, 3605, 512, 41, 14, 1, false⟩, ⟨3605, 3609, 512, 41, 14, 1, false⟩,
   ⟨3609, 3613, 512, 41, 14, 1, false⟩, ⟨3613, 3617, 512, 41, 14, 1, false⟩]
private theorem b6r2a_03bbba_od5_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r2a_03bbba_pPos b6r2a_03bbba_pNeg b6r2a_03bbba_pPosCol b6r2a_03bbba_pNegCol
      41409 41416 111860 111870 80000 5 48 1 3617 512 3553 512 b6r2a_03bbba_od5_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od5_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od5_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od5_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od5_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od5_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od5_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od5_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od5_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od5_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od5_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od5_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od5_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od5_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od5_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od5_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od5_g1_15 <|
  checkOddSegFast_nil (by decide)

private theorem b6r2a_03bbba_od5_g1 :
    OnRect 41409 41416 111860 111870 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r2a_03bbba_alpha 48 1 5
        3553 512 3617 512) :=
  b6r2a_03bbba_gOddSeg 5 3553 512 (by decide) 3617 512 (by decide)
    b6r2a_03bbba_od5_g1_boxes rfl b6r2a_03bbba_od5_g1_ok

private theorem b6r2a_03bbba_od6_g0_0 :
    b6r2a_03bbba_odBoxOk 6
      ⟨4069, 4071, 512, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od6_g0_1 :
    b6r2a_03bbba_odBoxOk 6
      ⟨4071, 4073, 512, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od6_g0_2 :
    b6r2a_03bbba_odBoxOk 6
      ⟨4073, 4075, 512, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od6_g0_3 :
    b6r2a_03bbba_odBoxOk 6
      ⟨4075, 4077, 512, 47, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r2a_03bbba_od6_g0_boxes : List OddFastBox :=
  [⟨4069, 4071, 512, 47, 15, 1, false⟩, ⟨4071, 4073, 512, 47, 15, 1, false⟩,
   ⟨4073, 4075, 512, 47, 15, 1, false⟩, ⟨4075, 4077, 512, 47, 14, 1, false⟩]
private theorem b6r2a_03bbba_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r2a_03bbba_pPos b6r2a_03bbba_pNeg b6r2a_03bbba_pPosCol b6r2a_03bbba_pNegCol
      41409 41416 111860 111870 80000 6 48 1 4077 512 4069 512 b6r2a_03bbba_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od6_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b6r2a_03bbba_od6_g0 :
    OnRect 41409 41416 111860 111870 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r2a_03bbba_alpha 48 1 6
        4069 512 4077 512) :=
  b6r2a_03bbba_gOddSeg 6 4069 512 (by decide) 4077 512 (by decide)
    b6r2a_03bbba_od6_g0_boxes rfl b6r2a_03bbba_od6_g0_ok

private theorem b6r2a_03bbba_od7_g0_0 :
    b6r2a_03bbba_odBoxOk 7
      ⟨4531, 4533, 512, 46, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od7_g0_1 :
    b6r2a_03bbba_odBoxOk 7
      ⟨4533, 4535, 512, 46, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od7_g0_2 :
    b6r2a_03bbba_odBoxOk 7
      ⟨4535, 4537, 512, 46, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od7_g0_3 :
    b6r2a_03bbba_odBoxOk 7
      ⟨4537, 4539, 512, 46, 13, 1, false⟩ = true := by
  decide +kernel
private def b6r2a_03bbba_od7_g0_boxes : List OddFastBox :=
  [⟨4531, 4533, 512, 46, 14, 1, false⟩, ⟨4533, 4535, 512, 46, 14, 1, false⟩,
   ⟨4535, 4537, 512, 46, 14, 1, false⟩, ⟨4537, 4539, 512, 46, 13, 1, false⟩]
private theorem b6r2a_03bbba_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r2a_03bbba_pPos b6r2a_03bbba_pNeg b6r2a_03bbba_pPosCol b6r2a_03bbba_pNegCol
      41409 41416 111860 111870 80000 7 48 1 4539 512 4531 512 b6r2a_03bbba_od7_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od7_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od7_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od7_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od7_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b6r2a_03bbba_od7_g0 :
    OnRect 41409 41416 111860 111870 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r2a_03bbba_alpha 48 1 7
        4531 512 4539 512) :=
  b6r2a_03bbba_gOddSeg 7 4531 512 (by decide) 4539 512 (by decide)
    b6r2a_03bbba_od7_g0_boxes rfl b6r2a_03bbba_od7_g0_ok

private theorem b6r2a_03bbba_od8_g0_0 :
    b6r2a_03bbba_odBoxOk 8
      ⟨10371, 10379, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbba_od8_g0_1 :
    b6r2a_03bbba_odBoxOk 8
      ⟨10379, 10387, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
private def b6r2a_03bbba_od8_g0_boxes : List OddFastBox :=
  [⟨10371, 10379, 1024, 38, 11, 1, false⟩, ⟨10379, 10387, 1024, 38, 11, 1, false⟩]
private theorem b6r2a_03bbba_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r2a_03bbba_pPos b6r2a_03bbba_pNeg b6r2a_03bbba_pPosCol b6r2a_03bbba_pNegCol
      41409 41416 111860 111870 80000 8 48 1 10387 1024 10371 1024 b6r2a_03bbba_od8_g0_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2a_03bbba_od8_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6r2a_03bbba_od8_g0 :
    OnRect 41409 41416 111860 111870 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r2a_03bbba_alpha 48 1 8
        10371 1024 10387 1024) :=
  b6r2a_03bbba_gOddSeg 8 10371 1024 (by decide) 10387 1024 (by decide)
    b6r2a_03bbba_od8_g0_boxes rfl b6r2a_03bbba_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
