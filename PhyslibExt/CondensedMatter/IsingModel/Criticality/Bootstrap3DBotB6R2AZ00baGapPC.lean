/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2AZ00baCore

/-!
# Tile-level gap boxes for `b6r2az_00ba` (windows the parent `pcp007` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b6r2az_00ba_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b6r2az_00ba_m11 b6r2az_00ba_m12 b6r2az_00ba_m22
      b6r2az_00ba_m11Col b6r2az_00ba_m12Col b6r2az_00ba_m22Col
      b6r2az_00ba_hsI b6r2az_00ba_hσI b6r2az_00ba_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 20704 20708 55910 55915 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r2az_00ba_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6r2az_00ba_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b6r2az_00ba_m11 b6r2az_00ba_m12 b6r2az_00ba_m22
    b6r2az_00ba_m11Col b6r2az_00ba_m12Col b6r2az_00ba_m22Col
    (by decide) (by decide) (by decide) b6r2az_00ba_mat_ok
    b6r2az_00ba_m11Col_ok b6r2az_00ba_m12Col_ok b6r2az_00ba_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b6r2az_00ba_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b6r2az_00ba_pPos b6r2az_00ba_pNeg
      b6r2az_00ba_pPosCol b6r2az_00ba_pNegCol
      20704 20708 55910 55915 40000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 20704 20708 55910 55915 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r2az_00ba_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b6r2az_00ba_δ0I.Mem s35_scale
      (((55910 + 55915 - (20704 + 20708) : ℤ) : ℝ) / ((2 * 40000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b6r2az_00ba_hδI.Mem s35_scale
      (((55915 - 55910 + (20708 - 20704) : ℤ) : ℝ) / ((2 * 40000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r2az_00ba_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r2az_00ba_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b6r2az_00ba_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b6r2az_00ba_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6r2az_00ba_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b6r2az_00ba_psi_ok
    b6r2az_00ba_pPosCol_ok b6r2az_00ba_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b6r2az_00ba_ev2_g0_0 :
    b6r2az_00ba_evBoxOk 2
      ⟨768, 769, 256, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev2_g0_1 :
    b6r2az_00ba_evBoxOk 2
      ⟨769, 771, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev2_g0_2 :
    b6r2az_00ba_evBoxOk 2
      ⟨771, 772, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private def b6r2az_00ba_ev2_g0_boxes : List EvenFastBox :=
  [⟨768, 769, 256, 27, 9, 1⟩, ⟨769, 771, 256, 23, 7, 1⟩, ⟨771, 772, 256, 27, 7, 1⟩]
private theorem b6r2az_00ba_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b6r2az_00ba_m11 b6r2az_00ba_m12 b6r2az_00ba_m22
      b6r2az_00ba_m11Col b6r2az_00ba_m12Col b6r2az_00ba_m22Col
      b6r2az_00ba_hsI b6r2az_00ba_hσI b6r2az_00ba_heI
      2 48 1 772 256 768 256 b6r2az_00ba_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b6r2az_00ba_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r2az_00ba_ev2_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r2az_00ba_ev2_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem b6r2az_00ba_ev2_g0 :
    OnRect 20704 20708 55910 55915 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r2az_00ba_alpha 48 1 2
        768 256 772 256) :=
  b6r2az_00ba_gEvenSeg 2 768 256 (by decide) 772 256 (by decide)
    b6r2az_00ba_ev2_g0_boxes rfl b6r2az_00ba_ev2_g0_ok

private theorem b6r2az_00ba_ev4_g0_0 :
    b6r2az_00ba_evBoxOk 4
      ⟨1280, 1281, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev4_g0_1 :
    b6r2az_00ba_evBoxOk 4
      ⟨1281, 1282, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev4_g0_2 :
    b6r2az_00ba_evBoxOk 4
      ⟨1282, 1283, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev4_g0_3 :
    b6r2az_00ba_evBoxOk 4
      ⟨1283, 1284, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private def b6r2az_00ba_ev4_g0_boxes : List EvenFastBox :=
  [⟨1280, 1281, 256, 26, 7, 1⟩, ⟨1281, 1282, 256, 26, 7, 1⟩, ⟨1282, 1283, 256, 26, 7, 1⟩,
   ⟨1283, 1284, 256, 26, 7, 1⟩]
private theorem b6r2az_00ba_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b6r2az_00ba_m11 b6r2az_00ba_m12 b6r2az_00ba_m22
      b6r2az_00ba_m11Col b6r2az_00ba_m12Col b6r2az_00ba_m22Col
      b6r2az_00ba_hsI b6r2az_00ba_hσI b6r2az_00ba_heI
      4 48 1 1284 256 1280 256 b6r2az_00ba_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b6r2az_00ba_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r2az_00ba_ev4_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r2az_00ba_ev4_g0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) b6r2az_00ba_ev4_g0_3 <|
  checkEvenSegFast_nil (by decide)

private theorem b6r2az_00ba_ev4_g0 :
    OnRect 20704 20708 55910 55915 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r2az_00ba_alpha 48 1 4
        1280 256 1284 256) :=
  b6r2az_00ba_gEvenSeg 4 1280 256 (by decide) 1284 256 (by decide)
    b6r2az_00ba_ev4_g0_boxes rfl b6r2az_00ba_ev4_g0_ok

private theorem b6r2az_00ba_od0_g0_0 :
    b6r2az_00ba_odBoxOk 0
      ⟨3257, 3261, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od0_g0_1 :
    b6r2az_00ba_odBoxOk 0
      ⟨3261, 3265, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od0_g0_2 :
    b6r2az_00ba_odBoxOk 0
      ⟨3265, 3269, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od0_g0_3 :
    b6r2az_00ba_odBoxOk 0
      ⟨3269, 3273, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private def b6r2az_00ba_od0_g0_boxes : List OddFastBox :=
  [⟨3257, 3261, 512, 42, 14, 1, false⟩, ⟨3261, 3265, 512, 42, 14, 1, false⟩,
   ⟨3265, 3269, 512, 42, 14, 1, false⟩, ⟨3269, 3273, 512, 42, 13, 1, false⟩]
private theorem b6r2az_00ba_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r2az_00ba_pPos b6r2az_00ba_pNeg b6r2az_00ba_pPosCol b6r2az_00ba_pNegCol
      20704 20708 55910 55915 40000 0 48 1 3273 512 3257 512 b6r2az_00ba_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od0_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od0_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od0_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b6r2az_00ba_od0_g0 :
    OnRect 20704 20708 55910 55915 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r2az_00ba_alpha 48 1 0
        3257 512 3273 512) :=
  b6r2az_00ba_gOddSeg 0 3257 512 (by decide) 3273 512 (by decide)
    b6r2az_00ba_od0_g0_boxes rfl b6r2az_00ba_od0_g0_ok

private theorem b6r2az_00ba_od2_g0_0 :
    b6r2az_00ba_odBoxOk 2
      ⟨4153, 4163, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g0_1 :
    b6r2az_00ba_odBoxOk 2
      ⟨4163, 4173, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g0_2 :
    b6r2az_00ba_odBoxOk 2
      ⟨4173, 4178, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g0_3 :
    b6r2az_00ba_odBoxOk 2
      ⟨4178, 4183, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g0_4 :
    b6r2az_00ba_odBoxOk 2
      ⟨4183, 4188, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g0_5 :
    b6r2az_00ba_odBoxOk 2
      ⟨4188, 4193, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g0_6 :
    b6r2az_00ba_odBoxOk 2
      ⟨4193, 4198, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g0_7 :
    b6r2az_00ba_odBoxOk 2
      ⟨4198, 4203, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g0_8 :
    b6r2az_00ba_odBoxOk 2
      ⟨4203, 4208, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g0_9 :
    b6r2az_00ba_odBoxOk 2
      ⟨4208, 4213, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g0_10 :
    b6r2az_00ba_odBoxOk 2
      ⟨4213, 4218, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g0_11 :
    b6r2az_00ba_odBoxOk 2
      ⟨4218, 4223, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g0_12 :
    b6r2az_00ba_odBoxOk 2
      ⟨4223, 4228, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g0_13 :
    b6r2az_00ba_odBoxOk 2
      ⟨4228, 4233, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g0_14 :
    b6r2az_00ba_odBoxOk 2
      ⟨4233, 4238, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g0_15 :
    b6r2az_00ba_odBoxOk 2
      ⟨4238, 4243, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g0_16 :
    b6r2az_00ba_odBoxOk 2
      ⟨4243, 4248, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g0_17 :
    b6r2az_00ba_odBoxOk 2
      ⟨4248, 4253, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g0_18 :
    b6r2az_00ba_odBoxOk 2
      ⟨4253, 4258, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g0_19 :
    b6r2az_00ba_odBoxOk 2
      ⟨4258, 4263, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g0_20 :
    b6r2az_00ba_odBoxOk 2
      ⟨4263, 4273, 1024, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g0_21 :
    b6r2az_00ba_odBoxOk 2
      ⟨4273, 4283, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g0_22 :
    b6r2az_00ba_odBoxOk 2
      ⟨4283, 4293, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g0_23 :
    b6r2az_00ba_odBoxOk 2
      ⟨4293, 4303, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g0_24 :
    b6r2az_00ba_odBoxOk 2
      ⟨4303, 4313, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private def b6r2az_00ba_od2_g0_boxes : List OddFastBox :=
  [⟨4153, 4163, 1024, 44, 15, 1, false⟩, ⟨4163, 4173, 1024, 44, 16, 1, false⟩,
   ⟨4173, 4178, 1024, 50, 15, 1, false⟩, ⟨4178, 4183, 1024, 50, 15, 1, false⟩,
   ⟨4183, 4188, 1024, 50, 15, 1, false⟩, ⟨4188, 4193, 1024, 50, 15, 1, false⟩,
   ⟨4193, 4198, 1024, 50, 15, 1, false⟩, ⟨4198, 4203, 1024, 50, 15, 1, false⟩,
   ⟨4203, 4208, 1024, 50, 15, 1, false⟩, ⟨4208, 4213, 1024, 50, 15, 1, false⟩,
   ⟨4213, 4218, 1024, 50, 15, 1, false⟩, ⟨4218, 4223, 1024, 50, 15, 1, false⟩,
   ⟨4223, 4228, 1024, 50, 15, 1, false⟩, ⟨4228, 4233, 1024, 50, 15, 1, false⟩,
   ⟨4233, 4238, 1024, 50, 15, 1, false⟩, ⟨4238, 4243, 1024, 50, 15, 1, false⟩,
   ⟨4243, 4248, 1024, 50, 15, 1, false⟩, ⟨4248, 4253, 1024, 50, 15, 1, false⟩,
   ⟨4253, 4258, 1024, 50, 15, 1, false⟩, ⟨4258, 4263, 1024, 50, 15, 1, false⟩,
   ⟨4263, 4273, 1024, 44, 17, 1, false⟩, ⟨4273, 4283, 1024, 44, 16, 1, false⟩,
   ⟨4283, 4293, 1024, 44, 15, 1, false⟩, ⟨4293, 4303, 1024, 44, 15, 1, false⟩,
   ⟨4303, 4313, 1024, 44, 15, 1, false⟩]
private theorem b6r2az_00ba_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r2az_00ba_pPos b6r2az_00ba_pNeg b6r2az_00ba_pPosCol b6r2az_00ba_pNegCol
      20704 20708 55910 55915 40000 2 48 1 4313 1024 4153 1024 b6r2az_00ba_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g0_24 <|
  checkOddSegFast_nil (by decide)

private theorem b6r2az_00ba_od2_g0 :
    OnRect 20704 20708 55910 55915 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r2az_00ba_alpha 48 1 2
        4153 1024 4313 1024) :=
  b6r2az_00ba_gOddSeg 2 4153 1024 (by decide) 4313 1024 (by decide)
    b6r2az_00ba_od2_g0_boxes rfl b6r2az_00ba_od2_g0_ok

private theorem b6r2az_00ba_od2_g1_0 :
    b6r2az_00ba_odBoxOk 2
      ⟨11660, 11675, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g1_1 :
    b6r2az_00ba_odBoxOk 2
      ⟨11675, 11690, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g1_2 :
    b6r2az_00ba_odBoxOk 2
      ⟨11690, 11705, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g1_3 :
    b6r2az_00ba_odBoxOk 2
      ⟨11705, 11720, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g1_4 :
    b6r2az_00ba_odBoxOk 2
      ⟨11720, 11735, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g1_5 :
    b6r2az_00ba_odBoxOk 2
      ⟨11735, 11750, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g1_6 :
    b6r2az_00ba_odBoxOk 2
      ⟨11750, 11765, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g1_7 :
    b6r2az_00ba_odBoxOk 2
      ⟨11765, 11780, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g1_8 :
    b6r2az_00ba_odBoxOk 2
      ⟨11780, 11795, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g1_9 :
    b6r2az_00ba_odBoxOk 2
      ⟨11795, 11810, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g1_10 :
    b6r2az_00ba_odBoxOk 2
      ⟨11810, 11825, 2048, 49, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g1_11 :
    b6r2az_00ba_odBoxOk 2
      ⟨11825, 11840, 2048, 49, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g1_12 :
    b6r2az_00ba_odBoxOk 2
      ⟨11840, 11855, 2048, 49, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g1_13 :
    b6r2az_00ba_odBoxOk 2
      ⟨23710, 23725, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g1_14 :
    b6r2az_00ba_odBoxOk 2
      ⟨23725, 23740, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g1_15 :
    b6r2az_00ba_odBoxOk 2
      ⟨23740, 23755, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g1_16 :
    b6r2az_00ba_odBoxOk 2
      ⟨23755, 23770, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g1_17 :
    b6r2az_00ba_odBoxOk 2
      ⟨23770, 23785, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g1_18 :
    b6r2az_00ba_odBoxOk 2
      ⟨23785, 23800, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g1_19 :
    b6r2az_00ba_odBoxOk 2
      ⟨23800, 23815, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g1_20 :
    b6r2az_00ba_odBoxOk 2
      ⟨23815, 23830, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g1_21 :
    b6r2az_00ba_odBoxOk 2
      ⟨23830, 23845, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g1_22 :
    b6r2az_00ba_odBoxOk 2
      ⟨23845, 23860, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g1_23 :
    b6r2az_00ba_odBoxOk 2
      ⟨23860, 23875, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g1_24 :
    b6r2az_00ba_odBoxOk 2
      ⟨23875, 23890, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g1_25 :
    b6r2az_00ba_odBoxOk 2
      ⟨23890, 23905, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g1_26 :
    b6r2az_00ba_odBoxOk 2
      ⟨23905, 23920, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g1_27 :
    b6r2az_00ba_odBoxOk 2
      ⟨23920, 23935, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g1_28 :
    b6r2az_00ba_odBoxOk 2
      ⟨23935, 23950, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g1_29 :
    b6r2az_00ba_odBoxOk 2
      ⟨23950, 23965, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g1_30 :
    b6r2az_00ba_odBoxOk 2
      ⟨23965, 23980, 4096, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g1_31 :
    b6r2az_00ba_odBoxOk 2
      ⟨11990, 12005, 2048, 49, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g1_32 :
    b6r2az_00ba_odBoxOk 2
      ⟨12005, 12020, 2048, 49, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g1_33 :
    b6r2az_00ba_odBoxOk 2
      ⟨12020, 12035, 2048, 49, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g1_34 :
    b6r2az_00ba_odBoxOk 2
      ⟨12035, 12050, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g1_35 :
    b6r2az_00ba_odBoxOk 2
      ⟨12050, 12065, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g1_36 :
    b6r2az_00ba_odBoxOk 2
      ⟨12065, 12080, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g1_37 :
    b6r2az_00ba_odBoxOk 2
      ⟨12080, 12095, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g1_38 :
    b6r2az_00ba_odBoxOk 2
      ⟨12095, 12110, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g1_39 :
    b6r2az_00ba_odBoxOk 2
      ⟨12110, 12125, 2048, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od2_g1_40 :
    b6r2az_00ba_odBoxOk 2
      ⟨12125, 12140, 2048, 49, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r2az_00ba_od2_g1_boxes : List OddFastBox :=
  [⟨11660, 11675, 2048, 49, 14, 1, false⟩, ⟨11675, 11690, 2048, 49, 14, 1, false⟩,
   ⟨11690, 11705, 2048, 49, 15, 1, false⟩, ⟨11705, 11720, 2048, 49, 15, 1, false⟩,
   ⟨11720, 11735, 2048, 49, 15, 1, false⟩, ⟨11735, 11750, 2048, 49, 15, 1, false⟩,
   ⟨11750, 11765, 2048, 49, 15, 1, false⟩, ⟨11765, 11780, 2048, 49, 15, 1, false⟩,
   ⟨11780, 11795, 2048, 49, 15, 1, false⟩, ⟨11795, 11810, 2048, 49, 15, 1, false⟩,
   ⟨11810, 11825, 2048, 49, 16, 1, false⟩, ⟨11825, 11840, 2048, 49, 16, 1, false⟩,
   ⟨11840, 11855, 2048, 49, 17, 1, false⟩, ⟨23710, 23725, 4096, 49, 15, 1, false⟩,
   ⟨23725, 23740, 4096, 49, 15, 1, false⟩, ⟨23740, 23755, 4096, 49, 15, 1, false⟩,
   ⟨23755, 23770, 4096, 49, 15, 1, false⟩, ⟨23770, 23785, 4096, 49, 15, 1, false⟩,
   ⟨23785, 23800, 4096, 49, 15, 1, false⟩, ⟨23800, 23815, 4096, 49, 15, 1, false⟩,
   ⟨23815, 23830, 4096, 49, 15, 1, false⟩, ⟨23830, 23845, 4096, 49, 15, 1, false⟩,
   ⟨23845, 23860, 4096, 49, 15, 1, false⟩, ⟨23860, 23875, 4096, 49, 15, 1, false⟩,
   ⟨23875, 23890, 4096, 49, 15, 1, false⟩, ⟨23890, 23905, 4096, 49, 15, 1, false⟩,
   ⟨23905, 23920, 4096, 49, 15, 1, false⟩, ⟨23920, 23935, 4096, 49, 15, 1, false⟩,
   ⟨23935, 23950, 4096, 49, 15, 1, false⟩, ⟨23950, 23965, 4096, 49, 15, 1, false⟩,
   ⟨23965, 23980, 4096, 49, 15, 1, false⟩, ⟨11990, 12005, 2048, 49, 17, 1, false⟩,
   ⟨12005, 12020, 2048, 49, 16, 1, false⟩, ⟨12020, 12035, 2048, 49, 16, 1, false⟩,
   ⟨12035, 12050, 2048, 49, 15, 1, false⟩, ⟨12050, 12065, 2048, 49, 15, 1, false⟩,
   ⟨12065, 12080, 2048, 49, 15, 1, false⟩, ⟨12080, 12095, 2048, 49, 15, 1, false⟩,
   ⟨12095, 12110, 2048, 49, 15, 1, false⟩, ⟨12110, 12125, 2048, 49, 15, 1, false⟩,
   ⟨12125, 12140, 2048, 49, 14, 1, false⟩]
private theorem b6r2az_00ba_od2_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r2az_00ba_pPos b6r2az_00ba_pNeg b6r2az_00ba_pPosCol b6r2az_00ba_pNegCol
      20704 20708 55910 55915 40000 2 48 1 12140 2048 11660 2048 b6r2az_00ba_od2_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_27 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_28 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_29 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_30 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_31 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_32 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_33 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_34 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_35 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_36 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_37 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_38 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_39 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od2_g1_40 <|
  checkOddSegFast_nil (by decide)

private theorem b6r2az_00ba_od2_g1 :
    OnRect 20704 20708 55910 55915 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r2az_00ba_alpha 48 1 2
        11660 2048 12140 2048) :=
  b6r2az_00ba_gOddSeg 2 11660 2048 (by decide) 12140 2048 (by decide)
    b6r2az_00ba_od2_g1_boxes rfl b6r2az_00ba_od2_g1_ok

private theorem b6r2az_00ba_od3_g0_0 :
    b6r2az_00ba_odBoxOk 3
      ⟨2354, 2357, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od3_g0_1 :
    b6r2az_00ba_odBoxOk 3
      ⟨2357, 2360, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od3_g0_2 :
    b6r2az_00ba_odBoxOk 3
      ⟨4720, 4723, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od3_g0_3 :
    b6r2az_00ba_odBoxOk 3
      ⟨4723, 4726, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od3_g0_4 :
    b6r2az_00ba_odBoxOk 3
      ⟨4726, 4729, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od3_g0_5 :
    b6r2az_00ba_odBoxOk 3
      ⟨4729, 4732, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od3_g0_6 :
    b6r2az_00ba_odBoxOk 3
      ⟨4732, 4735, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od3_g0_7 :
    b6r2az_00ba_odBoxOk 3
      ⟨4735, 4738, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od3_g0_8 :
    b6r2az_00ba_odBoxOk 3
      ⟨4738, 4741, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od3_g0_9 :
    b6r2az_00ba_odBoxOk 3
      ⟨4741, 4744, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od3_g0_10 :
    b6r2az_00ba_odBoxOk 3
      ⟨9488, 9491, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od3_g0_11 :
    b6r2az_00ba_odBoxOk 3
      ⟨9491, 9494, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od3_g0_12 :
    b6r2az_00ba_odBoxOk 3
      ⟨9494, 9497, 2048, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od3_g0_13 :
    b6r2az_00ba_odBoxOk 3
      ⟨9497, 9500, 2048, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od3_g0_14 :
    b6r2az_00ba_odBoxOk 3
      ⟨9500, 9503, 2048, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od3_g0_15 :
    b6r2az_00ba_odBoxOk 3
      ⟨9503, 9506, 2048, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od3_g0_16 :
    b6r2az_00ba_odBoxOk 3
      ⟨9506, 9509, 2048, 50, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od3_g0_17 :
    b6r2az_00ba_odBoxOk 3
      ⟨9509, 9512, 2048, 50, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od3_g0_18 :
    b6r2az_00ba_odBoxOk 3
      ⟨9512, 9515, 2048, 50, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od3_g0_19 :
    b6r2az_00ba_odBoxOk 3
      ⟨9515, 9518, 2048, 50, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od3_g0_20 :
    b6r2az_00ba_odBoxOk 3
      ⟨9518, 9521, 2048, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od3_g0_21 :
    b6r2az_00ba_odBoxOk 3
      ⟨9521, 9524, 2048, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od3_g0_22 :
    b6r2az_00ba_odBoxOk 3
      ⟨9524, 9527, 2048, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od3_g0_23 :
    b6r2az_00ba_odBoxOk 3
      ⟨9527, 9530, 2048, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od3_g0_24 :
    b6r2az_00ba_odBoxOk 3
      ⟨9530, 9533, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od3_g0_25 :
    b6r2az_00ba_odBoxOk 3
      ⟨9533, 9539, 2048, 50, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od3_g0_26 :
    b6r2az_00ba_odBoxOk 3
      ⟨9539, 9545, 2048, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od3_g0_27 :
    b6r2az_00ba_odBoxOk 3
      ⟨9545, 9551, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od3_g0_28 :
    b6r2az_00ba_odBoxOk 3
      ⟨9551, 9557, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od3_g0_29 :
    b6r2az_00ba_odBoxOk 3
      ⟨9557, 9563, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od3_g0_30 :
    b6r2az_00ba_odBoxOk 3
      ⟨9563, 9569, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od3_g0_31 :
    b6r2az_00ba_odBoxOk 3
      ⟨9569, 9575, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od3_g0_32 :
    b6r2az_00ba_odBoxOk 3
      ⟨9575, 9587, 2048, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od3_g0_33 :
    b6r2az_00ba_odBoxOk 3
      ⟨19174, 19195, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od3_g0_34 :
    b6r2az_00ba_odBoxOk 3
      ⟨19195, 19216, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private def b6r2az_00ba_od3_g0_boxes : List OddFastBox :=
  [⟨2354, 2357, 512, 50, 16, 1, false⟩, ⟨2357, 2360, 512, 50, 17, 1, false⟩,
   ⟨4720, 4723, 1024, 50, 15, 1, false⟩, ⟨4723, 4726, 1024, 50, 15, 1, false⟩,
   ⟨4726, 4729, 1024, 50, 15, 1, false⟩, ⟨4729, 4732, 1024, 50, 16, 1, false⟩,
   ⟨4732, 4735, 1024, 50, 16, 1, false⟩, ⟨4735, 4738, 1024, 50, 16, 1, false⟩,
   ⟨4738, 4741, 1024, 50, 17, 1, false⟩, ⟨4741, 4744, 1024, 50, 18, 1, false⟩,
   ⟨9488, 9491, 2048, 50, 16, 1, false⟩, ⟨9491, 9494, 2048, 50, 16, 1, false⟩,
   ⟨9494, 9497, 2048, 50, 17, 1, false⟩, ⟨9497, 9500, 2048, 50, 17, 1, false⟩,
   ⟨9500, 9503, 2048, 50, 18, 1, false⟩, ⟨9503, 9506, 2048, 50, 18, 1, false⟩,
   ⟨9506, 9509, 2048, 50, 20, 1, false⟩, ⟨9509, 9512, 2048, 50, 20, 1, false⟩,
   ⟨9512, 9515, 2048, 50, 20, 1, false⟩, ⟨9515, 9518, 2048, 50, 19, 1, false⟩,
   ⟨9518, 9521, 2048, 50, 18, 1, false⟩, ⟨9521, 9524, 2048, 50, 18, 1, false⟩,
   ⟨9524, 9527, 2048, 50, 17, 1, false⟩, ⟨9527, 9530, 2048, 50, 17, 1, false⟩,
   ⟨9530, 9533, 2048, 50, 16, 1, false⟩, ⟨9533, 9539, 2048, 50, 19, 1, false⟩,
   ⟨9539, 9545, 2048, 50, 17, 1, false⟩, ⟨9545, 9551, 2048, 50, 16, 1, false⟩,
   ⟨9551, 9557, 2048, 50, 16, 1, false⟩, ⟨9557, 9563, 2048, 50, 16, 1, false⟩,
   ⟨9563, 9569, 2048, 50, 16, 1, false⟩, ⟨9569, 9575, 2048, 50, 15, 1, false⟩,
   ⟨9575, 9587, 2048, 50, 18, 1, false⟩, ⟨19174, 19195, 4096, 50, 16, 1, false⟩,
   ⟨19195, 19216, 4096, 50, 15, 1, false⟩]
private theorem b6r2az_00ba_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r2az_00ba_pPos b6r2az_00ba_pNeg b6r2az_00ba_pPosCol b6r2az_00ba_pNegCol
      20704 20708 55910 55915 40000 3 48 1 19216 4096 2354 512 b6r2az_00ba_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od3_g0_34 <|
  checkOddSegFast_nil (by decide)

private theorem b6r2az_00ba_od3_g0 :
    OnRect 20704 20708 55910 55915 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r2az_00ba_alpha 48 1 3
        2354 512 19216 4096) :=
  b6r2az_00ba_gOddSeg 3 2354 512 (by decide) 19216 4096 (by decide)
    b6r2az_00ba_od3_g0_boxes rfl b6r2az_00ba_od3_g0_ok

private theorem b6r2az_00ba_od4_g0_0 :
    b6r2az_00ba_odBoxOk 4
      ⟨782, 783, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od4_g0_1 :
    b6r2az_00ba_odBoxOk 4
      ⟨783, 784, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od4_g0_2 :
    b6r2az_00ba_odBoxOk 4
      ⟨784, 785, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od4_g0_3 :
    b6r2az_00ba_odBoxOk 4
      ⟨785, 786, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r2az_00ba_od4_g0_boxes : List OddFastBox :=
  [⟨782, 783, 128, 42, 15, 1, false⟩, ⟨783, 784, 128, 42, 15, 1, false⟩,
   ⟨784, 785, 128, 42, 15, 1, false⟩, ⟨785, 786, 128, 42, 14, 1, false⟩]
private theorem b6r2az_00ba_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r2az_00ba_pPos b6r2az_00ba_pNeg b6r2az_00ba_pPosCol b6r2az_00ba_pNegCol
      20704 20708 55910 55915 40000 4 48 1 786 128 782 128 b6r2az_00ba_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od4_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b6r2az_00ba_od4_g0 :
    OnRect 20704 20708 55910 55915 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r2az_00ba_alpha 48 1 4
        782 128 786 128) :=
  b6r2az_00ba_gOddSeg 4 782 128 (by decide) 786 128 (by decide)
    b6r2az_00ba_od4_g0_boxes rfl b6r2az_00ba_od4_g0_ok

private theorem b6r2az_00ba_od5_g0_0 :
    b6r2az_00ba_odBoxOk 5
      ⟨6727, 6734, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g0_1 :
    b6r2az_00ba_odBoxOk 5
      ⟨6734, 6741, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g0_2 :
    b6r2az_00ba_odBoxOk 5
      ⟨13482, 13489, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g0_3 :
    b6r2az_00ba_odBoxOk 5
      ⟨13489, 13496, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g0_4 :
    b6r2az_00ba_odBoxOk 5
      ⟨13496, 13503, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g0_5 :
    b6r2az_00ba_odBoxOk 5
      ⟨13503, 13510, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g0_6 :
    b6r2az_00ba_odBoxOk 5
      ⟨13510, 13517, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g0_7 :
    b6r2az_00ba_odBoxOk 5
      ⟨13517, 13524, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g0_8 :
    b6r2az_00ba_odBoxOk 5
      ⟨13524, 13531, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g0_9 :
    b6r2az_00ba_odBoxOk 5
      ⟨13531, 13538, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g0_10 :
    b6r2az_00ba_odBoxOk 5
      ⟨13538, 13545, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g0_11 :
    b6r2az_00ba_odBoxOk 5
      ⟨13545, 13552, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g0_12 :
    b6r2az_00ba_odBoxOk 5
      ⟨13552, 13559, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g0_13 :
    b6r2az_00ba_odBoxOk 5
      ⟨13559, 13566, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g0_14 :
    b6r2az_00ba_odBoxOk 5
      ⟨13566, 13573, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g0_15 :
    b6r2az_00ba_odBoxOk 5
      ⟨13573, 13580, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g0_16 :
    b6r2az_00ba_odBoxOk 5
      ⟨13580, 13587, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g0_17 :
    b6r2az_00ba_odBoxOk 5
      ⟨13587, 13594, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g0_18 :
    b6r2az_00ba_odBoxOk 5
      ⟨6797, 6804, 1024, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g0_19 :
    b6r2az_00ba_odBoxOk 5
      ⟨6804, 6811, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g0_20 :
    b6r2az_00ba_odBoxOk 5
      ⟨6811, 6818, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g0_21 :
    b6r2az_00ba_odBoxOk 5
      ⟨6818, 6825, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g0_22 :
    b6r2az_00ba_odBoxOk 5
      ⟨6825, 6832, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g0_23 :
    b6r2az_00ba_odBoxOk 5
      ⟨6832, 6839, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
private def b6r2az_00ba_od5_g0_boxes : List OddFastBox :=
  [⟨6727, 6734, 1024, 48, 16, 1, false⟩, ⟨6734, 6741, 1024, 48, 16, 1, false⟩,
   ⟨13482, 13489, 2048, 48, 14, 1, false⟩, ⟨13489, 13496, 2048, 48, 14, 1, false⟩,
   ⟨13496, 13503, 2048, 48, 14, 1, false⟩, ⟨13503, 13510, 2048, 48, 14, 1, false⟩,
   ⟨13510, 13517, 2048, 48, 14, 1, false⟩, ⟨13517, 13524, 2048, 48, 14, 1, false⟩,
   ⟨13524, 13531, 2048, 48, 14, 1, false⟩, ⟨13531, 13538, 2048, 48, 14, 1, false⟩,
   ⟨13538, 13545, 2048, 48, 14, 1, false⟩, ⟨13545, 13552, 2048, 48, 14, 1, false⟩,
   ⟨13552, 13559, 2048, 48, 14, 1, false⟩, ⟨13559, 13566, 2048, 48, 14, 1, false⟩,
   ⟨13566, 13573, 2048, 48, 14, 1, false⟩, ⟨13573, 13580, 2048, 48, 14, 1, false⟩,
   ⟨13580, 13587, 2048, 48, 14, 1, false⟩, ⟨13587, 13594, 2048, 48, 14, 1, false⟩,
   ⟨6797, 6804, 1024, 48, 17, 1, false⟩, ⟨6804, 6811, 1024, 48, 16, 1, false⟩,
   ⟨6811, 6818, 1024, 48, 16, 1, false⟩, ⟨6818, 6825, 1024, 48, 15, 1, false⟩,
   ⟨6825, 6832, 1024, 48, 15, 1, false⟩, ⟨6832, 6839, 1024, 48, 15, 1, false⟩]
private theorem b6r2az_00ba_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r2az_00ba_pPos b6r2az_00ba_pNeg b6r2az_00ba_pPosCol b6r2az_00ba_pNegCol
      20704 20708 55910 55915 40000 5 48 1 6839 1024 6727 1024 b6r2az_00ba_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g0_23 <|
  checkOddSegFast_nil (by decide)

private theorem b6r2az_00ba_od5_g0 :
    OnRect 20704 20708 55910 55915 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r2az_00ba_alpha 48 1 5
        6727 1024 6839 1024) :=
  b6r2az_00ba_gOddSeg 5 6727 1024 (by decide) 6839 1024 (by decide)
    b6r2az_00ba_od5_g0_boxes rfl b6r2az_00ba_od5_g0_ok

private theorem b6r2az_00ba_od5_g1_0 :
    b6r2az_00ba_odBoxOk 5
      ⟨3553, 3557, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g1_1 :
    b6r2az_00ba_odBoxOk 5
      ⟨3557, 3561, 512, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g1_2 :
    b6r2az_00ba_odBoxOk 5
      ⟨3561, 3565, 512, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g1_3 :
    b6r2az_00ba_odBoxOk 5
      ⟨3565, 3569, 512, 42, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g1_4 :
    b6r2az_00ba_odBoxOk 5
      ⟨3569, 3571, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g1_5 :
    b6r2az_00ba_odBoxOk 5
      ⟨3571, 3573, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g1_6 :
    b6r2az_00ba_odBoxOk 5
      ⟨3573, 3575, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g1_7 :
    b6r2az_00ba_odBoxOk 5
      ⟨3575, 3577, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g1_8 :
    b6r2az_00ba_odBoxOk 5
      ⟨3577, 3579, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g1_9 :
    b6r2az_00ba_odBoxOk 5
      ⟨3579, 3581, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g1_10 :
    b6r2az_00ba_odBoxOk 5
      ⟨3581, 3583, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g1_11 :
    b6r2az_00ba_odBoxOk 5
      ⟨3583, 3585, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g1_12 :
    b6r2az_00ba_odBoxOk 5
      ⟨3585, 3587, 512, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g1_13 :
    b6r2az_00ba_odBoxOk 5
      ⟨3587, 3589, 512, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g1_14 :
    b6r2az_00ba_odBoxOk 5
      ⟨3589, 3591, 512, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g1_15 :
    b6r2az_00ba_odBoxOk 5
      ⟨3591, 3593, 512, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g1_16 :
    b6r2az_00ba_odBoxOk 5
      ⟨3593, 3595, 512, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g1_17 :
    b6r2az_00ba_odBoxOk 5
      ⟨3595, 3597, 512, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g1_18 :
    b6r2az_00ba_odBoxOk 5
      ⟨3597, 3599, 512, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g1_19 :
    b6r2az_00ba_odBoxOk 5
      ⟨3599, 3601, 512, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g1_20 :
    b6r2az_00ba_odBoxOk 5
      ⟨3601, 3605, 512, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g1_21 :
    b6r2az_00ba_odBoxOk 5
      ⟨3605, 3609, 512, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g1_22 :
    b6r2az_00ba_odBoxOk 5
      ⟨3609, 3613, 512, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od5_g1_23 :
    b6r2az_00ba_odBoxOk 5
      ⟨3613, 3617, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r2az_00ba_od5_g1_boxes : List OddFastBox :=
  [⟨3553, 3557, 512, 42, 15, 1, false⟩, ⟨3557, 3561, 512, 42, 16, 1, false⟩,
   ⟨3561, 3565, 512, 42, 16, 1, false⟩, ⟨3565, 3569, 512, 42, 17, 1, false⟩,
   ⟨3569, 3571, 512, 48, 14, 1, false⟩, ⟨3571, 3573, 512, 48, 14, 1, false⟩,
   ⟨3573, 3575, 512, 48, 14, 1, false⟩, ⟨3575, 3577, 512, 48, 14, 1, false⟩,
   ⟨3577, 3579, 512, 48, 14, 1, false⟩, ⟨3579, 3581, 512, 48, 14, 1, false⟩,
   ⟨3581, 3583, 512, 48, 14, 1, false⟩, ⟨3583, 3585, 512, 48, 14, 1, false⟩,
   ⟨3585, 3587, 512, 47, 14, 1, false⟩, ⟨3587, 3589, 512, 47, 14, 1, false⟩,
   ⟨3589, 3591, 512, 47, 14, 1, false⟩, ⟨3591, 3593, 512, 47, 14, 1, false⟩,
   ⟨3593, 3595, 512, 47, 14, 1, false⟩, ⟨3595, 3597, 512, 47, 14, 1, false⟩,
   ⟨3597, 3599, 512, 47, 14, 1, false⟩, ⟨3599, 3601, 512, 47, 14, 1, false⟩,
   ⟨3601, 3605, 512, 41, 16, 1, false⟩, ⟨3605, 3609, 512, 41, 16, 1, false⟩,
   ⟨3609, 3613, 512, 41, 15, 1, false⟩, ⟨3613, 3617, 512, 41, 14, 1, false⟩]
private theorem b6r2az_00ba_od5_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r2az_00ba_pPos b6r2az_00ba_pNeg b6r2az_00ba_pPosCol b6r2az_00ba_pNegCol
      20704 20708 55910 55915 40000 5 48 1 3617 512 3553 512 b6r2az_00ba_od5_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od5_g1_23 <|
  checkOddSegFast_nil (by decide)

private theorem b6r2az_00ba_od5_g1 :
    OnRect 20704 20708 55910 55915 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r2az_00ba_alpha 48 1 5
        3553 512 3617 512) :=
  b6r2az_00ba_gOddSeg 5 3553 512 (by decide) 3617 512 (by decide)
    b6r2az_00ba_od5_g1_boxes rfl b6r2az_00ba_od5_g1_ok

private theorem b6r2az_00ba_od6_g0_0 :
    b6r2az_00ba_odBoxOk 6
      ⟨4069, 4073, 512, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od6_g0_1 :
    b6r2az_00ba_odBoxOk 6
      ⟨4073, 4077, 512, 41, 15, 1, false⟩ = true := by
  decide +kernel
private def b6r2az_00ba_od6_g0_boxes : List OddFastBox :=
  [⟨4069, 4073, 512, 41, 15, 1, false⟩, ⟨4073, 4077, 512, 41, 15, 1, false⟩]
private theorem b6r2az_00ba_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r2az_00ba_pPos b6r2az_00ba_pNeg b6r2az_00ba_pPosCol b6r2az_00ba_pNegCol
      20704 20708 55910 55915 40000 6 48 1 4077 512 4069 512 b6r2az_00ba_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od6_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6r2az_00ba_od6_g0 :
    OnRect 20704 20708 55910 55915 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r2az_00ba_alpha 48 1 6
        4069 512 4077 512) :=
  b6r2az_00ba_gOddSeg 6 4069 512 (by decide) 4077 512 (by decide)
    b6r2az_00ba_od6_g0_boxes rfl b6r2az_00ba_od6_g0_ok

private theorem b6r2az_00ba_od7_g0_0 :
    b6r2az_00ba_odBoxOk 7
      ⟨4531, 4535, 512, 40, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od7_g0_1 :
    b6r2az_00ba_odBoxOk 7
      ⟨4535, 4539, 512, 40, 14, 1, false⟩ = true := by
  decide +kernel
private def b6r2az_00ba_od7_g0_boxes : List OddFastBox :=
  [⟨4531, 4535, 512, 40, 15, 1, false⟩, ⟨4535, 4539, 512, 40, 14, 1, false⟩]
private theorem b6r2az_00ba_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r2az_00ba_pPos b6r2az_00ba_pNeg b6r2az_00ba_pPosCol b6r2az_00ba_pNegCol
      20704 20708 55910 55915 40000 7 48 1 4539 512 4531 512 b6r2az_00ba_od7_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od7_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od7_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6r2az_00ba_od7_g0 :
    OnRect 20704 20708 55910 55915 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r2az_00ba_alpha 48 1 7
        4531 512 4539 512) :=
  b6r2az_00ba_gOddSeg 7 4531 512 (by decide) 4539 512 (by decide)
    b6r2az_00ba_od7_g0_boxes rfl b6r2az_00ba_od7_g0_ok

private theorem b6r2az_00ba_od8_g0_0 :
    b6r2az_00ba_odBoxOk 8
      ⟨10371, 10379, 1024, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_od8_g0_1 :
    b6r2az_00ba_odBoxOk 8
      ⟨10379, 10387, 1024, 38, 13, 1, false⟩ = true := by
  decide +kernel
private def b6r2az_00ba_od8_g0_boxes : List OddFastBox :=
  [⟨10371, 10379, 1024, 38, 13, 1, false⟩, ⟨10379, 10387, 1024, 38, 13, 1, false⟩]
private theorem b6r2az_00ba_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r2az_00ba_pPos b6r2az_00ba_pNeg b6r2az_00ba_pPosCol b6r2az_00ba_pNegCol
      20704 20708 55910 55915 40000 8 48 1 10387 1024 10371 1024 b6r2az_00ba_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r2az_00ba_od8_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b6r2az_00ba_od8_g0 :
    OnRect 20704 20708 55910 55915 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r2az_00ba_alpha 48 1 8
        10371 1024 10387 1024) :=
  b6r2az_00ba_gOddSeg 8 10371 1024 (by decide) 10387 1024 (by decide)
    b6r2az_00ba_od8_g0_boxes rfl b6r2az_00ba_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
