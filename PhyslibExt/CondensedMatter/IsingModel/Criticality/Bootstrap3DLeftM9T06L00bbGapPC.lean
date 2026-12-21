/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T06L00bbCore

/-!
# Tile-level gap boxes for `m9t06l_00bb` (windows the parent `pcp002` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m9t06l_00bb_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m9t06l_00bb_m11 m9t06l_00bb_m12 m9t06l_00bb_m22
      m9t06l_00bb_m11Col m9t06l_00bb_m12Col m9t06l_00bb_m22Col
      m9t06l_00bb_hsI m9t06l_00bb_hσI m9t06l_00bb_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4135 4136 11154 11156 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t06l_00bb_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t06l_00bb_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m9t06l_00bb_m11 m9t06l_00bb_m12 m9t06l_00bb_m22
    m9t06l_00bb_m11Col m9t06l_00bb_m12Col m9t06l_00bb_m22Col
    (by decide) (by decide) (by decide) m9t06l_00bb_mat_ok
    m9t06l_00bb_m11Col_ok m9t06l_00bb_m12Col_ok m9t06l_00bb_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m9t06l_00bb_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m9t06l_00bb_pPos m9t06l_00bb_pNeg
      m9t06l_00bb_pPosCol m9t06l_00bb_pNegCol
      4135 4136 11154 11156 8000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4135 4136 11154 11156 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t06l_00bb_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m9t06l_00bb_δ0I.Mem s35_scale
      (((11154 + 11156 - (4135 + 4136) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m9t06l_00bb_hδI.Mem s35_scale
      (((11156 - 11154 + (4136 - 4135) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t06l_00bb_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t06l_00bb_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m9t06l_00bb_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m9t06l_00bb_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t06l_00bb_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m9t06l_00bb_psi_ok
    m9t06l_00bb_pPosCol_ok m9t06l_00bb_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m9t06l_00bb_ev0_g0_0 :
    m9t06l_00bb_evBoxOk 0
      ⟨384, 385, 128, 23, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_ev0_g0_1 :
    m9t06l_00bb_evBoxOk 0
      ⟨385, 386, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private def m9t06l_00bb_ev0_g0_boxes : List EvenFastBox :=
  [⟨384, 385, 128, 23, 8, 1⟩, ⟨385, 386, 128, 23, 7, 1⟩]
private theorem m9t06l_00bb_ev0_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9t06l_00bb_m11 m9t06l_00bb_m12 m9t06l_00bb_m22
      m9t06l_00bb_m11Col m9t06l_00bb_m12Col m9t06l_00bb_m22Col
      m9t06l_00bb_hsI m9t06l_00bb_hσI m9t06l_00bb_heI
      0 48 1 386 128 384 128 m9t06l_00bb_ev0_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9t06l_00bb_ev0_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9t06l_00bb_ev0_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem m9t06l_00bb_ev0_g0 :
    OnRect 4135 4136 11154 11156 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t06l_00bb_alpha 48 1 0
        384 128 386 128) :=
  m9t06l_00bb_gEvenSeg 0 384 128 (by decide) 386 128 (by decide)
    m9t06l_00bb_ev0_g0_boxes rfl m9t06l_00bb_ev0_g0_ok

private theorem m9t06l_00bb_ev2_g0_0 :
    m9t06l_00bb_evBoxOk 2
      ⟨768, 769, 256, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_ev2_g0_1 :
    m9t06l_00bb_evBoxOk 2
      ⟨769, 771, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_ev2_g0_2 :
    m9t06l_00bb_evBoxOk 2
      ⟨771, 772, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private def m9t06l_00bb_ev2_g0_boxes : List EvenFastBox :=
  [⟨768, 769, 256, 27, 9, 1⟩, ⟨769, 771, 256, 23, 7, 1⟩, ⟨771, 772, 256, 27, 7, 1⟩]
private theorem m9t06l_00bb_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9t06l_00bb_m11 m9t06l_00bb_m12 m9t06l_00bb_m22
      m9t06l_00bb_m11Col m9t06l_00bb_m12Col m9t06l_00bb_m22Col
      m9t06l_00bb_hsI m9t06l_00bb_hσI m9t06l_00bb_heI
      2 48 1 772 256 768 256 m9t06l_00bb_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9t06l_00bb_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9t06l_00bb_ev2_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m9t06l_00bb_ev2_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem m9t06l_00bb_ev2_g0 :
    OnRect 4135 4136 11154 11156 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t06l_00bb_alpha 48 1 2
        768 256 772 256) :=
  m9t06l_00bb_gEvenSeg 2 768 256 (by decide) 772 256 (by decide)
    m9t06l_00bb_ev2_g0_boxes rfl m9t06l_00bb_ev2_g0_ok

private theorem m9t06l_00bb_ev4_g0_0 :
    m9t06l_00bb_evBoxOk 4
      ⟨640, 641, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_ev4_g0_1 :
    m9t06l_00bb_evBoxOk 4
      ⟨641, 642, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private def m9t06l_00bb_ev4_g0_boxes : List EvenFastBox :=
  [⟨640, 641, 128, 22, 7, 1⟩, ⟨641, 642, 128, 22, 7, 1⟩]
private theorem m9t06l_00bb_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9t06l_00bb_m11 m9t06l_00bb_m12 m9t06l_00bb_m22
      m9t06l_00bb_m11Col m9t06l_00bb_m12Col m9t06l_00bb_m22Col
      m9t06l_00bb_hsI m9t06l_00bb_hσI m9t06l_00bb_heI
      4 48 1 642 128 640 128 m9t06l_00bb_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9t06l_00bb_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9t06l_00bb_ev4_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem m9t06l_00bb_ev4_g0 :
    OnRect 4135 4136 11154 11156 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t06l_00bb_alpha 48 1 4
        640 128 642 128) :=
  m9t06l_00bb_gEvenSeg 4 640 128 (by decide) 642 128 (by decide)
    m9t06l_00bb_ev4_g0_boxes rfl m9t06l_00bb_ev4_g0_ok

private theorem m9t06l_00bb_od0_g0_0 :
    m9t06l_00bb_odBoxOk 0
      ⟨3315, 3322, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od0_g0_1 :
    m9t06l_00bb_odBoxOk 0
      ⟨3322, 3329, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od0_g0_2 :
    m9t06l_00bb_odBoxOk 0
      ⟨3329, 3336, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od0_g0_3 :
    m9t06l_00bb_odBoxOk 0
      ⟨3336, 3343, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od0_g0_4 :
    m9t06l_00bb_odBoxOk 0
      ⟨3343, 3350, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od0_g0_5 :
    m9t06l_00bb_odBoxOk 0
      ⟨3350, 3357, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od0_g0_6 :
    m9t06l_00bb_odBoxOk 0
      ⟨3357, 3364, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od0_g0_7 :
    m9t06l_00bb_odBoxOk 0
      ⟨3364, 3371, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t06l_00bb_od0_g0_boxes : List OddFastBox :=
  [⟨3315, 3322, 512, 42, 13, 1, false⟩, ⟨3322, 3329, 512, 42, 13, 1, false⟩,
   ⟨3329, 3336, 512, 42, 14, 1, false⟩, ⟨3336, 3343, 512, 42, 14, 1, false⟩,
   ⟨3343, 3350, 512, 42, 14, 1, false⟩, ⟨3350, 3357, 512, 42, 13, 1, false⟩,
   ⟨3357, 3364, 512, 42, 13, 1, false⟩, ⟨3364, 3371, 512, 42, 12, 1, false⟩]
private theorem m9t06l_00bb_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t06l_00bb_pPos m9t06l_00bb_pNeg m9t06l_00bb_pPosCol m9t06l_00bb_pNegCol
      4135 4136 11154 11156 8000 0 48 1 3371 512 3315 512 m9t06l_00bb_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od0_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od0_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od0_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od0_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od0_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od0_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od0_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t06l_00bb_od0_g0 :
    OnRect 4135 4136 11154 11156 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t06l_00bb_alpha 48 1 0
        3315 512 3371 512) :=
  m9t06l_00bb_gOddSeg 0 3315 512 (by decide) 3371 512 (by decide)
    m9t06l_00bb_od0_g0_boxes rfl m9t06l_00bb_od0_g0_ok

private theorem m9t06l_00bb_od2_g0_0 :
    m9t06l_00bb_odBoxOk 2
      ⟨3961, 3977, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_1 :
    m9t06l_00bb_odBoxOk 2
      ⟨3977, 3993, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_2 :
    m9t06l_00bb_odBoxOk 2
      ⟨3993, 4009, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_3 :
    m9t06l_00bb_odBoxOk 2
      ⟨4009, 4017, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_4 :
    m9t06l_00bb_odBoxOk 2
      ⟨4017, 4025, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_5 :
    m9t06l_00bb_odBoxOk 2
      ⟨4025, 4033, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_6 :
    m9t06l_00bb_odBoxOk 2
      ⟨4033, 4041, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_7 :
    m9t06l_00bb_odBoxOk 2
      ⟨4041, 4049, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_8 :
    m9t06l_00bb_odBoxOk 2
      ⟨4049, 4057, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_9 :
    m9t06l_00bb_odBoxOk 2
      ⟨4057, 4065, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_10 :
    m9t06l_00bb_odBoxOk 2
      ⟨4065, 4073, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_11 :
    m9t06l_00bb_odBoxOk 2
      ⟨4073, 4081, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_12 :
    m9t06l_00bb_odBoxOk 2
      ⟨4081, 4089, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_13 :
    m9t06l_00bb_odBoxOk 2
      ⟨4089, 4097, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_14 :
    m9t06l_00bb_odBoxOk 2
      ⟨4097, 4105, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_15 :
    m9t06l_00bb_odBoxOk 2
      ⟨4105, 4113, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_16 :
    m9t06l_00bb_odBoxOk 2
      ⟨4113, 4121, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_17 :
    m9t06l_00bb_odBoxOk 2
      ⟨4121, 4129, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_18 :
    m9t06l_00bb_odBoxOk 2
      ⟨4129, 4137, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_19 :
    m9t06l_00bb_odBoxOk 2
      ⟨4137, 4145, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_20 :
    m9t06l_00bb_odBoxOk 2
      ⟨4145, 4153, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_21 :
    m9t06l_00bb_odBoxOk 2
      ⟨4153, 4161, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_22 :
    m9t06l_00bb_odBoxOk 2
      ⟨4161, 4169, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_23 :
    m9t06l_00bb_odBoxOk 2
      ⟨4169, 4177, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_24 :
    m9t06l_00bb_odBoxOk 2
      ⟨4177, 4185, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_25 :
    m9t06l_00bb_odBoxOk 2
      ⟨4185, 4193, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_26 :
    m9t06l_00bb_odBoxOk 2
      ⟨4193, 4201, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_27 :
    m9t06l_00bb_odBoxOk 2
      ⟨4201, 4209, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_28 :
    m9t06l_00bb_odBoxOk 2
      ⟨4209, 4217, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_29 :
    m9t06l_00bb_odBoxOk 2
      ⟨4217, 4225, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_30 :
    m9t06l_00bb_odBoxOk 2
      ⟨4225, 4233, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_31 :
    m9t06l_00bb_odBoxOk 2
      ⟨4233, 4241, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_32 :
    m9t06l_00bb_odBoxOk 2
      ⟨4241, 4249, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_33 :
    m9t06l_00bb_odBoxOk 2
      ⟨4249, 4257, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_34 :
    m9t06l_00bb_odBoxOk 2
      ⟨4257, 4265, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_35 :
    m9t06l_00bb_odBoxOk 2
      ⟨4265, 4273, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_36 :
    m9t06l_00bb_odBoxOk 2
      ⟨4273, 4281, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_37 :
    m9t06l_00bb_odBoxOk 2
      ⟨4281, 4289, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_38 :
    m9t06l_00bb_odBoxOk 2
      ⟨4289, 4297, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_39 :
    m9t06l_00bb_odBoxOk 2
      ⟨4297, 4305, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_40 :
    m9t06l_00bb_odBoxOk 2
      ⟨4305, 4313, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_41 :
    m9t06l_00bb_odBoxOk 2
      ⟨4313, 4321, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_42 :
    m9t06l_00bb_odBoxOk 2
      ⟨4321, 4329, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_43 :
    m9t06l_00bb_odBoxOk 2
      ⟨4329, 4337, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_44 :
    m9t06l_00bb_odBoxOk 2
      ⟨4337, 4345, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_45 :
    m9t06l_00bb_odBoxOk 2
      ⟨4345, 4353, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_46 :
    m9t06l_00bb_odBoxOk 2
      ⟨4353, 4361, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_47 :
    m9t06l_00bb_odBoxOk 2
      ⟨4361, 4369, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_48 :
    m9t06l_00bb_odBoxOk 2
      ⟨4369, 4377, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_49 :
    m9t06l_00bb_odBoxOk 2
      ⟨4377, 4385, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_50 :
    m9t06l_00bb_odBoxOk 2
      ⟨4385, 4393, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_51 :
    m9t06l_00bb_odBoxOk 2
      ⟨4393, 4401, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_52 :
    m9t06l_00bb_odBoxOk 2
      ⟨4401, 4409, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_53 :
    m9t06l_00bb_odBoxOk 2
      ⟨4409, 4417, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_54 :
    m9t06l_00bb_odBoxOk 2
      ⟨4417, 4425, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_55 :
    m9t06l_00bb_odBoxOk 2
      ⟨4425, 4433, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_56 :
    m9t06l_00bb_odBoxOk 2
      ⟨4433, 4441, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_57 :
    m9t06l_00bb_odBoxOk 2
      ⟨4441, 4457, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_58 :
    m9t06l_00bb_odBoxOk 2
      ⟨4457, 4473, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_59 :
    m9t06l_00bb_odBoxOk 2
      ⟨4473, 4489, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_60 :
    m9t06l_00bb_odBoxOk 2
      ⟨4489, 4505, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_61 :
    m9t06l_00bb_odBoxOk 2
      ⟨4505, 4521, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_62 :
    m9t06l_00bb_odBoxOk 2
      ⟨4521, 4537, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_63 :
    m9t06l_00bb_odBoxOk 2
      ⟨4537, 4553, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_64 :
    m9t06l_00bb_odBoxOk 2
      ⟨4553, 4569, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_65 :
    m9t06l_00bb_odBoxOk 2
      ⟨4569, 4585, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_66 :
    m9t06l_00bb_odBoxOk 2
      ⟨4585, 4601, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_67 :
    m9t06l_00bb_odBoxOk 2
      ⟨4601, 4617, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_68 :
    m9t06l_00bb_odBoxOk 2
      ⟨4617, 4633, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_69 :
    m9t06l_00bb_odBoxOk 2
      ⟨4633, 4649, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_70 :
    m9t06l_00bb_odBoxOk 2
      ⟨4649, 4665, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_71 :
    m9t06l_00bb_odBoxOk 2
      ⟨4665, 4681, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_72 :
    m9t06l_00bb_odBoxOk 2
      ⟨4681, 4697, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_73 :
    m9t06l_00bb_odBoxOk 2
      ⟨4697, 4713, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_74 :
    m9t06l_00bb_odBoxOk 2
      ⟨4713, 4729, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_75 :
    m9t06l_00bb_odBoxOk 2
      ⟨4729, 4745, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_76 :
    m9t06l_00bb_odBoxOk 2
      ⟨4745, 4761, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_77 :
    m9t06l_00bb_odBoxOk 2
      ⟨4761, 4777, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_78 :
    m9t06l_00bb_odBoxOk 2
      ⟨4777, 4793, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_79 :
    m9t06l_00bb_odBoxOk 2
      ⟨4793, 4809, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_80 :
    m9t06l_00bb_odBoxOk 2
      ⟨4809, 4825, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_81 :
    m9t06l_00bb_odBoxOk 2
      ⟨4825, 4841, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_82 :
    m9t06l_00bb_odBoxOk 2
      ⟨4841, 4857, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_83 :
    m9t06l_00bb_odBoxOk 2
      ⟨4857, 4873, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_84 :
    m9t06l_00bb_odBoxOk 2
      ⟨4873, 4889, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_85 :
    m9t06l_00bb_odBoxOk 2
      ⟨4889, 4905, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_86 :
    m9t06l_00bb_odBoxOk 2
      ⟨4905, 4921, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_87 :
    m9t06l_00bb_odBoxOk 2
      ⟨4921, 4937, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_88 :
    m9t06l_00bb_odBoxOk 2
      ⟨4937, 4953, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_89 :
    m9t06l_00bb_odBoxOk 2
      ⟨4953, 4969, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_90 :
    m9t06l_00bb_odBoxOk 2
      ⟨4969, 4985, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_91 :
    m9t06l_00bb_odBoxOk 2
      ⟨4985, 5001, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_92 :
    m9t06l_00bb_odBoxOk 2
      ⟨5001, 5017, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_93 :
    m9t06l_00bb_odBoxOk 2
      ⟨5017, 5033, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_94 :
    m9t06l_00bb_odBoxOk 2
      ⟨5033, 5049, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_95 :
    m9t06l_00bb_odBoxOk 2
      ⟨5049, 5057, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_96 :
    m9t06l_00bb_odBoxOk 2
      ⟨5057, 5065, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_97 :
    m9t06l_00bb_odBoxOk 2
      ⟨5065, 5073, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_98 :
    m9t06l_00bb_odBoxOk 2
      ⟨5073, 5081, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_99 :
    m9t06l_00bb_odBoxOk 2
      ⟨5081, 5089, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_100 :
    m9t06l_00bb_odBoxOk 2
      ⟨5089, 5097, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_101 :
    m9t06l_00bb_odBoxOk 2
      ⟨5097, 5105, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_102 :
    m9t06l_00bb_odBoxOk 2
      ⟨5105, 5113, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_103 :
    m9t06l_00bb_odBoxOk 2
      ⟨5113, 5121, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_104 :
    m9t06l_00bb_odBoxOk 2
      ⟨5121, 5129, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_105 :
    m9t06l_00bb_odBoxOk 2
      ⟨5129, 5137, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_106 :
    m9t06l_00bb_odBoxOk 2
      ⟨5137, 5145, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_107 :
    m9t06l_00bb_odBoxOk 2
      ⟨5145, 5153, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_108 :
    m9t06l_00bb_odBoxOk 2
      ⟨5153, 5161, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_109 :
    m9t06l_00bb_odBoxOk 2
      ⟨5161, 5169, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_110 :
    m9t06l_00bb_odBoxOk 2
      ⟨5169, 5177, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_111 :
    m9t06l_00bb_odBoxOk 2
      ⟨5177, 5185, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_112 :
    m9t06l_00bb_odBoxOk 2
      ⟨5185, 5193, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_113 :
    m9t06l_00bb_odBoxOk 2
      ⟨5193, 5201, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_114 :
    m9t06l_00bb_odBoxOk 2
      ⟨5201, 5209, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_115 :
    m9t06l_00bb_odBoxOk 2
      ⟨5209, 5217, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_116 :
    m9t06l_00bb_odBoxOk 2
      ⟨5217, 5225, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_117 :
    m9t06l_00bb_odBoxOk 2
      ⟨5225, 5233, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_118 :
    m9t06l_00bb_odBoxOk 2
      ⟨5233, 5241, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_119 :
    m9t06l_00bb_odBoxOk 2
      ⟨5241, 5249, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_120 :
    m9t06l_00bb_odBoxOk 2
      ⟨5249, 5257, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_121 :
    m9t06l_00bb_odBoxOk 2
      ⟨5257, 5265, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_122 :
    m9t06l_00bb_odBoxOk 2
      ⟨5265, 5273, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_123 :
    m9t06l_00bb_odBoxOk 2
      ⟨5273, 5281, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_124 :
    m9t06l_00bb_odBoxOk 2
      ⟨5281, 5289, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_125 :
    m9t06l_00bb_odBoxOk 2
      ⟨5289, 5297, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_126 :
    m9t06l_00bb_odBoxOk 2
      ⟨5297, 5305, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_127 :
    m9t06l_00bb_odBoxOk 2
      ⟨5305, 5313, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_128 :
    m9t06l_00bb_odBoxOk 2
      ⟨5313, 5321, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_129 :
    m9t06l_00bb_odBoxOk 2
      ⟨5321, 5329, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_130 :
    m9t06l_00bb_odBoxOk 2
      ⟨5329, 5337, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_131 :
    m9t06l_00bb_odBoxOk 2
      ⟨5337, 5345, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_132 :
    m9t06l_00bb_odBoxOk 2
      ⟨5345, 5353, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_133 :
    m9t06l_00bb_odBoxOk 2
      ⟨5353, 5361, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_134 :
    m9t06l_00bb_odBoxOk 2
      ⟨5361, 5369, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_135 :
    m9t06l_00bb_odBoxOk 2
      ⟨5369, 5377, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_136 :
    m9t06l_00bb_odBoxOk 2
      ⟨5377, 5385, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_137 :
    m9t06l_00bb_odBoxOk 2
      ⟨5385, 5393, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_138 :
    m9t06l_00bb_odBoxOk 2
      ⟨5393, 5401, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_139 :
    m9t06l_00bb_odBoxOk 2
      ⟨5401, 5409, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_140 :
    m9t06l_00bb_odBoxOk 2
      ⟨5409, 5417, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_141 :
    m9t06l_00bb_odBoxOk 2
      ⟨5417, 5425, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_142 :
    m9t06l_00bb_odBoxOk 2
      ⟨5425, 5433, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_143 :
    m9t06l_00bb_odBoxOk 2
      ⟨5433, 5441, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_144 :
    m9t06l_00bb_odBoxOk 2
      ⟨5441, 5449, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_145 :
    m9t06l_00bb_odBoxOk 2
      ⟨5449, 5457, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_146 :
    m9t06l_00bb_odBoxOk 2
      ⟨5457, 5465, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_147 :
    m9t06l_00bb_odBoxOk 2
      ⟨5465, 5481, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_148 :
    m9t06l_00bb_odBoxOk 2
      ⟨5481, 5497, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_149 :
    m9t06l_00bb_odBoxOk 2
      ⟨5497, 5513, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_150 :
    m9t06l_00bb_odBoxOk 2
      ⟨5513, 5529, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_151 :
    m9t06l_00bb_odBoxOk 2
      ⟨5529, 5545, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_152 :
    m9t06l_00bb_odBoxOk 2
      ⟨5545, 5561, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_153 :
    m9t06l_00bb_odBoxOk 2
      ⟨5561, 5577, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_154 :
    m9t06l_00bb_odBoxOk 2
      ⟨5577, 5593, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_155 :
    m9t06l_00bb_odBoxOk 2
      ⟨5593, 5609, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_156 :
    m9t06l_00bb_odBoxOk 2
      ⟨5609, 5625, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_157 :
    m9t06l_00bb_odBoxOk 2
      ⟨5625, 5641, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_158 :
    m9t06l_00bb_odBoxOk 2
      ⟨5641, 5657, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_159 :
    m9t06l_00bb_odBoxOk 2
      ⟨5657, 5673, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_160 :
    m9t06l_00bb_odBoxOk 2
      ⟨5673, 5689, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_161 :
    m9t06l_00bb_odBoxOk 2
      ⟨5689, 5705, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_162 :
    m9t06l_00bb_odBoxOk 2
      ⟨5705, 5721, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_163 :
    m9t06l_00bb_odBoxOk 2
      ⟨5721, 5737, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_164 :
    m9t06l_00bb_odBoxOk 2
      ⟨5737, 5753, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_165 :
    m9t06l_00bb_odBoxOk 2
      ⟨5753, 5769, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_166 :
    m9t06l_00bb_odBoxOk 2
      ⟨5769, 5785, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_167 :
    m9t06l_00bb_odBoxOk 2
      ⟨5785, 5801, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_168 :
    m9t06l_00bb_odBoxOk 2
      ⟨5801, 5817, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_169 :
    m9t06l_00bb_odBoxOk 2
      ⟨5817, 5833, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_170 :
    m9t06l_00bb_odBoxOk 2
      ⟨5833, 5849, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_171 :
    m9t06l_00bb_odBoxOk 2
      ⟨5849, 5865, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_172 :
    m9t06l_00bb_odBoxOk 2
      ⟨5865, 5881, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_173 :
    m9t06l_00bb_odBoxOk 2
      ⟨5881, 5897, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_174 :
    m9t06l_00bb_odBoxOk 2
      ⟨5897, 5913, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_175 :
    m9t06l_00bb_odBoxOk 2
      ⟨5913, 5929, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_176 :
    m9t06l_00bb_odBoxOk 2
      ⟨5929, 5945, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_177 :
    m9t06l_00bb_odBoxOk 2
      ⟨5945, 5961, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_178 :
    m9t06l_00bb_odBoxOk 2
      ⟨5961, 5977, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_179 :
    m9t06l_00bb_odBoxOk 2
      ⟨5977, 5993, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_180 :
    m9t06l_00bb_odBoxOk 2
      ⟨5993, 6009, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_181 :
    m9t06l_00bb_odBoxOk 2
      ⟨6009, 6025, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_182 :
    m9t06l_00bb_odBoxOk 2
      ⟨6025, 6041, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_183 :
    m9t06l_00bb_odBoxOk 2
      ⟨6041, 6057, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_184 :
    m9t06l_00bb_odBoxOk 2
      ⟨6057, 6073, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_185 :
    m9t06l_00bb_odBoxOk 2
      ⟨6073, 6089, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_186 :
    m9t06l_00bb_odBoxOk 2
      ⟨6089, 6105, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_187 :
    m9t06l_00bb_odBoxOk 2
      ⟨6105, 6121, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_188 :
    m9t06l_00bb_odBoxOk 2
      ⟨6121, 6137, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_189 :
    m9t06l_00bb_odBoxOk 2
      ⟨6137, 6153, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_190 :
    m9t06l_00bb_odBoxOk 2
      ⟨6153, 6169, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_191 :
    m9t06l_00bb_odBoxOk 2
      ⟨6169, 6185, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_192 :
    m9t06l_00bb_odBoxOk 2
      ⟨6185, 6201, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_193 :
    m9t06l_00bb_odBoxOk 2
      ⟨6201, 6217, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_194 :
    m9t06l_00bb_odBoxOk 2
      ⟨6217, 6233, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_195 :
    m9t06l_00bb_odBoxOk 2
      ⟨6233, 6249, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_196 :
    m9t06l_00bb_odBoxOk 2
      ⟨6249, 6265, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_197 :
    m9t06l_00bb_odBoxOk 2
      ⟨6265, 6281, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_198 :
    m9t06l_00bb_odBoxOk 2
      ⟨6281, 6297, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_199 :
    m9t06l_00bb_odBoxOk 2
      ⟨6297, 6313, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_200 :
    m9t06l_00bb_odBoxOk 2
      ⟨6313, 6321, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_201 :
    m9t06l_00bb_odBoxOk 2
      ⟨6321, 6329, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_202 :
    m9t06l_00bb_odBoxOk 2
      ⟨6329, 6337, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_203 :
    m9t06l_00bb_odBoxOk 2
      ⟨6337, 6345, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_204 :
    m9t06l_00bb_odBoxOk 2
      ⟨6345, 6353, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_205 :
    m9t06l_00bb_odBoxOk 2
      ⟨6353, 6361, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_206 :
    m9t06l_00bb_odBoxOk 2
      ⟨6361, 6369, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_207 :
    m9t06l_00bb_odBoxOk 2
      ⟨6369, 6377, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_208 :
    m9t06l_00bb_odBoxOk 2
      ⟨6377, 6385, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_209 :
    m9t06l_00bb_odBoxOk 2
      ⟨6385, 6393, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_210 :
    m9t06l_00bb_odBoxOk 2
      ⟨6393, 6401, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_211 :
    m9t06l_00bb_odBoxOk 2
      ⟨6401, 6409, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_212 :
    m9t06l_00bb_odBoxOk 2
      ⟨6409, 6417, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_213 :
    m9t06l_00bb_odBoxOk 2
      ⟨6417, 6425, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_214 :
    m9t06l_00bb_odBoxOk 2
      ⟨6425, 6433, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_215 :
    m9t06l_00bb_odBoxOk 2
      ⟨6433, 6441, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_216 :
    m9t06l_00bb_odBoxOk 2
      ⟨6441, 6449, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_217 :
    m9t06l_00bb_odBoxOk 2
      ⟨6449, 6457, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_218 :
    m9t06l_00bb_odBoxOk 2
      ⟨6457, 6465, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_219 :
    m9t06l_00bb_odBoxOk 2
      ⟨6465, 6473, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_220 :
    m9t06l_00bb_odBoxOk 2
      ⟨6473, 6481, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_221 :
    m9t06l_00bb_odBoxOk 2
      ⟨6481, 6489, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_222 :
    m9t06l_00bb_odBoxOk 2
      ⟨6489, 6497, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_223 :
    m9t06l_00bb_odBoxOk 2
      ⟨6497, 6505, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_224 :
    m9t06l_00bb_odBoxOk 2
      ⟨6505, 6513, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_225 :
    m9t06l_00bb_odBoxOk 2
      ⟨6513, 6521, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_226 :
    m9t06l_00bb_odBoxOk 2
      ⟨6521, 6529, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_227 :
    m9t06l_00bb_odBoxOk 2
      ⟨6529, 6537, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_228 :
    m9t06l_00bb_odBoxOk 2
      ⟨6537, 6545, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_229 :
    m9t06l_00bb_odBoxOk 2
      ⟨6545, 6553, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_230 :
    m9t06l_00bb_odBoxOk 2
      ⟨6553, 6561, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_231 :
    m9t06l_00bb_odBoxOk 2
      ⟨6561, 6569, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_232 :
    m9t06l_00bb_odBoxOk 2
      ⟨6569, 6577, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_233 :
    m9t06l_00bb_odBoxOk 2
      ⟨6577, 6585, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_234 :
    m9t06l_00bb_odBoxOk 2
      ⟨6585, 6593, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_235 :
    m9t06l_00bb_odBoxOk 2
      ⟨6593, 6601, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_236 :
    m9t06l_00bb_odBoxOk 2
      ⟨6601, 6609, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_237 :
    m9t06l_00bb_odBoxOk 2
      ⟨6609, 6617, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_238 :
    m9t06l_00bb_odBoxOk 2
      ⟨6617, 6625, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_239 :
    m9t06l_00bb_odBoxOk 2
      ⟨6625, 6633, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_240 :
    m9t06l_00bb_odBoxOk 2
      ⟨6633, 6641, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_241 :
    m9t06l_00bb_odBoxOk 2
      ⟨6641, 6649, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_242 :
    m9t06l_00bb_odBoxOk 2
      ⟨6649, 6665, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_243 :
    m9t06l_00bb_odBoxOk 2
      ⟨6665, 6681, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_244 :
    m9t06l_00bb_odBoxOk 2
      ⟨6681, 6697, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_245 :
    m9t06l_00bb_odBoxOk 2
      ⟨6697, 6713, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_246 :
    m9t06l_00bb_odBoxOk 2
      ⟨6713, 6729, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_247 :
    m9t06l_00bb_odBoxOk 2
      ⟨6729, 6745, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_248 :
    m9t06l_00bb_odBoxOk 2
      ⟨6745, 6761, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od2_g0_249 :
    m9t06l_00bb_odBoxOk 2
      ⟨6761, 6777, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t06l_00bb_od2_g0_boxes_c0 : List OddFastBox :=
  [⟨3961, 3977, 1024, 45, 14, 1, false⟩, ⟨3977, 3993, 1024, 45, 15, 1, false⟩,
   ⟨3993, 4009, 1024, 45, 15, 1, false⟩, ⟨4009, 4017, 1024, 45, 13, 1, false⟩,
   ⟨4017, 4025, 1024, 45, 13, 1, false⟩, ⟨4025, 4033, 1024, 45, 13, 1, false⟩,
   ⟨4033, 4041, 1024, 45, 13, 1, false⟩, ⟨4041, 4049, 1024, 45, 14, 1, false⟩,
   ⟨4049, 4057, 1024, 45, 14, 1, false⟩, ⟨4057, 4065, 1024, 45, 14, 1, false⟩,
   ⟨4065, 4073, 1024, 45, 14, 1, false⟩, ⟨4073, 4081, 1024, 45, 14, 1, false⟩,
   ⟨4081, 4089, 1024, 45, 14, 1, false⟩, ⟨4089, 4097, 1024, 45, 15, 1, false⟩,
   ⟨4097, 4105, 1024, 44, 15, 1, false⟩, ⟨4105, 4113, 1024, 44, 15, 1, false⟩,
   ⟨4113, 4121, 1024, 44, 15, 1, false⟩, ⟨4121, 4129, 1024, 44, 15, 1, false⟩,
   ⟨4129, 4137, 1024, 44, 15, 1, false⟩, ⟨4137, 4145, 1024, 44, 15, 1, false⟩,
   ⟨4145, 4153, 1024, 44, 15, 1, false⟩, ⟨4153, 4161, 1024, 44, 16, 1, false⟩,
   ⟨4161, 4169, 1024, 44, 16, 1, false⟩, ⟨4169, 4177, 1024, 44, 16, 1, false⟩,
   ⟨4177, 4185, 1024, 44, 16, 1, false⟩, ⟨4185, 4193, 1024, 44, 16, 1, false⟩,
   ⟨4193, 4201, 1024, 44, 16, 1, false⟩, ⟨4201, 4209, 1024, 44, 16, 1, false⟩,
   ⟨4209, 4217, 1024, 44, 16, 1, false⟩, ⟨4217, 4225, 1024, 44, 16, 1, false⟩,
   ⟨4225, 4233, 1024, 44, 16, 1, false⟩, ⟨4233, 4241, 1024, 44, 15, 1, false⟩,
   ⟨4241, 4249, 1024, 44, 15, 1, false⟩, ⟨4249, 4257, 1024, 44, 15, 1, false⟩,
   ⟨4257, 4265, 1024, 44, 15, 1, false⟩, ⟨4265, 4273, 1024, 44, 15, 1, false⟩,
   ⟨4273, 4281, 1024, 44, 15, 1, false⟩, ⟨4281, 4289, 1024, 44, 15, 1, false⟩,
   ⟨4289, 4297, 1024, 44, 15, 1, false⟩, ⟨4297, 4305, 1024, 44, 15, 1, false⟩,
   ⟨4305, 4313, 1024, 44, 15, 1, false⟩, ⟨4313, 4321, 1024, 44, 14, 1, false⟩,
   ⟨4321, 4329, 1024, 44, 14, 1, false⟩, ⟨4329, 4337, 1024, 44, 14, 1, false⟩,
   ⟨4337, 4345, 1024, 44, 14, 1, false⟩, ⟨4345, 4353, 1024, 44, 14, 1, false⟩,
   ⟨4353, 4361, 1024, 44, 14, 1, false⟩, ⟨4361, 4369, 1024, 44, 14, 1, false⟩,
   ⟨4369, 4377, 1024, 44, 14, 1, false⟩, ⟨4377, 4385, 1024, 44, 14, 1, false⟩,
   ⟨4385, 4393, 1024, 44, 14, 1, false⟩, ⟨4393, 4401, 1024, 44, 14, 1, false⟩,
   ⟨4401, 4409, 1024, 44, 14, 1, false⟩, ⟨4409, 4417, 1024, 44, 14, 1, false⟩,
   ⟨4417, 4425, 1024, 44, 14, 1, false⟩, ⟨4425, 4433, 1024, 44, 13, 1, false⟩,
   ⟨4433, 4441, 1024, 44, 13, 1, false⟩, ⟨4441, 4457, 1024, 44, 15, 1, false⟩,
   ⟨4457, 4473, 1024, 44, 15, 1, false⟩, ⟨4473, 4489, 1024, 44, 15, 1, false⟩]
private def m9t06l_00bb_od2_g0_boxes_c1 : List OddFastBox :=
  [⟨4489, 4505, 1024, 44, 15, 1, false⟩, ⟨4505, 4521, 1024, 44, 15, 1, false⟩,
   ⟨4521, 4537, 1024, 44, 15, 1, false⟩, ⟨4537, 4553, 1024, 44, 15, 1, false⟩,
   ⟨4553, 4569, 1024, 44, 15, 1, false⟩, ⟨4569, 4585, 1024, 44, 14, 1, false⟩,
   ⟨4585, 4601, 1024, 44, 14, 1, false⟩, ⟨4601, 4617, 1024, 44, 14, 1, false⟩,
   ⟨4617, 4633, 1024, 44, 14, 1, false⟩, ⟨4633, 4649, 1024, 44, 14, 1, false⟩,
   ⟨4649, 4665, 1024, 44, 14, 1, false⟩, ⟨4665, 4681, 1024, 44, 14, 1, false⟩,
   ⟨4681, 4697, 1024, 44, 14, 1, false⟩, ⟨4697, 4713, 1024, 44, 14, 1, false⟩,
   ⟨4713, 4729, 1024, 44, 14, 1, false⟩, ⟨4729, 4745, 1024, 44, 14, 1, false⟩,
   ⟨4745, 4761, 1024, 44, 14, 1, false⟩, ⟨4761, 4777, 1024, 44, 14, 1, false⟩,
   ⟨4777, 4793, 1024, 44, 14, 1, false⟩, ⟨4793, 4809, 1024, 44, 14, 1, false⟩,
   ⟨4809, 4825, 1024, 44, 14, 1, false⟩, ⟨4825, 4841, 1024, 44, 14, 1, false⟩,
   ⟨4841, 4857, 1024, 44, 14, 1, false⟩, ⟨4857, 4873, 1024, 44, 15, 1, false⟩,
   ⟨4873, 4889, 1024, 44, 15, 1, false⟩, ⟨4889, 4905, 1024, 44, 15, 1, false⟩,
   ⟨4905, 4921, 1024, 44, 15, 1, false⟩, ⟨4921, 4937, 1024, 44, 15, 1, false⟩,
   ⟨4937, 4953, 1024, 44, 15, 1, false⟩, ⟨4953, 4969, 1024, 44, 15, 1, false⟩,
   ⟨4969, 4985, 1024, 44, 15, 1, false⟩, ⟨4985, 5001, 1024, 44, 15, 1, false⟩,
   ⟨5001, 5017, 1024, 44, 15, 1, false⟩, ⟨5017, 5033, 1024, 44, 15, 1, false⟩,
   ⟨5033, 5049, 1024, 44, 15, 1, false⟩, ⟨5049, 5057, 1024, 44, 13, 1, false⟩,
   ⟨5057, 5065, 1024, 44, 13, 1, false⟩, ⟨5065, 5073, 1024, 44, 13, 1, false⟩,
   ⟨5073, 5081, 1024, 44, 13, 1, false⟩, ⟨5081, 5089, 1024, 44, 13, 1, false⟩,
   ⟨5089, 5097, 1024, 44, 13, 1, false⟩, ⟨5097, 5105, 1024, 44, 13, 1, false⟩,
   ⟨5105, 5113, 1024, 44, 13, 1, false⟩, ⟨5113, 5121, 1024, 44, 14, 1, false⟩,
   ⟨5121, 5129, 1024, 43, 14, 1, false⟩, ⟨5129, 5137, 1024, 43, 14, 1, false⟩,
   ⟨5137, 5145, 1024, 43, 14, 1, false⟩, ⟨5145, 5153, 1024, 43, 14, 1, false⟩,
   ⟨5153, 5161, 1024, 43, 14, 1, false⟩, ⟨5161, 5169, 1024, 43, 14, 1, false⟩,
   ⟨5169, 5177, 1024, 43, 14, 1, false⟩, ⟨5177, 5185, 1024, 43, 14, 1, false⟩,
   ⟨5185, 5193, 1024, 43, 14, 1, false⟩, ⟨5193, 5201, 1024, 43, 14, 1, false⟩,
   ⟨5201, 5209, 1024, 43, 14, 1, false⟩, ⟨5209, 5217, 1024, 43, 14, 1, false⟩,
   ⟨5217, 5225, 1024, 43, 14, 1, false⟩, ⟨5225, 5233, 1024, 43, 14, 1, false⟩,
   ⟨5233, 5241, 1024, 43, 14, 1, false⟩, ⟨5241, 5249, 1024, 43, 14, 1, false⟩]
private def m9t06l_00bb_od2_g0_boxes_c2 : List OddFastBox :=
  [⟨5249, 5257, 1024, 43, 14, 1, false⟩, ⟨5257, 5265, 1024, 43, 14, 1, false⟩,
   ⟨5265, 5273, 1024, 43, 14, 1, false⟩, ⟨5273, 5281, 1024, 43, 14, 1, false⟩,
   ⟨5281, 5289, 1024, 43, 14, 1, false⟩, ⟨5289, 5297, 1024, 43, 14, 1, false⟩,
   ⟨5297, 5305, 1024, 43, 14, 1, false⟩, ⟨5305, 5313, 1024, 43, 14, 1, false⟩,
   ⟨5313, 5321, 1024, 43, 14, 1, false⟩, ⟨5321, 5329, 1024, 43, 14, 1, false⟩,
   ⟨5329, 5337, 1024, 43, 14, 1, false⟩, ⟨5337, 5345, 1024, 43, 14, 1, false⟩,
   ⟨5345, 5353, 1024, 43, 14, 1, false⟩, ⟨5353, 5361, 1024, 43, 14, 1, false⟩,
   ⟨5361, 5369, 1024, 43, 13, 1, false⟩, ⟨5369, 5377, 1024, 43, 13, 1, false⟩,
   ⟨5377, 5385, 1024, 43, 13, 1, false⟩, ⟨5385, 5393, 1024, 43, 13, 1, false⟩,
   ⟨5393, 5401, 1024, 43, 13, 1, false⟩, ⟨5401, 5409, 1024, 43, 13, 1, false⟩,
   ⟨5409, 5417, 1024, 43, 13, 1, false⟩, ⟨5417, 5425, 1024, 43, 13, 1, false⟩,
   ⟨5425, 5433, 1024, 43, 13, 1, false⟩, ⟨5433, 5441, 1024, 43, 13, 1, false⟩,
   ⟨5441, 5449, 1024, 43, 13, 1, false⟩, ⟨5449, 5457, 1024, 43, 13, 1, false⟩,
   ⟨5457, 5465, 1024, 43, 13, 1, false⟩, ⟨5465, 5481, 1024, 43, 15, 1, false⟩,
   ⟨5481, 5497, 1024, 43, 15, 1, false⟩, ⟨5497, 5513, 1024, 43, 15, 1, false⟩,
   ⟨5513, 5529, 1024, 43, 15, 1, false⟩, ⟨5529, 5545, 1024, 43, 15, 1, false⟩,
   ⟨5545, 5561, 1024, 43, 15, 1, false⟩, ⟨5561, 5577, 1024, 43, 15, 1, false⟩,
   ⟨5577, 5593, 1024, 43, 15, 1, false⟩, ⟨5593, 5609, 1024, 43, 14, 1, false⟩,
   ⟨5609, 5625, 1024, 43, 14, 1, false⟩, ⟨5625, 5641, 1024, 43, 14, 1, false⟩,
   ⟨5641, 5657, 1024, 43, 14, 1, false⟩, ⟨5657, 5673, 1024, 43, 14, 1, false⟩,
   ⟨5673, 5689, 1024, 43, 14, 1, false⟩, ⟨5689, 5705, 1024, 43, 14, 1, false⟩,
   ⟨5705, 5721, 1024, 43, 14, 1, false⟩, ⟨5721, 5737, 1024, 43, 14, 1, false⟩,
   ⟨5737, 5753, 1024, 43, 14, 1, false⟩, ⟨5753, 5769, 1024, 43, 14, 1, false⟩,
   ⟨5769, 5785, 1024, 43, 14, 1, false⟩, ⟨5785, 5801, 1024, 43, 14, 1, false⟩,
   ⟨5801, 5817, 1024, 43, 14, 1, false⟩, ⟨5817, 5833, 1024, 43, 14, 1, false⟩,
   ⟨5833, 5849, 1024, 43, 14, 1, false⟩, ⟨5849, 5865, 1024, 43, 14, 1, false⟩,
   ⟨5865, 5881, 1024, 43, 14, 1, false⟩, ⟨5881, 5897, 1024, 43, 14, 1, false⟩,
   ⟨5897, 5913, 1024, 43, 13, 1, false⟩, ⟨5913, 5929, 1024, 43, 13, 1, false⟩,
   ⟨5929, 5945, 1024, 43, 13, 1, false⟩, ⟨5945, 5961, 1024, 43, 13, 1, false⟩,
   ⟨5961, 5977, 1024, 43, 13, 1, false⟩, ⟨5977, 5993, 1024, 43, 13, 1, false⟩]
private def m9t06l_00bb_od2_g0_boxes_c3 : List OddFastBox :=
  [⟨5993, 6009, 1024, 43, 14, 1, false⟩, ⟨6009, 6025, 1024, 43, 14, 1, false⟩,
   ⟨6025, 6041, 1024, 43, 14, 1, false⟩, ⟨6041, 6057, 1024, 43, 14, 1, false⟩,
   ⟨6057, 6073, 1024, 43, 14, 1, false⟩, ⟨6073, 6089, 1024, 43, 14, 1, false⟩,
   ⟨6089, 6105, 1024, 43, 14, 1, false⟩, ⟨6105, 6121, 1024, 43, 14, 1, false⟩,
   ⟨6121, 6137, 1024, 43, 14, 1, false⟩, ⟨6137, 6153, 1024, 43, 14, 1, false⟩,
   ⟨6153, 6169, 1024, 42, 14, 1, false⟩, ⟨6169, 6185, 1024, 42, 14, 1, false⟩,
   ⟨6185, 6201, 1024, 42, 14, 1, false⟩, ⟨6201, 6217, 1024, 42, 14, 1, false⟩,
   ⟨6217, 6233, 1024, 42, 14, 1, false⟩, ⟨6233, 6249, 1024, 42, 15, 1, false⟩,
   ⟨6249, 6265, 1024, 42, 15, 1, false⟩, ⟨6265, 6281, 1024, 42, 15, 1, false⟩,
   ⟨6281, 6297, 1024, 42, 15, 1, false⟩, ⟨6297, 6313, 1024, 42, 15, 1, false⟩,
   ⟨6313, 6321, 1024, 42, 13, 1, false⟩, ⟨6321, 6329, 1024, 42, 13, 1, false⟩,
   ⟨6329, 6337, 1024, 42, 13, 1, false⟩, ⟨6337, 6345, 1024, 42, 13, 1, false⟩,
   ⟨6345, 6353, 1024, 42, 13, 1, false⟩, ⟨6353, 6361, 1024, 42, 13, 1, false⟩,
   ⟨6361, 6369, 1024, 42, 13, 1, false⟩, ⟨6369, 6377, 1024, 42, 13, 1, false⟩,
   ⟨6377, 6385, 1024, 42, 13, 1, false⟩, ⟨6385, 6393, 1024, 42, 13, 1, false⟩,
   ⟨6393, 6401, 1024, 42, 13, 1, false⟩, ⟨6401, 6409, 1024, 42, 13, 1, false⟩,
   ⟨6409, 6417, 1024, 42, 13, 1, false⟩, ⟨6417, 6425, 1024, 42, 13, 1, false⟩,
   ⟨6425, 6433, 1024, 42, 13, 1, false⟩, ⟨6433, 6441, 1024, 42, 13, 1, false⟩,
   ⟨6441, 6449, 1024, 42, 13, 1, false⟩, ⟨6449, 6457, 1024, 42, 13, 1, false⟩,
   ⟨6457, 6465, 1024, 42, 13, 1, false⟩, ⟨6465, 6473, 1024, 42, 13, 1, false⟩,
   ⟨6473, 6481, 1024, 42, 13, 1, false⟩, ⟨6481, 6489, 1024, 42, 14, 1, false⟩,
   ⟨6489, 6497, 1024, 42, 14, 1, false⟩, ⟨6497, 6505, 1024, 42, 14, 1, false⟩,
   ⟨6505, 6513, 1024, 42, 13, 1, false⟩, ⟨6513, 6521, 1024, 42, 13, 1, false⟩,
   ⟨6521, 6529, 1024, 42, 13, 1, false⟩, ⟨6529, 6537, 1024, 42, 13, 1, false⟩,
   ⟨6537, 6545, 1024, 42, 13, 1, false⟩, ⟨6545, 6553, 1024, 42, 13, 1, false⟩,
   ⟨6553, 6561, 1024, 42, 13, 1, false⟩, ⟨6561, 6569, 1024, 42, 13, 1, false⟩,
   ⟨6569, 6577, 1024, 42, 13, 1, false⟩, ⟨6577, 6585, 1024, 42, 13, 1, false⟩,
   ⟨6585, 6593, 1024, 42, 13, 1, false⟩, ⟨6593, 6601, 1024, 42, 13, 1, false⟩,
   ⟨6601, 6609, 1024, 42, 13, 1, false⟩, ⟨6609, 6617, 1024, 42, 13, 1, false⟩,
   ⟨6617, 6625, 1024, 42, 13, 1, false⟩, ⟨6625, 6633, 1024, 42, 13, 1, false⟩]
private def m9t06l_00bb_od2_g0_boxes_c4 : List OddFastBox :=
  [⟨6633, 6641, 1024, 42, 13, 1, false⟩, ⟨6641, 6649, 1024, 42, 13, 1, false⟩,
   ⟨6649, 6665, 1024, 42, 15, 1, false⟩, ⟨6665, 6681, 1024, 42, 14, 1, false⟩,
   ⟨6681, 6697, 1024, 42, 14, 1, false⟩, ⟨6697, 6713, 1024, 42, 14, 1, false⟩,
   ⟨6713, 6729, 1024, 42, 13, 1, false⟩, ⟨6729, 6745, 1024, 42, 13, 1, false⟩,
   ⟨6745, 6761, 1024, 42, 13, 1, false⟩, ⟨6761, 6777, 1024, 42, 13, 1, false⟩]
private def m9t06l_00bb_od2_g0_boxes : List OddFastBox :=
  m9t06l_00bb_od2_g0_boxes_c0 ++ m9t06l_00bb_od2_g0_boxes_c1 ++ m9t06l_00bb_od2_g0_boxes_c2 ++
  m9t06l_00bb_od2_g0_boxes_c3 ++ m9t06l_00bb_od2_g0_boxes_c4
private theorem m9t06l_00bb_od2_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t06l_00bb_pPos m9t06l_00bb_pNeg m9t06l_00bb_pPosCol m9t06l_00bb_pNegCol
      4135 4136 11154 11156 8000 2 48 1 6777 1024
      4489 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t06l_00bb_pPos m9t06l_00bb_pNeg m9t06l_00bb_pPosCol m9t06l_00bb_pNegCol
      4135 4136 11154 11156 8000 2 48 1 6777 1024
      3961 1024 (m9t06l_00bb_od2_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_59 <|
  hr
private theorem m9t06l_00bb_od2_g0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t06l_00bb_pPos m9t06l_00bb_pNeg m9t06l_00bb_pPosCol m9t06l_00bb_pNegCol
      4135 4136 11154 11156 8000 2 48 1 6777 1024
      5249 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t06l_00bb_pPos m9t06l_00bb_pNeg m9t06l_00bb_pPosCol m9t06l_00bb_pNegCol
      4135 4136 11154 11156 8000 2 48 1 6777 1024
      4489 1024 (m9t06l_00bb_od2_g0_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_83 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_84 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_85 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_86 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_87 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_88 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_89 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_90 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_91 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_92 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_93 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_94 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_95 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_96 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_97 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_98 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_99 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_100 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_101 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_102 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_103 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_104 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_105 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_106 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_107 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_108 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_109 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_110 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_111 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_112 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_113 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_114 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_115 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_116 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_117 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_118 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_119 <|
  hr
private theorem m9t06l_00bb_od2_g0_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t06l_00bb_pPos m9t06l_00bb_pNeg m9t06l_00bb_pPosCol m9t06l_00bb_pNegCol
      4135 4136 11154 11156 8000 2 48 1 6777 1024
      5993 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t06l_00bb_pPos m9t06l_00bb_pNeg m9t06l_00bb_pPosCol m9t06l_00bb_pNegCol
      4135 4136 11154 11156 8000 2 48 1 6777 1024
      5249 1024 (m9t06l_00bb_od2_g0_boxes_c2 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_120 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_121 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_122 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_123 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_124 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_125 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_126 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_127 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_128 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_129 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_130 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_131 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_132 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_133 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_134 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_135 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_136 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_137 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_138 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_139 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_140 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_141 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_142 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_143 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_144 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_145 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_146 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_147 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_148 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_149 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_150 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_151 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_152 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_153 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_154 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_155 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_156 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_157 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_158 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_159 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_160 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_161 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_162 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_163 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_164 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_165 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_166 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_167 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_168 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_169 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_170 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_171 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_172 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_173 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_174 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_175 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_176 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_177 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_178 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_179 <|
  hr
private theorem m9t06l_00bb_od2_g0_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t06l_00bb_pPos m9t06l_00bb_pNeg m9t06l_00bb_pPosCol m9t06l_00bb_pNegCol
      4135 4136 11154 11156 8000 2 48 1 6777 1024
      6633 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t06l_00bb_pPos m9t06l_00bb_pNeg m9t06l_00bb_pPosCol m9t06l_00bb_pNegCol
      4135 4136 11154 11156 8000 2 48 1 6777 1024
      5993 1024 (m9t06l_00bb_od2_g0_boxes_c3 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_180 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_181 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_182 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_183 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_184 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_185 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_186 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_187 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_188 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_189 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_190 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_191 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_192 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_193 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_194 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_195 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_196 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_197 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_198 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_199 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_200 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_201 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_202 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_203 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_204 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_205 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_206 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_207 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_208 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_209 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_210 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_211 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_212 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_213 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_214 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_215 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_216 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_217 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_218 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_219 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_220 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_221 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_222 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_223 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_224 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_225 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_226 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_227 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_228 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_229 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_230 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_231 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_232 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_233 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_234 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_235 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_236 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_237 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_238 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_239 <|
  hr
private theorem m9t06l_00bb_od2_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t06l_00bb_pPos m9t06l_00bb_pNeg m9t06l_00bb_pPosCol m9t06l_00bb_pNegCol
      4135 4136 11154 11156 8000 2 48 1 6777 1024
      6633 1024 m9t06l_00bb_od2_g0_boxes_c4 = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_240 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_241 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_242 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_243 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_244 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_245 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_246 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_247 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_248 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od2_g0_249 <|
  checkOddSegFast_nil (by decide)
private theorem m9t06l_00bb_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t06l_00bb_pPos m9t06l_00bb_pNeg m9t06l_00bb_pPosCol m9t06l_00bb_pNegCol
      4135 4136 11154 11156 8000 2 48 1 6777 1024
      3961 1024 m9t06l_00bb_od2_g0_boxes = true :=
  m9t06l_00bb_od2_g0_ok_s0 <|
  m9t06l_00bb_od2_g0_ok_s1 <|
  m9t06l_00bb_od2_g0_ok_s2 <|
  m9t06l_00bb_od2_g0_ok_s3 <|
  m9t06l_00bb_od2_g0_ok_last

private theorem m9t06l_00bb_od2_g0 :
    OnRect 4135 4136 11154 11156 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t06l_00bb_alpha 48 1 2
        3961 1024 6777 1024) :=
  m9t06l_00bb_gOddSeg 2 3961 1024 (by decide) 6777 1024 (by decide)
    m9t06l_00bb_od2_g0_boxes rfl m9t06l_00bb_od2_g0_ok

private theorem m9t06l_00bb_od3_g0_0 :
    m9t06l_00bb_odBoxOk 3
      ⟨512, 513, 128, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g0_1 :
    m9t06l_00bb_odBoxOk 3
      ⟨513, 514, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private def m9t06l_00bb_od3_g0_boxes : List OddFastBox :=
  [⟨512, 513, 128, 44, 16, 1, true⟩, ⟨513, 514, 128, 44, 13, 1, true⟩]
private theorem m9t06l_00bb_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t06l_00bb_pPos m9t06l_00bb_pNeg m9t06l_00bb_pPosCol m9t06l_00bb_pNegCol
      4135 4136 11154 11156 8000 3 48 1 514 128 512 128 m9t06l_00bb_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m9t06l_00bb_od3_g0 :
    OnRect 4135 4136 11154 11156 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t06l_00bb_alpha 48 1 3
        512 128 514 128) :=
  m9t06l_00bb_gOddSeg 3 512 128 (by decide) 514 128 (by decide)
    m9t06l_00bb_od3_g0_boxes rfl m9t06l_00bb_od3_g0_ok

private theorem m9t06l_00bb_od3_g1_0 :
    m9t06l_00bb_odBoxOk 3
      ⟨2304, 2309, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_1 :
    m9t06l_00bb_odBoxOk 3
      ⟨2309, 2314, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_2 :
    m9t06l_00bb_odBoxOk 3
      ⟨2314, 2319, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_3 :
    m9t06l_00bb_odBoxOk 3
      ⟨2319, 2324, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_4 :
    m9t06l_00bb_odBoxOk 3
      ⟨4648, 4653, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_5 :
    m9t06l_00bb_odBoxOk 3
      ⟨4653, 4658, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_6 :
    m9t06l_00bb_odBoxOk 3
      ⟨4658, 4663, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_7 :
    m9t06l_00bb_odBoxOk 3
      ⟨4663, 4668, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_8 :
    m9t06l_00bb_odBoxOk 3
      ⟨4668, 4673, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_9 :
    m9t06l_00bb_odBoxOk 3
      ⟨4673, 4678, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_10 :
    m9t06l_00bb_odBoxOk 3
      ⟨4678, 4683, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_11 :
    m9t06l_00bb_odBoxOk 3
      ⟨4683, 4688, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_12 :
    m9t06l_00bb_odBoxOk 3
      ⟨4688, 4693, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_13 :
    m9t06l_00bb_odBoxOk 3
      ⟨4693, 4698, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_14 :
    m9t06l_00bb_odBoxOk 3
      ⟨4698, 4703, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_15 :
    m9t06l_00bb_odBoxOk 3
      ⟨4703, 4708, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_16 :
    m9t06l_00bb_odBoxOk 3
      ⟨4708, 4713, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_17 :
    m9t06l_00bb_odBoxOk 3
      ⟨4713, 4718, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_18 :
    m9t06l_00bb_odBoxOk 3
      ⟨9436, 9441, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_19 :
    m9t06l_00bb_odBoxOk 3
      ⟨9441, 9446, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_20 :
    m9t06l_00bb_odBoxOk 3
      ⟨9446, 9451, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_21 :
    m9t06l_00bb_odBoxOk 3
      ⟨9451, 9456, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_22 :
    m9t06l_00bb_odBoxOk 3
      ⟨9456, 9461, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_23 :
    m9t06l_00bb_odBoxOk 3
      ⟨9461, 9466, 2048, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_24 :
    m9t06l_00bb_odBoxOk 3
      ⟨9466, 9471, 2048, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_25 :
    m9t06l_00bb_odBoxOk 3
      ⟨9471, 9476, 2048, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_26 :
    m9t06l_00bb_odBoxOk 3
      ⟨18952, 18957, 4096, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_27 :
    m9t06l_00bb_odBoxOk 3
      ⟨18957, 18962, 4096, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_28 :
    m9t06l_00bb_odBoxOk 3
      ⟨18962, 18967, 4096, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_29 :
    m9t06l_00bb_odBoxOk 3
      ⟨18967, 18972, 4096, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_30 :
    m9t06l_00bb_odBoxOk 3
      ⟨18972, 18977, 4096, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_31 :
    m9t06l_00bb_odBoxOk 3
      ⟨18977, 18982, 4096, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_32 :
    m9t06l_00bb_odBoxOk 3
      ⟨18982, 18987, 4096, 50, 19, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_33 :
    m9t06l_00bb_odBoxOk 3
      ⟨18987, 18992, 4096, 50, 19, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_34 :
    m9t06l_00bb_odBoxOk 3
      ⟨18992, 18997, 4096, 50, 19, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_35 :
    m9t06l_00bb_odBoxOk 3
      ⟨18997, 19002, 4096, 50, 19, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_36 :
    m9t06l_00bb_odBoxOk 3
      ⟨19002, 19007, 4096, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_37 :
    m9t06l_00bb_odBoxOk 3
      ⟨19007, 19012, 4096, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_38 :
    m9t06l_00bb_odBoxOk 3
      ⟨19012, 19017, 4096, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_39 :
    m9t06l_00bb_odBoxOk 3
      ⟨19017, 19022, 4096, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_40 :
    m9t06l_00bb_odBoxOk 3
      ⟨19022, 19027, 4096, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_41 :
    m9t06l_00bb_odBoxOk 3
      ⟨19027, 19032, 4096, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_42 :
    m9t06l_00bb_odBoxOk 3
      ⟨9516, 9521, 2048, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_43 :
    m9t06l_00bb_odBoxOk 3
      ⟨9521, 9526, 2048, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_44 :
    m9t06l_00bb_odBoxOk 3
      ⟨9526, 9531, 2048, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_45 :
    m9t06l_00bb_odBoxOk 3
      ⟨9531, 9536, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_46 :
    m9t06l_00bb_odBoxOk 3
      ⟨9536, 9541, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_47 :
    m9t06l_00bb_odBoxOk 3
      ⟨9541, 9546, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_48 :
    m9t06l_00bb_odBoxOk 3
      ⟨9546, 9551, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_49 :
    m9t06l_00bb_odBoxOk 3
      ⟨9551, 9561, 2048, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_50 :
    m9t06l_00bb_odBoxOk 3
      ⟨9561, 9571, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_51 :
    m9t06l_00bb_odBoxOk 3
      ⟨9571, 9581, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_52 :
    m9t06l_00bb_odBoxOk 3
      ⟨9581, 9591, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_53 :
    m9t06l_00bb_odBoxOk 3
      ⟨9591, 9601, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_54 :
    m9t06l_00bb_odBoxOk 3
      ⟨9601, 9611, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_55 :
    m9t06l_00bb_odBoxOk 3
      ⟨9611, 9621, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_56 :
    m9t06l_00bb_odBoxOk 3
      ⟨9621, 9631, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_57 :
    m9t06l_00bb_odBoxOk 3
      ⟨9631, 9641, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_58 :
    m9t06l_00bb_odBoxOk 3
      ⟨9641, 9651, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_59 :
    m9t06l_00bb_odBoxOk 3
      ⟨9651, 9671, 2048, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_60 :
    m9t06l_00bb_odBoxOk 3
      ⟨9671, 9691, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_61 :
    m9t06l_00bb_odBoxOk 3
      ⟨9691, 9711, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_62 :
    m9t06l_00bb_odBoxOk 3
      ⟨9711, 9731, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_63 :
    m9t06l_00bb_odBoxOk 3
      ⟨9731, 9751, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_64 :
    m9t06l_00bb_odBoxOk 3
      ⟨9751, 9771, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_65 :
    m9t06l_00bb_odBoxOk 3
      ⟨9771, 9791, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_66 :
    m9t06l_00bb_odBoxOk 3
      ⟨9791, 9811, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_67 :
    m9t06l_00bb_odBoxOk 3
      ⟨9811, 9831, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_g1_68 :
    m9t06l_00bb_odBoxOk 3
      ⟨9831, 9856, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private def m9t06l_00bb_od3_g1_boxes : List OddFastBox :=
  [⟨2304, 2309, 512, 44, 14, 1, false⟩, ⟨2309, 2314, 512, 44, 15, 1, false⟩,
   ⟨2314, 2319, 512, 44, 15, 1, false⟩, ⟨2319, 2324, 512, 44, 16, 1, false⟩,
   ⟨4648, 4653, 1024, 50, 14, 1, false⟩, ⟨4653, 4658, 1024, 50, 14, 1, false⟩,
   ⟨4658, 4663, 1024, 50, 14, 1, false⟩, ⟨4663, 4668, 1024, 50, 14, 1, false⟩,
   ⟨4668, 4673, 1024, 50, 14, 1, false⟩, ⟨4673, 4678, 1024, 50, 14, 1, false⟩,
   ⟨4678, 4683, 1024, 50, 14, 1, false⟩, ⟨4683, 4688, 1024, 50, 15, 1, false⟩,
   ⟨4688, 4693, 1024, 50, 15, 1, false⟩, ⟨4693, 4698, 1024, 50, 15, 1, false⟩,
   ⟨4698, 4703, 1024, 50, 15, 1, false⟩, ⟨4703, 4708, 1024, 50, 16, 1, false⟩,
   ⟨4708, 4713, 1024, 50, 16, 1, false⟩, ⟨4713, 4718, 1024, 50, 18, 1, false⟩,
   ⟨9436, 9441, 2048, 50, 15, 1, false⟩, ⟨9441, 9446, 2048, 50, 16, 1, false⟩,
   ⟨9446, 9451, 2048, 50, 16, 1, false⟩, ⟨9451, 9456, 2048, 50, 16, 1, false⟩,
   ⟨9456, 9461, 2048, 50, 16, 1, false⟩, ⟨9461, 9466, 2048, 50, 17, 1, false⟩,
   ⟨9466, 9471, 2048, 50, 17, 1, false⟩, ⟨9471, 9476, 2048, 50, 18, 1, false⟩,
   ⟨18952, 18957, 4096, 50, 17, 1, false⟩, ⟨18957, 18962, 4096, 50, 17, 1, false⟩,
   ⟨18962, 18967, 4096, 50, 17, 1, false⟩, ⟨18967, 18972, 4096, 50, 18, 1, false⟩,
   ⟨18972, 18977, 4096, 50, 18, 1, false⟩, ⟨18977, 18982, 4096, 50, 18, 1, false⟩,
   ⟨18982, 18987, 4096, 50, 19, 1, false⟩, ⟨18987, 18992, 4096, 50, 19, 1, false⟩,
   ⟨18992, 18997, 4096, 50, 19, 1, false⟩, ⟨18997, 19002, 4096, 50, 19, 1, false⟩,
   ⟨19002, 19007, 4096, 50, 18, 1, false⟩, ⟨19007, 19012, 4096, 50, 18, 1, false⟩,
   ⟨19012, 19017, 4096, 50, 18, 1, false⟩, ⟨19017, 19022, 4096, 50, 17, 1, false⟩,
   ⟨19022, 19027, 4096, 50, 17, 1, false⟩, ⟨19027, 19032, 4096, 50, 17, 1, false⟩,
   ⟨9516, 9521, 2048, 50, 18, 1, false⟩, ⟨9521, 9526, 2048, 50, 17, 1, false⟩,
   ⟨9526, 9531, 2048, 50, 17, 1, false⟩, ⟨9531, 9536, 2048, 50, 16, 1, false⟩,
   ⟨9536, 9541, 2048, 50, 16, 1, false⟩, ⟨9541, 9546, 2048, 50, 16, 1, false⟩,
   ⟨9546, 9551, 2048, 50, 16, 1, false⟩, ⟨9551, 9561, 2048, 50, 18, 1, false⟩,
   ⟨9561, 9571, 2048, 50, 16, 1, false⟩, ⟨9571, 9581, 2048, 50, 16, 1, false⟩,
   ⟨9581, 9591, 2048, 50, 15, 1, false⟩, ⟨9591, 9601, 2048, 50, 15, 1, false⟩,
   ⟨9601, 9611, 2048, 50, 15, 1, false⟩, ⟨9611, 9621, 2048, 50, 15, 1, false⟩,
   ⟨9621, 9631, 2048, 50, 14, 1, false⟩, ⟨9631, 9641, 2048, 50, 14, 1, false⟩,
   ⟨9641, 9651, 2048, 50, 14, 1, false⟩, ⟨9651, 9671, 2048, 44, 16, 1, false⟩,
   ⟨9671, 9691, 2048, 44, 15, 1, false⟩, ⟨9691, 9711, 2048, 44, 15, 1, false⟩,
   ⟨9711, 9731, 2048, 44, 14, 1, false⟩, ⟨9731, 9751, 2048, 44, 14, 1, false⟩,
   ⟨9751, 9771, 2048, 44, 14, 1, false⟩, ⟨9771, 9791, 2048, 44, 14, 1, false⟩,
   ⟨9791, 9811, 2048, 44, 13, 1, false⟩, ⟨9811, 9831, 2048, 44, 13, 1, false⟩,
   ⟨9831, 9856, 2048, 44, 14, 1, false⟩]
private theorem m9t06l_00bb_od3_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t06l_00bb_pPos m9t06l_00bb_pNeg m9t06l_00bb_pPosCol m9t06l_00bb_pNegCol
      4135 4136 11154 11156 8000 3 48 1 9856 2048 2304 512 m9t06l_00bb_od3_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_55 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_56 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_57 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_58 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_59 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_60 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_61 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_62 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_63 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_64 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_65 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_66 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_67 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od3_g1_68 <|
  checkOddSegFast_nil (by decide)

private theorem m9t06l_00bb_od3_g1 :
    OnRect 4135 4136 11154 11156 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t06l_00bb_alpha 48 1 3
        2304 512 9856 2048) :=
  m9t06l_00bb_gOddSeg 3 2304 512 (by decide) 9856 2048 (by decide)
    m9t06l_00bb_od3_g1_boxes rfl m9t06l_00bb_od3_g1_ok

private theorem m9t06l_00bb_od4_g0_0 :
    m9t06l_00bb_odBoxOk 4
      ⟨3114, 3119, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od4_g0_1 :
    m9t06l_00bb_odBoxOk 4
      ⟨3119, 3124, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od4_g0_2 :
    m9t06l_00bb_odBoxOk 4
      ⟨3124, 3129, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od4_g0_3 :
    m9t06l_00bb_odBoxOk 4
      ⟨3129, 3134, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od4_g0_4 :
    m9t06l_00bb_odBoxOk 4
      ⟨3134, 3139, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od4_g0_5 :
    m9t06l_00bb_odBoxOk 4
      ⟨3139, 3144, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od4_g0_6 :
    m9t06l_00bb_odBoxOk 4
      ⟨3144, 3149, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od4_g0_7 :
    m9t06l_00bb_odBoxOk 4
      ⟨3149, 3154, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t06l_00bb_od4_g0_boxes : List OddFastBox :=
  [⟨3114, 3119, 512, 42, 13, 1, false⟩, ⟨3119, 3124, 512, 42, 13, 1, false⟩,
   ⟨3124, 3129, 512, 42, 13, 1, false⟩, ⟨3129, 3134, 512, 42, 13, 1, false⟩,
   ⟨3134, 3139, 512, 42, 13, 1, false⟩, ⟨3139, 3144, 512, 42, 13, 1, false⟩,
   ⟨3144, 3149, 512, 42, 13, 1, false⟩, ⟨3149, 3154, 512, 42, 13, 1, false⟩]
private theorem m9t06l_00bb_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t06l_00bb_pPos m9t06l_00bb_pNeg m9t06l_00bb_pPosCol m9t06l_00bb_pNegCol
      4135 4136 11154 11156 8000 4 48 1 3154 512 3114 512 m9t06l_00bb_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od4_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t06l_00bb_od4_g0 :
    OnRect 4135 4136 11154 11156 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t06l_00bb_alpha 48 1 4
        3114 512 3154 512) :=
  m9t06l_00bb_gOddSeg 4 3114 512 (by decide) 3154 512 (by decide)
    m9t06l_00bb_od4_g0_boxes rfl m9t06l_00bb_od4_g0_ok

private theorem m9t06l_00bb_od5_g0_0 :
    m9t06l_00bb_odBoxOk 5
      ⟨6635, 6651, 1024, 42, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_1 :
    m9t06l_00bb_odBoxOk 5
      ⟨6651, 6659, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_2 :
    m9t06l_00bb_odBoxOk 5
      ⟨6659, 6667, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_3 :
    m9t06l_00bb_odBoxOk 5
      ⟨6667, 6675, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_4 :
    m9t06l_00bb_odBoxOk 5
      ⟨6675, 6683, 1024, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_5 :
    m9t06l_00bb_odBoxOk 5
      ⟨6683, 6687, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_6 :
    m9t06l_00bb_odBoxOk 5
      ⟨6687, 6691, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_7 :
    m9t06l_00bb_odBoxOk 5
      ⟨6691, 6695, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_8 :
    m9t06l_00bb_odBoxOk 5
      ⟨6695, 6699, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_9 :
    m9t06l_00bb_odBoxOk 5
      ⟨6699, 6703, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_10 :
    m9t06l_00bb_odBoxOk 5
      ⟨6703, 6707, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_11 :
    m9t06l_00bb_odBoxOk 5
      ⟨6707, 6711, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_12 :
    m9t06l_00bb_odBoxOk 5
      ⟨6711, 6715, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_13 :
    m9t06l_00bb_odBoxOk 5
      ⟨6715, 6719, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_14 :
    m9t06l_00bb_odBoxOk 5
      ⟨6719, 6723, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_15 :
    m9t06l_00bb_odBoxOk 5
      ⟨6723, 6727, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_16 :
    m9t06l_00bb_odBoxOk 5
      ⟨6727, 6731, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_17 :
    m9t06l_00bb_odBoxOk 5
      ⟨6731, 6735, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_18 :
    m9t06l_00bb_odBoxOk 5
      ⟨6735, 6739, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_19 :
    m9t06l_00bb_odBoxOk 5
      ⟨6739, 6743, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_20 :
    m9t06l_00bb_odBoxOk 5
      ⟨6743, 6747, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_21 :
    m9t06l_00bb_odBoxOk 5
      ⟨6747, 6751, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_22 :
    m9t06l_00bb_odBoxOk 5
      ⟨6751, 6755, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_23 :
    m9t06l_00bb_odBoxOk 5
      ⟨6755, 6759, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_24 :
    m9t06l_00bb_odBoxOk 5
      ⟨6759, 6763, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_25 :
    m9t06l_00bb_odBoxOk 5
      ⟨6763, 6767, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_26 :
    m9t06l_00bb_odBoxOk 5
      ⟨6767, 6771, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_27 :
    m9t06l_00bb_odBoxOk 5
      ⟨6771, 6775, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_28 :
    m9t06l_00bb_odBoxOk 5
      ⟨6775, 6783, 1024, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_29 :
    m9t06l_00bb_odBoxOk 5
      ⟨6783, 6791, 1024, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_30 :
    m9t06l_00bb_odBoxOk 5
      ⟨6791, 6799, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_31 :
    m9t06l_00bb_odBoxOk 5
      ⟨6799, 6807, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_32 :
    m9t06l_00bb_odBoxOk 5
      ⟨6807, 6815, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_33 :
    m9t06l_00bb_odBoxOk 5
      ⟨6815, 6823, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_34 :
    m9t06l_00bb_odBoxOk 5
      ⟨6823, 6831, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_35 :
    m9t06l_00bb_odBoxOk 5
      ⟨6831, 6839, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_36 :
    m9t06l_00bb_odBoxOk 5
      ⟨6839, 6847, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_37 :
    m9t06l_00bb_odBoxOk 5
      ⟨6847, 6855, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_38 :
    m9t06l_00bb_odBoxOk 5
      ⟨6855, 6863, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_39 :
    m9t06l_00bb_odBoxOk 5
      ⟨6863, 6871, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_40 :
    m9t06l_00bb_odBoxOk 5
      ⟨6871, 6879, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_41 :
    m9t06l_00bb_odBoxOk 5
      ⟨6879, 6887, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_42 :
    m9t06l_00bb_odBoxOk 5
      ⟨6887, 6895, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_43 :
    m9t06l_00bb_odBoxOk 5
      ⟨6895, 6903, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_44 :
    m9t06l_00bb_odBoxOk 5
      ⟨6903, 6911, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_45 :
    m9t06l_00bb_odBoxOk 5
      ⟨6911, 6919, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_46 :
    m9t06l_00bb_odBoxOk 5
      ⟨6919, 6927, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_47 :
    m9t06l_00bb_odBoxOk 5
      ⟨6927, 6935, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_48 :
    m9t06l_00bb_odBoxOk 5
      ⟨6935, 6943, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_49 :
    m9t06l_00bb_odBoxOk 5
      ⟨6943, 6951, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_50 :
    m9t06l_00bb_odBoxOk 5
      ⟨6951, 6959, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_51 :
    m9t06l_00bb_odBoxOk 5
      ⟨6959, 6967, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_52 :
    m9t06l_00bb_odBoxOk 5
      ⟨6967, 6975, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_53 :
    m9t06l_00bb_odBoxOk 5
      ⟨6975, 6983, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_54 :
    m9t06l_00bb_odBoxOk 5
      ⟨6983, 6991, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_55 :
    m9t06l_00bb_odBoxOk 5
      ⟨6991, 6999, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_56 :
    m9t06l_00bb_odBoxOk 5
      ⟨6999, 7007, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_57 :
    m9t06l_00bb_odBoxOk 5
      ⟨7007, 7015, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_58 :
    m9t06l_00bb_odBoxOk 5
      ⟨7015, 7023, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_59 :
    m9t06l_00bb_odBoxOk 5
      ⟨7023, 7031, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_60 :
    m9t06l_00bb_odBoxOk 5
      ⟨7031, 7039, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_61 :
    m9t06l_00bb_odBoxOk 5
      ⟨7039, 7047, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_62 :
    m9t06l_00bb_odBoxOk 5
      ⟨7047, 7055, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_63 :
    m9t06l_00bb_odBoxOk 5
      ⟨7055, 7063, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_64 :
    m9t06l_00bb_odBoxOk 5
      ⟨7063, 7071, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_65 :
    m9t06l_00bb_odBoxOk 5
      ⟨7071, 7079, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_66 :
    m9t06l_00bb_odBoxOk 5
      ⟨7079, 7087, 1024, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_67 :
    m9t06l_00bb_odBoxOk 5
      ⟨7087, 7095, 1024, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_68 :
    m9t06l_00bb_odBoxOk 5
      ⟨7095, 7103, 1024, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_69 :
    m9t06l_00bb_odBoxOk 5
      ⟨7103, 7111, 1024, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_70 :
    m9t06l_00bb_odBoxOk 5
      ⟨7111, 7119, 1024, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_71 :
    m9t06l_00bb_odBoxOk 5
      ⟨7119, 7127, 1024, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_72 :
    m9t06l_00bb_odBoxOk 5
      ⟨7127, 7135, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_73 :
    m9t06l_00bb_odBoxOk 5
      ⟨7135, 7143, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_74 :
    m9t06l_00bb_odBoxOk 5
      ⟨7143, 7151, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_75 :
    m9t06l_00bb_odBoxOk 5
      ⟨7151, 7159, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_76 :
    m9t06l_00bb_odBoxOk 5
      ⟨7159, 7167, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_77 :
    m9t06l_00bb_odBoxOk 5
      ⟨7167, 7175, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_78 :
    m9t06l_00bb_odBoxOk 5
      ⟨7175, 7183, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_79 :
    m9t06l_00bb_odBoxOk 5
      ⟨7183, 7191, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_80 :
    m9t06l_00bb_odBoxOk 5
      ⟨7191, 7199, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_81 :
    m9t06l_00bb_odBoxOk 5
      ⟨7199, 7207, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_82 :
    m9t06l_00bb_odBoxOk 5
      ⟨7207, 7215, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_83 :
    m9t06l_00bb_odBoxOk 5
      ⟨7215, 7223, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_84 :
    m9t06l_00bb_odBoxOk 5
      ⟨7223, 7231, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od5_g0_85 :
    m9t06l_00bb_odBoxOk 5
      ⟨7231, 7243, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t06l_00bb_od5_g0_boxes_c0 : List OddFastBox :=
  [⟨6635, 6651, 1024, 42, 16, 1, true⟩, ⟨6651, 6659, 1024, 42, 14, 1, true⟩,
   ⟨6659, 6667, 1024, 42, 15, 1, false⟩, ⟨6667, 6675, 1024, 42, 15, 1, false⟩,
   ⟨6675, 6683, 1024, 42, 16, 1, false⟩, ⟨6683, 6687, 1024, 48, 14, 1, false⟩,
   ⟨6687, 6691, 1024, 48, 14, 1, false⟩, ⟨6691, 6695, 1024, 48, 14, 1, false⟩,
   ⟨6695, 6699, 1024, 48, 14, 1, false⟩, ⟨6699, 6703, 1024, 48, 14, 1, false⟩,
   ⟨6703, 6707, 1024, 48, 14, 1, false⟩, ⟨6707, 6711, 1024, 48, 14, 1, false⟩,
   ⟨6711, 6715, 1024, 48, 14, 1, false⟩, ⟨6715, 6719, 1024, 48, 14, 1, false⟩,
   ⟨6719, 6723, 1024, 48, 14, 1, false⟩, ⟨6723, 6727, 1024, 48, 14, 1, false⟩,
   ⟨6727, 6731, 1024, 48, 14, 1, false⟩, ⟨6731, 6735, 1024, 48, 14, 1, false⟩,
   ⟨6735, 6739, 1024, 48, 14, 1, false⟩, ⟨6739, 6743, 1024, 48, 14, 1, false⟩,
   ⟨6743, 6747, 1024, 48, 14, 1, false⟩, ⟨6747, 6751, 1024, 48, 14, 1, false⟩,
   ⟨6751, 6755, 1024, 48, 14, 1, false⟩, ⟨6755, 6759, 1024, 48, 14, 1, false⟩,
   ⟨6759, 6763, 1024, 48, 14, 1, false⟩, ⟨6763, 6767, 1024, 48, 14, 1, false⟩,
   ⟨6767, 6771, 1024, 48, 14, 1, false⟩, ⟨6771, 6775, 1024, 48, 14, 1, false⟩,
   ⟨6775, 6783, 1024, 42, 16, 1, false⟩, ⟨6783, 6791, 1024, 42, 16, 1, false⟩,
   ⟨6791, 6799, 1024, 42, 15, 1, false⟩, ⟨6799, 6807, 1024, 42, 15, 1, false⟩,
   ⟨6807, 6815, 1024, 42, 15, 1, false⟩, ⟨6815, 6823, 1024, 42, 14, 1, false⟩,
   ⟨6823, 6831, 1024, 42, 14, 1, false⟩, ⟨6831, 6839, 1024, 42, 14, 1, false⟩,
   ⟨6839, 6847, 1024, 42, 14, 1, false⟩, ⟨6847, 6855, 1024, 42, 14, 1, false⟩,
   ⟨6855, 6863, 1024, 42, 14, 1, false⟩, ⟨6863, 6871, 1024, 42, 14, 1, false⟩,
   ⟨6871, 6879, 1024, 42, 14, 1, false⟩, ⟨6879, 6887, 1024, 42, 14, 1, false⟩,
   ⟨6887, 6895, 1024, 42, 14, 1, false⟩, ⟨6895, 6903, 1024, 42, 14, 1, false⟩,
   ⟨6903, 6911, 1024, 42, 14, 1, false⟩, ⟨6911, 6919, 1024, 42, 14, 1, false⟩,
   ⟨6919, 6927, 1024, 42, 14, 1, false⟩, ⟨6927, 6935, 1024, 42, 14, 1, false⟩,
   ⟨6935, 6943, 1024, 42, 14, 1, false⟩, ⟨6943, 6951, 1024, 42, 14, 1, false⟩,
   ⟨6951, 6959, 1024, 42, 14, 1, false⟩, ⟨6959, 6967, 1024, 42, 14, 1, false⟩,
   ⟨6967, 6975, 1024, 42, 14, 1, false⟩, ⟨6975, 6983, 1024, 42, 14, 1, false⟩,
   ⟨6983, 6991, 1024, 42, 14, 1, false⟩, ⟨6991, 6999, 1024, 42, 14, 1, false⟩,
   ⟨6999, 7007, 1024, 42, 14, 1, false⟩, ⟨7007, 7015, 1024, 42, 14, 1, false⟩,
   ⟨7015, 7023, 1024, 42, 14, 1, false⟩, ⟨7023, 7031, 1024, 42, 14, 1, false⟩]
private def m9t06l_00bb_od5_g0_boxes_c1 : List OddFastBox :=
  [⟨7031, 7039, 1024, 42, 14, 1, false⟩, ⟨7039, 7047, 1024, 42, 14, 1, false⟩,
   ⟨7047, 7055, 1024, 42, 15, 1, false⟩, ⟨7055, 7063, 1024, 42, 15, 1, false⟩,
   ⟨7063, 7071, 1024, 42, 15, 1, false⟩, ⟨7071, 7079, 1024, 42, 15, 1, false⟩,
   ⟨7079, 7087, 1024, 42, 16, 1, false⟩, ⟨7087, 7095, 1024, 42, 16, 1, false⟩,
   ⟨7095, 7103, 1024, 42, 16, 1, false⟩, ⟨7103, 7111, 1024, 42, 16, 1, false⟩,
   ⟨7111, 7119, 1024, 42, 16, 1, false⟩, ⟨7119, 7127, 1024, 42, 16, 1, false⟩,
   ⟨7127, 7135, 1024, 42, 15, 1, false⟩, ⟨7135, 7143, 1024, 42, 15, 1, false⟩,
   ⟨7143, 7151, 1024, 42, 15, 1, false⟩, ⟨7151, 7159, 1024, 42, 14, 1, false⟩,
   ⟨7159, 7167, 1024, 42, 14, 1, false⟩, ⟨7167, 7175, 1024, 42, 14, 1, false⟩,
   ⟨7175, 7183, 1024, 41, 14, 1, false⟩, ⟨7183, 7191, 1024, 41, 14, 1, false⟩,
   ⟨7191, 7199, 1024, 41, 13, 1, false⟩, ⟨7199, 7207, 1024, 41, 13, 1, false⟩,
   ⟨7207, 7215, 1024, 41, 13, 1, false⟩, ⟨7215, 7223, 1024, 41, 13, 1, false⟩,
   ⟨7223, 7231, 1024, 41, 12, 1, false⟩, ⟨7231, 7243, 1024, 41, 13, 1, false⟩]
private def m9t06l_00bb_od5_g0_boxes : List OddFastBox :=
  m9t06l_00bb_od5_g0_boxes_c0 ++ m9t06l_00bb_od5_g0_boxes_c1
private theorem m9t06l_00bb_od5_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t06l_00bb_pPos m9t06l_00bb_pNeg m9t06l_00bb_pPosCol m9t06l_00bb_pNegCol
      4135 4136 11154 11156 8000 5 48 1 7243 1024
      7031 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t06l_00bb_pPos m9t06l_00bb_pNeg m9t06l_00bb_pPosCol m9t06l_00bb_pNegCol
      4135 4136 11154 11156 8000 5 48 1 7243 1024
      6635 1024 (m9t06l_00bb_od5_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_59 <|
  hr
private theorem m9t06l_00bb_od5_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t06l_00bb_pPos m9t06l_00bb_pNeg m9t06l_00bb_pPosCol m9t06l_00bb_pNegCol
      4135 4136 11154 11156 8000 5 48 1 7243 1024
      7031 1024 m9t06l_00bb_od5_g0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_83 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_84 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od5_g0_85 <|
  checkOddSegFast_nil (by decide)
private theorem m9t06l_00bb_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t06l_00bb_pPos m9t06l_00bb_pNeg m9t06l_00bb_pPosCol m9t06l_00bb_pNegCol
      4135 4136 11154 11156 8000 5 48 1 7243 1024
      6635 1024 m9t06l_00bb_od5_g0_boxes = true :=
  m9t06l_00bb_od5_g0_ok_s0 <|
  m9t06l_00bb_od5_g0_ok_last

private theorem m9t06l_00bb_od5_g0 :
    OnRect 4135 4136 11154 11156 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t06l_00bb_alpha 48 1 5
        6635 1024 7243 1024) :=
  m9t06l_00bb_gOddSeg 5 6635 1024 (by decide) 7243 1024 (by decide)
    m9t06l_00bb_od5_g0_boxes rfl m9t06l_00bb_od5_g0_ok

private theorem m9t06l_00bb_od6_g0_0 :
    m9t06l_00bb_odBoxOk 6
      ⟨4051, 4057, 512, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od6_g0_1 :
    m9t06l_00bb_odBoxOk 6
      ⟨4057, 4060, 512, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od6_g0_2 :
    m9t06l_00bb_odBoxOk 6
      ⟨4060, 4063, 512, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od6_g0_3 :
    m9t06l_00bb_odBoxOk 6
      ⟨4063, 4066, 512, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od6_g0_4 :
    m9t06l_00bb_odBoxOk 6
      ⟨4066, 4069, 512, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od6_g0_5 :
    m9t06l_00bb_odBoxOk 6
      ⟨4069, 4075, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
private def m9t06l_00bb_od6_g0_boxes : List OddFastBox :=
  [⟨4051, 4057, 512, 41, 15, 1, false⟩, ⟨4057, 4060, 512, 47, 13, 1, false⟩,
   ⟨4060, 4063, 512, 47, 13, 1, false⟩, ⟨4063, 4066, 512, 47, 13, 1, false⟩,
   ⟨4066, 4069, 512, 47, 13, 1, false⟩, ⟨4069, 4075, 512, 41, 14, 1, false⟩]
private theorem m9t06l_00bb_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t06l_00bb_pPos m9t06l_00bb_pNeg m9t06l_00bb_pPosCol m9t06l_00bb_pNegCol
      4135 4136 11154 11156 8000 6 48 1 4075 512 4051 512 m9t06l_00bb_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od6_g0_5 <|
  checkOddSegFast_nil (by decide)

private theorem m9t06l_00bb_od6_g0 :
    OnRect 4135 4136 11154 11156 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t06l_00bb_alpha 48 1 6
        4051 512 4075 512) :=
  m9t06l_00bb_gOddSeg 6 4051 512 (by decide) 4075 512 (by decide)
    m9t06l_00bb_od6_g0_boxes rfl m9t06l_00bb_od6_g0_ok

private theorem m9t06l_00bb_od7_g0_0 :
    m9t06l_00bb_odBoxOk 7
      ⟨9025, 9041, 1024, 40, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t06l_00bb_od7_g0_boxes : List OddFastBox :=
  [⟨9025, 9041, 1024, 40, 13, 1, false⟩]
private theorem m9t06l_00bb_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t06l_00bb_pPos m9t06l_00bb_pNeg m9t06l_00bb_pPosCol m9t06l_00bb_pNegCol
      4135 4136 11154 11156 8000 7 48 1 9041 1024 9025 1024 m9t06l_00bb_od7_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od7_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m9t06l_00bb_od7_g0 :
    OnRect 4135 4136 11154 11156 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t06l_00bb_alpha 48 1 7
        9025 1024 9041 1024) :=
  m9t06l_00bb_gOddSeg 7 9025 1024 (by decide) 9041 1024 (by decide)
    m9t06l_00bb_od7_g0_boxes rfl m9t06l_00bb_od7_g0_ok

private theorem m9t06l_00bb_od8_g0_0 :
    m9t06l_00bb_odBoxOk 8
      ⟨2591, 2594, 256, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od8_g0_1 :
    m9t06l_00bb_odBoxOk 8
      ⟨2594, 2597, 256, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od8_g0_2 :
    m9t06l_00bb_odBoxOk 8
      ⟨2597, 2600, 256, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od8_g0_3 :
    m9t06l_00bb_odBoxOk 8
      ⟨2600, 2603, 256, 38, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t06l_00bb_od8_g0_boxes : List OddFastBox :=
  [⟨2591, 2594, 256, 38, 13, 1, false⟩, ⟨2594, 2597, 256, 38, 13, 1, false⟩,
   ⟨2597, 2600, 256, 38, 13, 1, false⟩, ⟨2600, 2603, 256, 38, 12, 1, false⟩]
private theorem m9t06l_00bb_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t06l_00bb_pPos m9t06l_00bb_pNeg m9t06l_00bb_pPosCol m9t06l_00bb_pNegCol
      4135 4136 11154 11156 8000 8 48 1 2603 256 2591 256 m9t06l_00bb_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od8_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od8_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06l_00bb_od8_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m9t06l_00bb_od8_g0 :
    OnRect 4135 4136 11154 11156 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t06l_00bb_alpha 48 1 8
        2591 256 2603 256) :=
  m9t06l_00bb_gOddSeg 8 2591 256 (by decide) 2603 256 (by decide)
    m9t06l_00bb_od8_g0_boxes rfl m9t06l_00bb_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
