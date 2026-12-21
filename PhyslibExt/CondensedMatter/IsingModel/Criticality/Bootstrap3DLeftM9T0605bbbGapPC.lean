/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0605bbbCore

/-!
# Tile-level gap boxes for `m9t06_05bbb` (windows the parent `pcp002` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m9t06_05bbb_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m9t06_05bbb_m11 m9t06_05bbb_m12 m9t06_05bbb_m22
      m9t06_05bbb_m11Col m9t06_05bbb_m12Col m9t06_05bbb_m22Col
      m9t06_05bbb_hsI m9t06_05bbb_hσI m9t06_05bbb_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2067 2068 5579 5580 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t06_05bbb_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t06_05bbb_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m9t06_05bbb_m11 m9t06_05bbb_m12 m9t06_05bbb_m22
    m9t06_05bbb_m11Col m9t06_05bbb_m12Col m9t06_05bbb_m22Col
    (by decide) (by decide) (by decide) m9t06_05bbb_mat_ok
    m9t06_05bbb_m11Col_ok m9t06_05bbb_m12Col_ok m9t06_05bbb_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m9t06_05bbb_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m9t06_05bbb_pPos m9t06_05bbb_pNeg
      m9t06_05bbb_pPosCol m9t06_05bbb_pNegCol
      2067 2068 5579 5580 4000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2067 2068 5579 5580 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t06_05bbb_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m9t06_05bbb_δ0I.Mem s35_scale
      (((5579 + 5580 - (2067 + 2068) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m9t06_05bbb_hδI.Mem s35_scale
      (((5580 - 5579 + (2068 - 2067) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t06_05bbb_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t06_05bbb_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m9t06_05bbb_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m9t06_05bbb_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t06_05bbb_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m9t06_05bbb_psi_ok
    m9t06_05bbb_pPosCol_ok m9t06_05bbb_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m9t06_05bbb_ev0_g0_0 :
    m9t06_05bbb_evBoxOk 0
      ⟨384, 385, 128, 23, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_ev0_g0_1 :
    m9t06_05bbb_evBoxOk 0
      ⟨385, 386, 128, 23, 8, 1⟩ = true := by
  decide +kernel
private def m9t06_05bbb_ev0_g0_boxes : List EvenFastBox :=
  [⟨384, 385, 128, 23, 8, 1⟩, ⟨385, 386, 128, 23, 8, 1⟩]
private theorem m9t06_05bbb_ev0_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9t06_05bbb_m11 m9t06_05bbb_m12 m9t06_05bbb_m22
      m9t06_05bbb_m11Col m9t06_05bbb_m12Col m9t06_05bbb_m22Col
      m9t06_05bbb_hsI m9t06_05bbb_hσI m9t06_05bbb_heI
      0 48 1 386 128 384 128 m9t06_05bbb_ev0_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9t06_05bbb_ev0_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9t06_05bbb_ev0_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem m9t06_05bbb_ev0_g0 :
    OnRect 2067 2068 5579 5580 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t06_05bbb_alpha 48 1 0
        384 128 386 128) :=
  m9t06_05bbb_gEvenSeg 0 384 128 (by decide) 386 128 (by decide)
    m9t06_05bbb_ev0_g0_boxes rfl m9t06_05bbb_ev0_g0_ok

private theorem m9t06_05bbb_ev2_g0_0 :
    m9t06_05bbb_evBoxOk 2
      ⟨768, 769, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_ev2_g0_1 :
    m9t06_05bbb_evBoxOk 2
      ⟨769, 771, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_ev2_g0_2 :
    m9t06_05bbb_evBoxOk 2
      ⟨771, 772, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private def m9t06_05bbb_ev2_g0_boxes : List EvenFastBox :=
  [⟨768, 769, 256, 27, 8, 1⟩, ⟨769, 771, 256, 23, 7, 1⟩, ⟨771, 772, 256, 27, 7, 1⟩]
private theorem m9t06_05bbb_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9t06_05bbb_m11 m9t06_05bbb_m12 m9t06_05bbb_m22
      m9t06_05bbb_m11Col m9t06_05bbb_m12Col m9t06_05bbb_m22Col
      m9t06_05bbb_hsI m9t06_05bbb_hσI m9t06_05bbb_heI
      2 48 1 772 256 768 256 m9t06_05bbb_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9t06_05bbb_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9t06_05bbb_ev2_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m9t06_05bbb_ev2_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem m9t06_05bbb_ev2_g0 :
    OnRect 2067 2068 5579 5580 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t06_05bbb_alpha 48 1 2
        768 256 772 256) :=
  m9t06_05bbb_gEvenSeg 2 768 256 (by decide) 772 256 (by decide)
    m9t06_05bbb_ev2_g0_boxes rfl m9t06_05bbb_ev2_g0_ok

private theorem m9t06_05bbb_ev4_g0_0 :
    m9t06_05bbb_evBoxOk 4
      ⟨640, 641, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_ev4_g0_1 :
    m9t06_05bbb_evBoxOk 4
      ⟨641, 642, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private def m9t06_05bbb_ev4_g0_boxes : List EvenFastBox :=
  [⟨640, 641, 128, 22, 7, 1⟩, ⟨641, 642, 128, 22, 7, 1⟩]
private theorem m9t06_05bbb_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9t06_05bbb_m11 m9t06_05bbb_m12 m9t06_05bbb_m22
      m9t06_05bbb_m11Col m9t06_05bbb_m12Col m9t06_05bbb_m22Col
      m9t06_05bbb_hsI m9t06_05bbb_hσI m9t06_05bbb_heI
      4 48 1 642 128 640 128 m9t06_05bbb_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9t06_05bbb_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9t06_05bbb_ev4_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem m9t06_05bbb_ev4_g0 :
    OnRect 2067 2068 5579 5580 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t06_05bbb_alpha 48 1 4
        640 128 642 128) :=
  m9t06_05bbb_gEvenSeg 4 640 128 (by decide) 642 128 (by decide)
    m9t06_05bbb_ev4_g0_boxes rfl m9t06_05bbb_ev4_g0_ok

private theorem m9t06_05bbb_od0_g0_0 :
    m9t06_05bbb_odBoxOk 0
      ⟨3315, 3322, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od0_g0_1 :
    m9t06_05bbb_odBoxOk 0
      ⟨3322, 3329, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od0_g0_2 :
    m9t06_05bbb_odBoxOk 0
      ⟨3329, 3336, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od0_g0_3 :
    m9t06_05bbb_odBoxOk 0
      ⟨3336, 3343, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od0_g0_4 :
    m9t06_05bbb_odBoxOk 0
      ⟨3343, 3350, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od0_g0_5 :
    m9t06_05bbb_odBoxOk 0
      ⟨3350, 3357, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od0_g0_6 :
    m9t06_05bbb_odBoxOk 0
      ⟨3357, 3364, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od0_g0_7 :
    m9t06_05bbb_odBoxOk 0
      ⟨3364, 3371, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t06_05bbb_od0_g0_boxes : List OddFastBox :=
  [⟨3315, 3322, 512, 42, 13, 1, false⟩, ⟨3322, 3329, 512, 42, 13, 1, false⟩,
   ⟨3329, 3336, 512, 42, 13, 1, false⟩, ⟨3336, 3343, 512, 42, 13, 1, false⟩,
   ⟨3343, 3350, 512, 42, 13, 1, false⟩, ⟨3350, 3357, 512, 42, 13, 1, false⟩,
   ⟨3357, 3364, 512, 42, 12, 1, false⟩, ⟨3364, 3371, 512, 42, 12, 1, false⟩]
private theorem m9t06_05bbb_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t06_05bbb_pPos m9t06_05bbb_pNeg m9t06_05bbb_pPosCol m9t06_05bbb_pNegCol
      2067 2068 5579 5580 4000 0 48 1 3371 512 3315 512 m9t06_05bbb_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od0_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od0_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od0_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od0_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od0_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od0_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od0_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t06_05bbb_od0_g0 :
    OnRect 2067 2068 5579 5580 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t06_05bbb_alpha 48 1 0
        3315 512 3371 512) :=
  m9t06_05bbb_gOddSeg 0 3315 512 (by decide) 3371 512 (by decide)
    m9t06_05bbb_od0_g0_boxes rfl m9t06_05bbb_od0_g0_ok

private theorem m9t06_05bbb_od2_g0_0 :
    m9t06_05bbb_odBoxOk 2
      ⟨3961, 3977, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_1 :
    m9t06_05bbb_odBoxOk 2
      ⟨3977, 3993, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_2 :
    m9t06_05bbb_odBoxOk 2
      ⟨3993, 4009, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_3 :
    m9t06_05bbb_odBoxOk 2
      ⟨4009, 4025, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_4 :
    m9t06_05bbb_odBoxOk 2
      ⟨4025, 4041, 1024, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_5 :
    m9t06_05bbb_odBoxOk 2
      ⟨4041, 4049, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_6 :
    m9t06_05bbb_odBoxOk 2
      ⟨4049, 4057, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_7 :
    m9t06_05bbb_odBoxOk 2
      ⟨4057, 4065, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_8 :
    m9t06_05bbb_odBoxOk 2
      ⟨4065, 4073, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_9 :
    m9t06_05bbb_odBoxOk 2
      ⟨4073, 4081, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_10 :
    m9t06_05bbb_odBoxOk 2
      ⟨4081, 4089, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_11 :
    m9t06_05bbb_odBoxOk 2
      ⟨4089, 4097, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_12 :
    m9t06_05bbb_odBoxOk 2
      ⟨4097, 4105, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_13 :
    m9t06_05bbb_odBoxOk 2
      ⟨4105, 4113, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_14 :
    m9t06_05bbb_odBoxOk 2
      ⟨4113, 4121, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_15 :
    m9t06_05bbb_odBoxOk 2
      ⟨4121, 4129, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_16 :
    m9t06_05bbb_odBoxOk 2
      ⟨4129, 4137, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_17 :
    m9t06_05bbb_odBoxOk 2
      ⟨4137, 4145, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_18 :
    m9t06_05bbb_odBoxOk 2
      ⟨4145, 4153, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_19 :
    m9t06_05bbb_odBoxOk 2
      ⟨4153, 4161, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_20 :
    m9t06_05bbb_odBoxOk 2
      ⟨4161, 4169, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_21 :
    m9t06_05bbb_odBoxOk 2
      ⟨4169, 4177, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_22 :
    m9t06_05bbb_odBoxOk 2
      ⟨4177, 4185, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_23 :
    m9t06_05bbb_odBoxOk 2
      ⟨4185, 4193, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_24 :
    m9t06_05bbb_odBoxOk 2
      ⟨4193, 4201, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_25 :
    m9t06_05bbb_odBoxOk 2
      ⟨4201, 4209, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_26 :
    m9t06_05bbb_odBoxOk 2
      ⟨4209, 4217, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_27 :
    m9t06_05bbb_odBoxOk 2
      ⟨4217, 4225, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_28 :
    m9t06_05bbb_odBoxOk 2
      ⟨4225, 4233, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_29 :
    m9t06_05bbb_odBoxOk 2
      ⟨4233, 4241, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_30 :
    m9t06_05bbb_odBoxOk 2
      ⟨4241, 4249, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_31 :
    m9t06_05bbb_odBoxOk 2
      ⟨4249, 4257, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_32 :
    m9t06_05bbb_odBoxOk 2
      ⟨4257, 4265, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_33 :
    m9t06_05bbb_odBoxOk 2
      ⟨4265, 4273, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_34 :
    m9t06_05bbb_odBoxOk 2
      ⟨4273, 4281, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_35 :
    m9t06_05bbb_odBoxOk 2
      ⟨4281, 4289, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_36 :
    m9t06_05bbb_odBoxOk 2
      ⟨4289, 4297, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_37 :
    m9t06_05bbb_odBoxOk 2
      ⟨4297, 4305, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_38 :
    m9t06_05bbb_odBoxOk 2
      ⟨4305, 4313, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_39 :
    m9t06_05bbb_odBoxOk 2
      ⟨4313, 4321, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_40 :
    m9t06_05bbb_odBoxOk 2
      ⟨4321, 4329, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_41 :
    m9t06_05bbb_odBoxOk 2
      ⟨4329, 4337, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_42 :
    m9t06_05bbb_odBoxOk 2
      ⟨4337, 4345, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_43 :
    m9t06_05bbb_odBoxOk 2
      ⟨4345, 4353, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_44 :
    m9t06_05bbb_odBoxOk 2
      ⟨4353, 4369, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_45 :
    m9t06_05bbb_odBoxOk 2
      ⟨4369, 4385, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_46 :
    m9t06_05bbb_odBoxOk 2
      ⟨4385, 4401, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_47 :
    m9t06_05bbb_odBoxOk 2
      ⟨4401, 4417, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_48 :
    m9t06_05bbb_odBoxOk 2
      ⟨4417, 4433, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_49 :
    m9t06_05bbb_odBoxOk 2
      ⟨4433, 4449, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_50 :
    m9t06_05bbb_odBoxOk 2
      ⟨4449, 4465, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_51 :
    m9t06_05bbb_odBoxOk 2
      ⟨4465, 4481, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_52 :
    m9t06_05bbb_odBoxOk 2
      ⟨4481, 4497, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_53 :
    m9t06_05bbb_odBoxOk 2
      ⟨4497, 4513, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_54 :
    m9t06_05bbb_odBoxOk 2
      ⟨4513, 4529, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_55 :
    m9t06_05bbb_odBoxOk 2
      ⟨4529, 4545, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_56 :
    m9t06_05bbb_odBoxOk 2
      ⟨4545, 4561, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_57 :
    m9t06_05bbb_odBoxOk 2
      ⟨4561, 4577, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_58 :
    m9t06_05bbb_odBoxOk 2
      ⟨4577, 4593, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_59 :
    m9t06_05bbb_odBoxOk 2
      ⟨4593, 4609, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_60 :
    m9t06_05bbb_odBoxOk 2
      ⟨4609, 4625, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_61 :
    m9t06_05bbb_odBoxOk 2
      ⟨4625, 4641, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_62 :
    m9t06_05bbb_odBoxOk 2
      ⟨4641, 4657, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_63 :
    m9t06_05bbb_odBoxOk 2
      ⟨4657, 4673, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_64 :
    m9t06_05bbb_odBoxOk 2
      ⟨4673, 4689, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_65 :
    m9t06_05bbb_odBoxOk 2
      ⟨4689, 4705, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_66 :
    m9t06_05bbb_odBoxOk 2
      ⟨4705, 4721, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_67 :
    m9t06_05bbb_odBoxOk 2
      ⟨4721, 4737, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_68 :
    m9t06_05bbb_odBoxOk 2
      ⟨4737, 4753, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_69 :
    m9t06_05bbb_odBoxOk 2
      ⟨4753, 4769, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_70 :
    m9t06_05bbb_odBoxOk 2
      ⟨4769, 4785, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_71 :
    m9t06_05bbb_odBoxOk 2
      ⟨4785, 4801, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_72 :
    m9t06_05bbb_odBoxOk 2
      ⟨4801, 4817, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_73 :
    m9t06_05bbb_odBoxOk 2
      ⟨4817, 4833, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_74 :
    m9t06_05bbb_odBoxOk 2
      ⟨4833, 4849, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_75 :
    m9t06_05bbb_odBoxOk 2
      ⟨4849, 4865, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_76 :
    m9t06_05bbb_odBoxOk 2
      ⟨4865, 4881, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_77 :
    m9t06_05bbb_odBoxOk 2
      ⟨4881, 4897, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_78 :
    m9t06_05bbb_odBoxOk 2
      ⟨4897, 4913, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_79 :
    m9t06_05bbb_odBoxOk 2
      ⟨4913, 4929, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_80 :
    m9t06_05bbb_odBoxOk 2
      ⟨4929, 4945, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_81 :
    m9t06_05bbb_odBoxOk 2
      ⟨4945, 4961, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_82 :
    m9t06_05bbb_odBoxOk 2
      ⟨4961, 4977, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_83 :
    m9t06_05bbb_odBoxOk 2
      ⟨4977, 4993, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_84 :
    m9t06_05bbb_odBoxOk 2
      ⟨4993, 5009, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_85 :
    m9t06_05bbb_odBoxOk 2
      ⟨5009, 5025, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_86 :
    m9t06_05bbb_odBoxOk 2
      ⟨5025, 5041, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_87 :
    m9t06_05bbb_odBoxOk 2
      ⟨5041, 5057, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_88 :
    m9t06_05bbb_odBoxOk 2
      ⟨5057, 5073, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_89 :
    m9t06_05bbb_odBoxOk 2
      ⟨5073, 5089, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_90 :
    m9t06_05bbb_odBoxOk 2
      ⟨5089, 5105, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_91 :
    m9t06_05bbb_odBoxOk 2
      ⟨5105, 5121, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_92 :
    m9t06_05bbb_odBoxOk 2
      ⟨5121, 5137, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_93 :
    m9t06_05bbb_odBoxOk 2
      ⟨5137, 5153, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_94 :
    m9t06_05bbb_odBoxOk 2
      ⟨5153, 5169, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_95 :
    m9t06_05bbb_odBoxOk 2
      ⟨5169, 5185, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_96 :
    m9t06_05bbb_odBoxOk 2
      ⟨5185, 5201, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_97 :
    m9t06_05bbb_odBoxOk 2
      ⟨5201, 5217, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_98 :
    m9t06_05bbb_odBoxOk 2
      ⟨5217, 5233, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_99 :
    m9t06_05bbb_odBoxOk 2
      ⟨5233, 5249, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_100 :
    m9t06_05bbb_odBoxOk 2
      ⟨5249, 5265, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_101 :
    m9t06_05bbb_odBoxOk 2
      ⟨5265, 5281, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_102 :
    m9t06_05bbb_odBoxOk 2
      ⟨5281, 5297, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_103 :
    m9t06_05bbb_odBoxOk 2
      ⟨5297, 5313, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_104 :
    m9t06_05bbb_odBoxOk 2
      ⟨5313, 5329, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_105 :
    m9t06_05bbb_odBoxOk 2
      ⟨5329, 5345, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_106 :
    m9t06_05bbb_odBoxOk 2
      ⟨5345, 5361, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_107 :
    m9t06_05bbb_odBoxOk 2
      ⟨5361, 5377, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_108 :
    m9t06_05bbb_odBoxOk 2
      ⟨5377, 5393, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_109 :
    m9t06_05bbb_odBoxOk 2
      ⟨5393, 5409, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_110 :
    m9t06_05bbb_odBoxOk 2
      ⟨5409, 5425, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_111 :
    m9t06_05bbb_odBoxOk 2
      ⟨5425, 5441, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_112 :
    m9t06_05bbb_odBoxOk 2
      ⟨5441, 5457, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_113 :
    m9t06_05bbb_odBoxOk 2
      ⟨5457, 5473, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_114 :
    m9t06_05bbb_odBoxOk 2
      ⟨5473, 5489, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_115 :
    m9t06_05bbb_odBoxOk 2
      ⟨5489, 5505, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_116 :
    m9t06_05bbb_odBoxOk 2
      ⟨5505, 5521, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_117 :
    m9t06_05bbb_odBoxOk 2
      ⟨5521, 5537, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_118 :
    m9t06_05bbb_odBoxOk 2
      ⟨5537, 5553, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_119 :
    m9t06_05bbb_odBoxOk 2
      ⟨5553, 5569, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_120 :
    m9t06_05bbb_odBoxOk 2
      ⟨5569, 5585, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_121 :
    m9t06_05bbb_odBoxOk 2
      ⟨5585, 5601, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_122 :
    m9t06_05bbb_odBoxOk 2
      ⟨5601, 5617, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_123 :
    m9t06_05bbb_odBoxOk 2
      ⟨5617, 5633, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_124 :
    m9t06_05bbb_odBoxOk 2
      ⟨5633, 5649, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_125 :
    m9t06_05bbb_odBoxOk 2
      ⟨5649, 5665, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_126 :
    m9t06_05bbb_odBoxOk 2
      ⟨5665, 5681, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_127 :
    m9t06_05bbb_odBoxOk 2
      ⟨5681, 5697, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_128 :
    m9t06_05bbb_odBoxOk 2
      ⟨5697, 5713, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_129 :
    m9t06_05bbb_odBoxOk 2
      ⟨5713, 5729, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_130 :
    m9t06_05bbb_odBoxOk 2
      ⟨5729, 5745, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_131 :
    m9t06_05bbb_odBoxOk 2
      ⟨5745, 5761, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_132 :
    m9t06_05bbb_odBoxOk 2
      ⟨5761, 5777, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_133 :
    m9t06_05bbb_odBoxOk 2
      ⟨5777, 5793, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_134 :
    m9t06_05bbb_odBoxOk 2
      ⟨5793, 5809, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_135 :
    m9t06_05bbb_odBoxOk 2
      ⟨5809, 5825, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_136 :
    m9t06_05bbb_odBoxOk 2
      ⟨5825, 5841, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_137 :
    m9t06_05bbb_odBoxOk 2
      ⟨5841, 5857, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_138 :
    m9t06_05bbb_odBoxOk 2
      ⟨5857, 5873, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_139 :
    m9t06_05bbb_odBoxOk 2
      ⟨5873, 5889, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_140 :
    m9t06_05bbb_odBoxOk 2
      ⟨5889, 5905, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_141 :
    m9t06_05bbb_odBoxOk 2
      ⟨5905, 5921, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_142 :
    m9t06_05bbb_odBoxOk 2
      ⟨5921, 5937, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_143 :
    m9t06_05bbb_odBoxOk 2
      ⟨5937, 5953, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_144 :
    m9t06_05bbb_odBoxOk 2
      ⟨5953, 5969, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_145 :
    m9t06_05bbb_odBoxOk 2
      ⟨5969, 5985, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_146 :
    m9t06_05bbb_odBoxOk 2
      ⟨5985, 6001, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_147 :
    m9t06_05bbb_odBoxOk 2
      ⟨6001, 6017, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_148 :
    m9t06_05bbb_odBoxOk 2
      ⟨6017, 6033, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_149 :
    m9t06_05bbb_odBoxOk 2
      ⟨6033, 6049, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_150 :
    m9t06_05bbb_odBoxOk 2
      ⟨6049, 6065, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_151 :
    m9t06_05bbb_odBoxOk 2
      ⟨6065, 6081, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_152 :
    m9t06_05bbb_odBoxOk 2
      ⟨6081, 6097, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_153 :
    m9t06_05bbb_odBoxOk 2
      ⟨6097, 6113, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_154 :
    m9t06_05bbb_odBoxOk 2
      ⟨6113, 6129, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_155 :
    m9t06_05bbb_odBoxOk 2
      ⟨6129, 6145, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_156 :
    m9t06_05bbb_odBoxOk 2
      ⟨6145, 6161, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_157 :
    m9t06_05bbb_odBoxOk 2
      ⟨6161, 6177, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_158 :
    m9t06_05bbb_odBoxOk 2
      ⟨6177, 6193, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_159 :
    m9t06_05bbb_odBoxOk 2
      ⟨6193, 6209, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_160 :
    m9t06_05bbb_odBoxOk 2
      ⟨6209, 6225, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_161 :
    m9t06_05bbb_odBoxOk 2
      ⟨6225, 6241, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_162 :
    m9t06_05bbb_odBoxOk 2
      ⟨6241, 6257, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_163 :
    m9t06_05bbb_odBoxOk 2
      ⟨6257, 6273, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_164 :
    m9t06_05bbb_odBoxOk 2
      ⟨6273, 6289, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_165 :
    m9t06_05bbb_odBoxOk 2
      ⟨6289, 6305, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_166 :
    m9t06_05bbb_odBoxOk 2
      ⟨6305, 6321, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_167 :
    m9t06_05bbb_odBoxOk 2
      ⟨6321, 6337, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_168 :
    m9t06_05bbb_odBoxOk 2
      ⟨6337, 6353, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_169 :
    m9t06_05bbb_odBoxOk 2
      ⟨6353, 6369, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_170 :
    m9t06_05bbb_odBoxOk 2
      ⟨6369, 6385, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_171 :
    m9t06_05bbb_odBoxOk 2
      ⟨6385, 6401, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_172 :
    m9t06_05bbb_odBoxOk 2
      ⟨6401, 6417, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_173 :
    m9t06_05bbb_odBoxOk 2
      ⟨6417, 6425, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_174 :
    m9t06_05bbb_odBoxOk 2
      ⟨6425, 6433, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_175 :
    m9t06_05bbb_odBoxOk 2
      ⟨6433, 6441, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_176 :
    m9t06_05bbb_odBoxOk 2
      ⟨6441, 6449, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_177 :
    m9t06_05bbb_odBoxOk 2
      ⟨6449, 6457, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_178 :
    m9t06_05bbb_odBoxOk 2
      ⟨6457, 6465, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_179 :
    m9t06_05bbb_odBoxOk 2
      ⟨6465, 6473, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_180 :
    m9t06_05bbb_odBoxOk 2
      ⟨6473, 6481, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_181 :
    m9t06_05bbb_odBoxOk 2
      ⟨6481, 6489, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_182 :
    m9t06_05bbb_odBoxOk 2
      ⟨6489, 6497, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_183 :
    m9t06_05bbb_odBoxOk 2
      ⟨6497, 6505, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_184 :
    m9t06_05bbb_odBoxOk 2
      ⟨6505, 6513, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_185 :
    m9t06_05bbb_odBoxOk 2
      ⟨6513, 6521, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_186 :
    m9t06_05bbb_odBoxOk 2
      ⟨6521, 6529, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_187 :
    m9t06_05bbb_odBoxOk 2
      ⟨6529, 6537, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_188 :
    m9t06_05bbb_odBoxOk 2
      ⟨6537, 6545, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_189 :
    m9t06_05bbb_odBoxOk 2
      ⟨6545, 6553, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_190 :
    m9t06_05bbb_odBoxOk 2
      ⟨6553, 6561, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_191 :
    m9t06_05bbb_odBoxOk 2
      ⟨6561, 6569, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_192 :
    m9t06_05bbb_odBoxOk 2
      ⟨6569, 6577, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_193 :
    m9t06_05bbb_odBoxOk 2
      ⟨6577, 6585, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_194 :
    m9t06_05bbb_odBoxOk 2
      ⟨6585, 6593, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_195 :
    m9t06_05bbb_odBoxOk 2
      ⟨6593, 6601, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_196 :
    m9t06_05bbb_odBoxOk 2
      ⟨6601, 6609, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_197 :
    m9t06_05bbb_odBoxOk 2
      ⟨6609, 6625, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_198 :
    m9t06_05bbb_odBoxOk 2
      ⟨6625, 6641, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_199 :
    m9t06_05bbb_odBoxOk 2
      ⟨6641, 6657, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_200 :
    m9t06_05bbb_odBoxOk 2
      ⟨6657, 6673, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_201 :
    m9t06_05bbb_odBoxOk 2
      ⟨6673, 6689, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_202 :
    m9t06_05bbb_odBoxOk 2
      ⟨6689, 6705, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_203 :
    m9t06_05bbb_odBoxOk 2
      ⟨6705, 6721, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_204 :
    m9t06_05bbb_odBoxOk 2
      ⟨6721, 6737, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_205 :
    m9t06_05bbb_odBoxOk 2
      ⟨6737, 6753, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_206 :
    m9t06_05bbb_odBoxOk 2
      ⟨6753, 6765, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od2_g0_207 :
    m9t06_05bbb_odBoxOk 2
      ⟨6765, 6777, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t06_05bbb_od2_g0_boxes_c0 : List OddFastBox :=
  [⟨3961, 3977, 1024, 45, 14, 1, false⟩, ⟨3977, 3993, 1024, 45, 14, 1, false⟩,
   ⟨3993, 4009, 1024, 45, 15, 1, false⟩, ⟨4009, 4025, 1024, 45, 15, 1, false⟩,
   ⟨4025, 4041, 1024, 45, 16, 1, false⟩, ⟨4041, 4049, 1024, 45, 13, 1, false⟩,
   ⟨4049, 4057, 1024, 45, 13, 1, false⟩, ⟨4057, 4065, 1024, 45, 14, 1, false⟩,
   ⟨4065, 4073, 1024, 45, 14, 1, false⟩, ⟨4073, 4081, 1024, 45, 14, 1, false⟩,
   ⟨4081, 4089, 1024, 45, 14, 1, false⟩, ⟨4089, 4097, 1024, 45, 14, 1, false⟩,
   ⟨4097, 4105, 1024, 44, 14, 1, false⟩, ⟨4105, 4113, 1024, 44, 14, 1, false⟩,
   ⟨4113, 4121, 1024, 44, 14, 1, false⟩, ⟨4121, 4129, 1024, 44, 14, 1, false⟩,
   ⟨4129, 4137, 1024, 44, 14, 1, false⟩, ⟨4137, 4145, 1024, 44, 14, 1, false⟩,
   ⟨4145, 4153, 1024, 44, 14, 1, false⟩, ⟨4153, 4161, 1024, 44, 14, 1, false⟩,
   ⟨4161, 4169, 1024, 44, 14, 1, false⟩, ⟨4169, 4177, 1024, 44, 14, 1, false⟩,
   ⟨4177, 4185, 1024, 44, 14, 1, false⟩, ⟨4185, 4193, 1024, 44, 14, 1, false⟩,
   ⟨4193, 4201, 1024, 44, 14, 1, false⟩, ⟨4201, 4209, 1024, 44, 14, 1, false⟩,
   ⟨4209, 4217, 1024, 44, 14, 1, false⟩, ⟨4217, 4225, 1024, 44, 14, 1, false⟩,
   ⟨4225, 4233, 1024, 44, 14, 1, false⟩, ⟨4233, 4241, 1024, 44, 14, 1, false⟩,
   ⟨4241, 4249, 1024, 44, 14, 1, false⟩, ⟨4249, 4257, 1024, 44, 14, 1, false⟩,
   ⟨4257, 4265, 1024, 44, 14, 1, false⟩, ⟨4265, 4273, 1024, 44, 14, 1, false⟩,
   ⟨4273, 4281, 1024, 44, 14, 1, false⟩, ⟨4281, 4289, 1024, 44, 14, 1, false⟩,
   ⟨4289, 4297, 1024, 44, 14, 1, false⟩, ⟨4297, 4305, 1024, 44, 14, 1, false⟩,
   ⟨4305, 4313, 1024, 44, 14, 1, false⟩, ⟨4313, 4321, 1024, 44, 14, 1, false⟩,
   ⟨4321, 4329, 1024, 44, 14, 1, false⟩, ⟨4329, 4337, 1024, 44, 14, 1, false⟩,
   ⟨4337, 4345, 1024, 44, 13, 1, false⟩, ⟨4345, 4353, 1024, 44, 13, 1, false⟩,
   ⟨4353, 4369, 1024, 44, 15, 1, false⟩, ⟨4369, 4385, 1024, 44, 15, 1, false⟩,
   ⟨4385, 4401, 1024, 44, 15, 1, false⟩, ⟨4401, 4417, 1024, 44, 15, 1, false⟩,
   ⟨4417, 4433, 1024, 44, 15, 1, false⟩, ⟨4433, 4449, 1024, 44, 15, 1, false⟩,
   ⟨4449, 4465, 1024, 44, 14, 1, false⟩, ⟨4465, 4481, 1024, 44, 14, 1, false⟩,
   ⟨4481, 4497, 1024, 44, 14, 1, false⟩, ⟨4497, 4513, 1024, 44, 14, 1, false⟩,
   ⟨4513, 4529, 1024, 44, 14, 1, false⟩, ⟨4529, 4545, 1024, 44, 14, 1, false⟩,
   ⟨4545, 4561, 1024, 44, 14, 1, false⟩, ⟨4561, 4577, 1024, 44, 14, 1, false⟩,
   ⟨4577, 4593, 1024, 44, 14, 1, false⟩, ⟨4593, 4609, 1024, 44, 14, 1, false⟩]
private def m9t06_05bbb_od2_g0_boxes_c1 : List OddFastBox :=
  [⟨4609, 4625, 1024, 44, 14, 1, false⟩, ⟨4625, 4641, 1024, 44, 14, 1, false⟩,
   ⟨4641, 4657, 1024, 44, 14, 1, false⟩, ⟨4657, 4673, 1024, 44, 14, 1, false⟩,
   ⟨4673, 4689, 1024, 44, 14, 1, false⟩, ⟨4689, 4705, 1024, 44, 14, 1, false⟩,
   ⟨4705, 4721, 1024, 44, 14, 1, false⟩, ⟨4721, 4737, 1024, 44, 14, 1, false⟩,
   ⟨4737, 4753, 1024, 44, 14, 1, false⟩, ⟨4753, 4769, 1024, 44, 14, 1, false⟩,
   ⟨4769, 4785, 1024, 44, 14, 1, false⟩, ⟨4785, 4801, 1024, 44, 14, 1, false⟩,
   ⟨4801, 4817, 1024, 44, 14, 1, false⟩, ⟨4817, 4833, 1024, 44, 14, 1, false⟩,
   ⟨4833, 4849, 1024, 44, 14, 1, false⟩, ⟨4849, 4865, 1024, 44, 14, 1, false⟩,
   ⟨4865, 4881, 1024, 44, 14, 1, false⟩, ⟨4881, 4897, 1024, 44, 14, 1, false⟩,
   ⟨4897, 4913, 1024, 44, 14, 1, false⟩, ⟨4913, 4929, 1024, 44, 14, 1, false⟩,
   ⟨4929, 4945, 1024, 44, 14, 1, false⟩, ⟨4945, 4961, 1024, 44, 14, 1, false⟩,
   ⟨4961, 4977, 1024, 44, 14, 1, false⟩, ⟨4977, 4993, 1024, 44, 14, 1, false⟩,
   ⟨4993, 5009, 1024, 44, 14, 1, false⟩, ⟨5009, 5025, 1024, 44, 14, 1, false⟩,
   ⟨5025, 5041, 1024, 44, 14, 1, false⟩, ⟨5041, 5057, 1024, 44, 14, 1, false⟩,
   ⟨5057, 5073, 1024, 44, 14, 1, false⟩, ⟨5073, 5089, 1024, 44, 14, 1, false⟩,
   ⟨5089, 5105, 1024, 44, 14, 1, false⟩, ⟨5105, 5121, 1024, 44, 14, 1, false⟩,
   ⟨5121, 5137, 1024, 43, 14, 1, false⟩, ⟨5137, 5153, 1024, 43, 14, 1, false⟩,
   ⟨5153, 5169, 1024, 43, 14, 1, false⟩, ⟨5169, 5185, 1024, 43, 14, 1, false⟩,
   ⟨5185, 5201, 1024, 43, 14, 1, false⟩, ⟨5201, 5217, 1024, 43, 14, 1, false⟩,
   ⟨5217, 5233, 1024, 43, 14, 1, false⟩, ⟨5233, 5249, 1024, 43, 14, 1, false⟩,
   ⟨5249, 5265, 1024, 43, 14, 1, false⟩, ⟨5265, 5281, 1024, 43, 14, 1, false⟩,
   ⟨5281, 5297, 1024, 43, 14, 1, false⟩, ⟨5297, 5313, 1024, 43, 14, 1, false⟩,
   ⟨5313, 5329, 1024, 43, 14, 1, false⟩, ⟨5329, 5345, 1024, 43, 14, 1, false⟩,
   ⟨5345, 5361, 1024, 43, 14, 1, false⟩, ⟨5361, 5377, 1024, 43, 14, 1, false⟩,
   ⟨5377, 5393, 1024, 43, 14, 1, false⟩, ⟨5393, 5409, 1024, 43, 14, 1, false⟩,
   ⟨5409, 5425, 1024, 43, 14, 1, false⟩, ⟨5425, 5441, 1024, 43, 14, 1, false⟩,
   ⟨5441, 5457, 1024, 43, 14, 1, false⟩, ⟨5457, 5473, 1024, 43, 14, 1, false⟩,
   ⟨5473, 5489, 1024, 43, 14, 1, false⟩, ⟨5489, 5505, 1024, 43, 14, 1, false⟩,
   ⟨5505, 5521, 1024, 43, 14, 1, false⟩, ⟨5521, 5537, 1024, 43, 14, 1, false⟩,
   ⟨5537, 5553, 1024, 43, 14, 1, false⟩, ⟨5553, 5569, 1024, 43, 14, 1, false⟩]
private def m9t06_05bbb_od2_g0_boxes_c2 : List OddFastBox :=
  [⟨5569, 5585, 1024, 43, 14, 1, false⟩, ⟨5585, 5601, 1024, 43, 14, 1, false⟩,
   ⟨5601, 5617, 1024, 43, 14, 1, false⟩, ⟨5617, 5633, 1024, 43, 13, 1, false⟩,
   ⟨5633, 5649, 1024, 43, 13, 1, false⟩, ⟨5649, 5665, 1024, 43, 13, 1, false⟩,
   ⟨5665, 5681, 1024, 43, 13, 1, false⟩, ⟨5681, 5697, 1024, 43, 13, 1, false⟩,
   ⟨5697, 5713, 1024, 43, 13, 1, false⟩, ⟨5713, 5729, 1024, 43, 13, 1, false⟩,
   ⟨5729, 5745, 1024, 43, 13, 1, false⟩, ⟨5745, 5761, 1024, 43, 13, 1, false⟩,
   ⟨5761, 5777, 1024, 43, 13, 1, false⟩, ⟨5777, 5793, 1024, 43, 13, 1, false⟩,
   ⟨5793, 5809, 1024, 43, 13, 1, false⟩, ⟨5809, 5825, 1024, 43, 13, 1, false⟩,
   ⟨5825, 5841, 1024, 43, 13, 1, false⟩, ⟨5841, 5857, 1024, 43, 13, 1, false⟩,
   ⟨5857, 5873, 1024, 43, 13, 1, false⟩, ⟨5873, 5889, 1024, 43, 13, 1, false⟩,
   ⟨5889, 5905, 1024, 43, 13, 1, false⟩, ⟨5905, 5921, 1024, 43, 13, 1, false⟩,
   ⟨5921, 5937, 1024, 43, 13, 1, false⟩, ⟨5937, 5953, 1024, 43, 13, 1, false⟩,
   ⟨5953, 5969, 1024, 43, 13, 1, false⟩, ⟨5969, 5985, 1024, 43, 13, 1, false⟩,
   ⟨5985, 6001, 1024, 43, 13, 1, false⟩, ⟨6001, 6017, 1024, 43, 13, 1, false⟩,
   ⟨6017, 6033, 1024, 43, 13, 1, false⟩, ⟨6033, 6049, 1024, 43, 13, 1, false⟩,
   ⟨6049, 6065, 1024, 43, 13, 1, false⟩, ⟨6065, 6081, 1024, 43, 13, 1, false⟩,
   ⟨6081, 6097, 1024, 43, 13, 1, false⟩, ⟨6097, 6113, 1024, 43, 13, 1, false⟩,
   ⟨6113, 6129, 1024, 43, 13, 1, false⟩, ⟨6129, 6145, 1024, 43, 13, 1, false⟩,
   ⟨6145, 6161, 1024, 42, 13, 1, false⟩, ⟨6161, 6177, 1024, 42, 13, 1, false⟩,
   ⟨6177, 6193, 1024, 42, 13, 1, false⟩, ⟨6193, 6209, 1024, 42, 13, 1, false⟩,
   ⟨6209, 6225, 1024, 42, 14, 1, false⟩, ⟨6225, 6241, 1024, 42, 14, 1, false⟩,
   ⟨6241, 6257, 1024, 42, 14, 1, false⟩, ⟨6257, 6273, 1024, 42, 14, 1, false⟩,
   ⟨6273, 6289, 1024, 42, 14, 1, false⟩, ⟨6289, 6305, 1024, 42, 14, 1, false⟩,
   ⟨6305, 6321, 1024, 42, 14, 1, false⟩, ⟨6321, 6337, 1024, 42, 14, 1, false⟩,
   ⟨6337, 6353, 1024, 42, 15, 1, false⟩, ⟨6353, 6369, 1024, 42, 15, 1, false⟩,
   ⟨6369, 6385, 1024, 42, 15, 1, false⟩, ⟨6385, 6401, 1024, 42, 15, 1, false⟩,
   ⟨6401, 6417, 1024, 42, 15, 1, false⟩, ⟨6417, 6425, 1024, 42, 13, 1, false⟩,
   ⟨6425, 6433, 1024, 42, 13, 1, false⟩, ⟨6433, 6441, 1024, 42, 13, 1, false⟩,
   ⟨6441, 6449, 1024, 42, 13, 1, false⟩, ⟨6449, 6457, 1024, 42, 13, 1, false⟩,
   ⟨6457, 6465, 1024, 42, 13, 1, false⟩, ⟨6465, 6473, 1024, 42, 13, 1, false⟩]
private def m9t06_05bbb_od2_g0_boxes_c3 : List OddFastBox :=
  [⟨6473, 6481, 1024, 42, 13, 1, false⟩, ⟨6481, 6489, 1024, 42, 13, 1, false⟩,
   ⟨6489, 6497, 1024, 42, 13, 1, false⟩, ⟨6497, 6505, 1024, 42, 13, 1, false⟩,
   ⟨6505, 6513, 1024, 42, 13, 1, false⟩, ⟨6513, 6521, 1024, 42, 13, 1, false⟩,
   ⟨6521, 6529, 1024, 42, 13, 1, false⟩, ⟨6529, 6537, 1024, 42, 13, 1, false⟩,
   ⟨6537, 6545, 1024, 42, 13, 1, false⟩, ⟨6545, 6553, 1024, 42, 13, 1, false⟩,
   ⟨6553, 6561, 1024, 42, 13, 1, false⟩, ⟨6561, 6569, 1024, 42, 13, 1, false⟩,
   ⟨6569, 6577, 1024, 42, 13, 1, false⟩, ⟨6577, 6585, 1024, 42, 13, 1, false⟩,
   ⟨6585, 6593, 1024, 42, 13, 1, false⟩, ⟨6593, 6601, 1024, 42, 13, 1, false⟩,
   ⟨6601, 6609, 1024, 42, 13, 1, false⟩, ⟨6609, 6625, 1024, 42, 15, 1, false⟩,
   ⟨6625, 6641, 1024, 42, 15, 1, false⟩, ⟨6641, 6657, 1024, 42, 14, 1, false⟩,
   ⟨6657, 6673, 1024, 42, 14, 1, false⟩, ⟨6673, 6689, 1024, 42, 14, 1, false⟩,
   ⟨6689, 6705, 1024, 42, 14, 1, false⟩, ⟨6705, 6721, 1024, 42, 13, 1, false⟩,
   ⟨6721, 6737, 1024, 42, 13, 1, false⟩, ⟨6737, 6753, 1024, 42, 13, 1, false⟩,
   ⟨6753, 6765, 1024, 42, 13, 1, false⟩, ⟨6765, 6777, 1024, 42, 12, 1, false⟩]
private def m9t06_05bbb_od2_g0_boxes : List OddFastBox :=
  m9t06_05bbb_od2_g0_boxes_c0 ++ m9t06_05bbb_od2_g0_boxes_c1 ++ m9t06_05bbb_od2_g0_boxes_c2 ++
  m9t06_05bbb_od2_g0_boxes_c3
private theorem m9t06_05bbb_od2_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t06_05bbb_pPos m9t06_05bbb_pNeg m9t06_05bbb_pPosCol m9t06_05bbb_pNegCol
      2067 2068 5579 5580 4000 2 48 1 6777 1024
      4609 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t06_05bbb_pPos m9t06_05bbb_pNeg m9t06_05bbb_pPosCol m9t06_05bbb_pNegCol
      2067 2068 5579 5580 4000 2 48 1 6777 1024
      3961 1024 (m9t06_05bbb_od2_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_59 <|
  hr
private theorem m9t06_05bbb_od2_g0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t06_05bbb_pPos m9t06_05bbb_pNeg m9t06_05bbb_pPosCol m9t06_05bbb_pNegCol
      2067 2068 5579 5580 4000 2 48 1 6777 1024
      5569 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t06_05bbb_pPos m9t06_05bbb_pNeg m9t06_05bbb_pPosCol m9t06_05bbb_pNegCol
      2067 2068 5579 5580 4000 2 48 1 6777 1024
      4609 1024 (m9t06_05bbb_od2_g0_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_83 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_84 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_85 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_86 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_87 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_88 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_89 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_90 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_91 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_92 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_93 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_94 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_95 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_96 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_97 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_98 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_99 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_100 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_101 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_102 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_103 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_104 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_105 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_106 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_107 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_108 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_109 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_110 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_111 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_112 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_113 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_114 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_115 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_116 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_117 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_118 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_119 <|
  hr
private theorem m9t06_05bbb_od2_g0_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t06_05bbb_pPos m9t06_05bbb_pNeg m9t06_05bbb_pPosCol m9t06_05bbb_pNegCol
      2067 2068 5579 5580 4000 2 48 1 6777 1024
      6473 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t06_05bbb_pPos m9t06_05bbb_pNeg m9t06_05bbb_pPosCol m9t06_05bbb_pNegCol
      2067 2068 5579 5580 4000 2 48 1 6777 1024
      5569 1024 (m9t06_05bbb_od2_g0_boxes_c2 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_120 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_121 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_122 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_123 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_124 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_125 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_126 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_127 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_128 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_129 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_130 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_131 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_132 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_133 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_134 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_135 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_136 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_137 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_138 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_139 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_140 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_141 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_142 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_143 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_144 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_145 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_146 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_147 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_148 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_149 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_150 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_151 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_152 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_153 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_154 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_155 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_156 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_157 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_158 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_159 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_160 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_161 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_162 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_163 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_164 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_165 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_166 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_167 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_168 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_169 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_170 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_171 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_172 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_173 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_174 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_175 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_176 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_177 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_178 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_179 <|
  hr
private theorem m9t06_05bbb_od2_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t06_05bbb_pPos m9t06_05bbb_pNeg m9t06_05bbb_pPosCol m9t06_05bbb_pNegCol
      2067 2068 5579 5580 4000 2 48 1 6777 1024
      6473 1024 m9t06_05bbb_od2_g0_boxes_c3 = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_180 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_181 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_182 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_183 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_184 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_185 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_186 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_187 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_188 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_189 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_190 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_191 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_192 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_193 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_194 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_195 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_196 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_197 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_198 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_199 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_200 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_201 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_202 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_203 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_204 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_205 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_206 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od2_g0_207 <|
  checkOddSegFast_nil (by decide)
private theorem m9t06_05bbb_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t06_05bbb_pPos m9t06_05bbb_pNeg m9t06_05bbb_pPosCol m9t06_05bbb_pNegCol
      2067 2068 5579 5580 4000 2 48 1 6777 1024
      3961 1024 m9t06_05bbb_od2_g0_boxes = true :=
  m9t06_05bbb_od2_g0_ok_s0 <|
  m9t06_05bbb_od2_g0_ok_s1 <|
  m9t06_05bbb_od2_g0_ok_s2 <|
  m9t06_05bbb_od2_g0_ok_last

private theorem m9t06_05bbb_od2_g0 :
    OnRect 2067 2068 5579 5580 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t06_05bbb_alpha 48 1 2
        3961 1024 6777 1024) :=
  m9t06_05bbb_gOddSeg 2 3961 1024 (by decide) 6777 1024 (by decide)
    m9t06_05bbb_od2_g0_boxes rfl m9t06_05bbb_od2_g0_ok

private theorem m9t06_05bbb_od3_g0_0 :
    m9t06_05bbb_odBoxOk 3
      ⟨512, 513, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g0_1 :
    m9t06_05bbb_odBoxOk 3
      ⟨513, 514, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private def m9t06_05bbb_od3_g0_boxes : List OddFastBox :=
  [⟨512, 513, 128, 44, 15, 1, true⟩, ⟨513, 514, 128, 44, 13, 1, true⟩]
private theorem m9t06_05bbb_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t06_05bbb_pPos m9t06_05bbb_pNeg m9t06_05bbb_pPosCol m9t06_05bbb_pNegCol
      2067 2068 5579 5580 4000 3 48 1 514 128 512 128 m9t06_05bbb_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m9t06_05bbb_od3_g0 :
    OnRect 2067 2068 5579 5580 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t06_05bbb_alpha 48 1 3
        512 128 514 128) :=
  m9t06_05bbb_gOddSeg 3 512 128 (by decide) 514 128 (by decide)
    m9t06_05bbb_od3_g0_boxes rfl m9t06_05bbb_od3_g0_ok

private theorem m9t06_05bbb_od3_g1_0 :
    m9t06_05bbb_odBoxOk 3
      ⟨2304, 2309, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_1 :
    m9t06_05bbb_odBoxOk 3
      ⟨2309, 2314, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_2 :
    m9t06_05bbb_odBoxOk 3
      ⟨2314, 2319, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_3 :
    m9t06_05bbb_odBoxOk 3
      ⟨2319, 2324, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_4 :
    m9t06_05bbb_odBoxOk 3
      ⟨4648, 4653, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_5 :
    m9t06_05bbb_odBoxOk 3
      ⟨4653, 4658, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_6 :
    m9t06_05bbb_odBoxOk 3
      ⟨4658, 4663, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_7 :
    m9t06_05bbb_odBoxOk 3
      ⟨4663, 4668, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_8 :
    m9t06_05bbb_odBoxOk 3
      ⟨4668, 4673, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_9 :
    m9t06_05bbb_odBoxOk 3
      ⟨4673, 4678, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_10 :
    m9t06_05bbb_odBoxOk 3
      ⟨4678, 4683, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_11 :
    m9t06_05bbb_odBoxOk 3
      ⟨4683, 4688, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_12 :
    m9t06_05bbb_odBoxOk 3
      ⟨4688, 4693, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_13 :
    m9t06_05bbb_odBoxOk 3
      ⟨4693, 4698, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_14 :
    m9t06_05bbb_odBoxOk 3
      ⟨4698, 4703, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_15 :
    m9t06_05bbb_odBoxOk 3
      ⟨4703, 4708, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_16 :
    m9t06_05bbb_odBoxOk 3
      ⟨4708, 4713, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_17 :
    m9t06_05bbb_odBoxOk 3
      ⟨4713, 4718, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_18 :
    m9t06_05bbb_odBoxOk 3
      ⟨4718, 4723, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_19 :
    m9t06_05bbb_odBoxOk 3
      ⟨9446, 9451, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_20 :
    m9t06_05bbb_odBoxOk 3
      ⟨9451, 9456, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_21 :
    m9t06_05bbb_odBoxOk 3
      ⟨9456, 9461, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_22 :
    m9t06_05bbb_odBoxOk 3
      ⟨9461, 9466, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_23 :
    m9t06_05bbb_odBoxOk 3
      ⟨9466, 9471, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_24 :
    m9t06_05bbb_odBoxOk 3
      ⟨9471, 9476, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_25 :
    m9t06_05bbb_odBoxOk 3
      ⟨9476, 9481, 2048, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_26 :
    m9t06_05bbb_odBoxOk 3
      ⟨9481, 9486, 2048, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_27 :
    m9t06_05bbb_odBoxOk 3
      ⟨9486, 9491, 2048, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_28 :
    m9t06_05bbb_odBoxOk 3
      ⟨9491, 9496, 2048, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_29 :
    m9t06_05bbb_odBoxOk 3
      ⟨9496, 9501, 2048, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_30 :
    m9t06_05bbb_odBoxOk 3
      ⟨9501, 9506, 2048, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_31 :
    m9t06_05bbb_odBoxOk 3
      ⟨9506, 9511, 2048, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_32 :
    m9t06_05bbb_odBoxOk 3
      ⟨9511, 9516, 2048, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_33 :
    m9t06_05bbb_odBoxOk 3
      ⟨9516, 9521, 2048, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_34 :
    m9t06_05bbb_odBoxOk 3
      ⟨9521, 9526, 2048, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_35 :
    m9t06_05bbb_odBoxOk 3
      ⟨9526, 9531, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_36 :
    m9t06_05bbb_odBoxOk 3
      ⟨9531, 9536, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_37 :
    m9t06_05bbb_odBoxOk 3
      ⟨9536, 9541, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_38 :
    m9t06_05bbb_odBoxOk 3
      ⟨9541, 9546, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_39 :
    m9t06_05bbb_odBoxOk 3
      ⟨9546, 9551, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_40 :
    m9t06_05bbb_odBoxOk 3
      ⟨9551, 9556, 2048, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_41 :
    m9t06_05bbb_odBoxOk 3
      ⟨4778, 4783, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_42 :
    m9t06_05bbb_odBoxOk 3
      ⟨4783, 4788, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_43 :
    m9t06_05bbb_odBoxOk 3
      ⟨4788, 4793, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_44 :
    m9t06_05bbb_odBoxOk 3
      ⟨4793, 4798, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_45 :
    m9t06_05bbb_odBoxOk 3
      ⟨4798, 4803, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_46 :
    m9t06_05bbb_odBoxOk 3
      ⟨4803, 4808, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_47 :
    m9t06_05bbb_odBoxOk 3
      ⟨4808, 4813, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_48 :
    m9t06_05bbb_odBoxOk 3
      ⟨4813, 4818, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_49 :
    m9t06_05bbb_odBoxOk 3
      ⟨4818, 4823, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_50 :
    m9t06_05bbb_odBoxOk 3
      ⟨4823, 4828, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_51 :
    m9t06_05bbb_odBoxOk 3
      ⟨2414, 2419, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_52 :
    m9t06_05bbb_odBoxOk 3
      ⟨2419, 2424, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_53 :
    m9t06_05bbb_odBoxOk 3
      ⟨2424, 2429, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_54 :
    m9t06_05bbb_odBoxOk 3
      ⟨2429, 2434, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_55 :
    m9t06_05bbb_odBoxOk 3
      ⟨2434, 2439, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_56 :
    m9t06_05bbb_odBoxOk 3
      ⟨2439, 2444, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_57 :
    m9t06_05bbb_odBoxOk 3
      ⟨2444, 2449, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_58 :
    m9t06_05bbb_odBoxOk 3
      ⟨2449, 2454, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_59 :
    m9t06_05bbb_odBoxOk 3
      ⟨2454, 2459, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od3_g1_60 :
    m9t06_05bbb_odBoxOk 3
      ⟨2459, 2464, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t06_05bbb_od3_g1_boxes : List OddFastBox :=
  [⟨2304, 2309, 512, 44, 14, 1, false⟩, ⟨2309, 2314, 512, 44, 15, 1, false⟩,
   ⟨2314, 2319, 512, 44, 15, 1, false⟩, ⟨2319, 2324, 512, 44, 16, 1, false⟩,
   ⟨4648, 4653, 1024, 50, 14, 1, false⟩, ⟨4653, 4658, 1024, 50, 14, 1, false⟩,
   ⟨4658, 4663, 1024, 50, 14, 1, false⟩, ⟨4663, 4668, 1024, 50, 14, 1, false⟩,
   ⟨4668, 4673, 1024, 50, 14, 1, false⟩, ⟨4673, 4678, 1024, 50, 14, 1, false⟩,
   ⟨4678, 4683, 1024, 50, 14, 1, false⟩, ⟨4683, 4688, 1024, 50, 14, 1, false⟩,
   ⟨4688, 4693, 1024, 50, 15, 1, false⟩, ⟨4693, 4698, 1024, 50, 15, 1, false⟩,
   ⟨4698, 4703, 1024, 50, 15, 1, false⟩, ⟨4703, 4708, 1024, 50, 16, 1, false⟩,
   ⟨4708, 4713, 1024, 50, 16, 1, false⟩, ⟨4713, 4718, 1024, 50, 16, 1, false⟩,
   ⟨4718, 4723, 1024, 50, 18, 1, false⟩, ⟨9446, 9451, 2048, 50, 16, 1, false⟩,
   ⟨9451, 9456, 2048, 50, 16, 1, false⟩, ⟨9456, 9461, 2048, 50, 16, 1, false⟩,
   ⟨9461, 9466, 2048, 50, 16, 1, false⟩, ⟨9466, 9471, 2048, 50, 16, 1, false⟩,
   ⟨9471, 9476, 2048, 50, 16, 1, false⟩, ⟨9476, 9481, 2048, 50, 17, 1, false⟩,
   ⟨9481, 9486, 2048, 50, 17, 1, false⟩, ⟨9486, 9491, 2048, 50, 18, 1, false⟩,
   ⟨9491, 9496, 2048, 50, 18, 1, false⟩, ⟨9496, 9501, 2048, 50, 18, 1, false⟩,
   ⟨9501, 9506, 2048, 50, 18, 1, false⟩, ⟨9506, 9511, 2048, 50, 18, 1, false⟩,
   ⟨9511, 9516, 2048, 50, 18, 1, false⟩, ⟨9516, 9521, 2048, 50, 17, 1, false⟩,
   ⟨9521, 9526, 2048, 50, 17, 1, false⟩, ⟨9526, 9531, 2048, 50, 16, 1, false⟩,
   ⟨9531, 9536, 2048, 50, 16, 1, false⟩, ⟨9536, 9541, 2048, 50, 16, 1, false⟩,
   ⟨9541, 9546, 2048, 50, 16, 1, false⟩, ⟨9546, 9551, 2048, 50, 16, 1, false⟩,
   ⟨9551, 9556, 2048, 50, 16, 1, false⟩, ⟨4778, 4783, 1024, 50, 17, 1, false⟩,
   ⟨4783, 4788, 1024, 50, 16, 1, false⟩, ⟨4788, 4793, 1024, 50, 16, 1, false⟩,
   ⟨4793, 4798, 1024, 50, 15, 1, false⟩, ⟨4798, 4803, 1024, 50, 15, 1, false⟩,
   ⟨4803, 4808, 1024, 50, 15, 1, false⟩, ⟨4808, 4813, 1024, 50, 15, 1, false⟩,
   ⟨4813, 4818, 1024, 50, 14, 1, false⟩, ⟨4818, 4823, 1024, 50, 14, 1, false⟩,
   ⟨4823, 4828, 1024, 50, 14, 1, false⟩, ⟨2414, 2419, 512, 44, 16, 1, false⟩,
   ⟨2419, 2424, 512, 44, 15, 1, false⟩, ⟨2424, 2429, 512, 44, 15, 1, false⟩,
   ⟨2429, 2434, 512, 44, 14, 1, false⟩, ⟨2434, 2439, 512, 44, 14, 1, false⟩,
   ⟨2439, 2444, 512, 44, 14, 1, false⟩, ⟨2444, 2449, 512, 44, 14, 1, false⟩,
   ⟨2449, 2454, 512, 44, 14, 1, false⟩, ⟨2454, 2459, 512, 44, 13, 1, false⟩,
   ⟨2459, 2464, 512, 44, 13, 1, false⟩]
private theorem m9t06_05bbb_od3_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t06_05bbb_pPos m9t06_05bbb_pNeg m9t06_05bbb_pPosCol m9t06_05bbb_pNegCol
      2067 2068 5579 5580 4000 3 48 1 2464 512 2304 512 m9t06_05bbb_od3_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_55 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_56 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_57 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_58 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_59 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od3_g1_60 <|
  checkOddSegFast_nil (by decide)

private theorem m9t06_05bbb_od3_g1 :
    OnRect 2067 2068 5579 5580 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t06_05bbb_alpha 48 1 3
        2304 512 2464 512) :=
  m9t06_05bbb_gOddSeg 3 2304 512 (by decide) 2464 512 (by decide)
    m9t06_05bbb_od3_g1_boxes rfl m9t06_05bbb_od3_g1_ok

private theorem m9t06_05bbb_od4_g0_0 :
    m9t06_05bbb_odBoxOk 4
      ⟨3114, 3119, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od4_g0_1 :
    m9t06_05bbb_odBoxOk 4
      ⟨3119, 3124, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od4_g0_2 :
    m9t06_05bbb_odBoxOk 4
      ⟨3124, 3129, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od4_g0_3 :
    m9t06_05bbb_odBoxOk 4
      ⟨3129, 3134, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od4_g0_4 :
    m9t06_05bbb_odBoxOk 4
      ⟨3134, 3139, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od4_g0_5 :
    m9t06_05bbb_odBoxOk 4
      ⟨3139, 3144, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od4_g0_6 :
    m9t06_05bbb_odBoxOk 4
      ⟨3144, 3149, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od4_g0_7 :
    m9t06_05bbb_odBoxOk 4
      ⟨3149, 3154, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t06_05bbb_od4_g0_boxes : List OddFastBox :=
  [⟨3114, 3119, 512, 42, 13, 1, false⟩, ⟨3119, 3124, 512, 42, 13, 1, false⟩,
   ⟨3124, 3129, 512, 42, 14, 1, false⟩, ⟨3129, 3134, 512, 42, 14, 1, false⟩,
   ⟨3134, 3139, 512, 42, 14, 1, false⟩, ⟨3139, 3144, 512, 42, 13, 1, false⟩,
   ⟨3144, 3149, 512, 42, 13, 1, false⟩, ⟨3149, 3154, 512, 42, 13, 1, false⟩]
private theorem m9t06_05bbb_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t06_05bbb_pPos m9t06_05bbb_pNeg m9t06_05bbb_pPosCol m9t06_05bbb_pNegCol
      2067 2068 5579 5580 4000 4 48 1 3154 512 3114 512 m9t06_05bbb_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od4_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t06_05bbb_od4_g0 :
    OnRect 2067 2068 5579 5580 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t06_05bbb_alpha 48 1 4
        3114 512 3154 512) :=
  m9t06_05bbb_gOddSeg 4 3114 512 (by decide) 3154 512 (by decide)
    m9t06_05bbb_od4_g0_boxes rfl m9t06_05bbb_od4_g0_ok

private theorem m9t06_05bbb_od5_g0_0 :
    m9t06_05bbb_odBoxOk 5
      ⟨6635, 6651, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_1 :
    m9t06_05bbb_odBoxOk 5
      ⟨6651, 6667, 1024, 42, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_2 :
    m9t06_05bbb_odBoxOk 5
      ⟨6667, 6675, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_3 :
    m9t06_05bbb_odBoxOk 5
      ⟨6675, 6683, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_4 :
    m9t06_05bbb_odBoxOk 5
      ⟨6683, 6691, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_5 :
    m9t06_05bbb_odBoxOk 5
      ⟨6691, 6699, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_6 :
    m9t06_05bbb_odBoxOk 5
      ⟨6699, 6707, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_7 :
    m9t06_05bbb_odBoxOk 5
      ⟨6707, 6715, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_8 :
    m9t06_05bbb_odBoxOk 5
      ⟨6715, 6723, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_9 :
    m9t06_05bbb_odBoxOk 5
      ⟨6723, 6731, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_10 :
    m9t06_05bbb_odBoxOk 5
      ⟨6731, 6739, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_11 :
    m9t06_05bbb_odBoxOk 5
      ⟨6739, 6747, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_12 :
    m9t06_05bbb_odBoxOk 5
      ⟨6747, 6755, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_13 :
    m9t06_05bbb_odBoxOk 5
      ⟨6755, 6763, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_14 :
    m9t06_05bbb_odBoxOk 5
      ⟨6763, 6771, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_15 :
    m9t06_05bbb_odBoxOk 5
      ⟨6771, 6779, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_16 :
    m9t06_05bbb_odBoxOk 5
      ⟨6779, 6787, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_17 :
    m9t06_05bbb_odBoxOk 5
      ⟨6787, 6795, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_18 :
    m9t06_05bbb_odBoxOk 5
      ⟨6795, 6803, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_19 :
    m9t06_05bbb_odBoxOk 5
      ⟨6803, 6811, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_20 :
    m9t06_05bbb_odBoxOk 5
      ⟨6811, 6819, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_21 :
    m9t06_05bbb_odBoxOk 5
      ⟨6819, 6827, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_22 :
    m9t06_05bbb_odBoxOk 5
      ⟨6827, 6835, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_23 :
    m9t06_05bbb_odBoxOk 5
      ⟨6835, 6843, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_24 :
    m9t06_05bbb_odBoxOk 5
      ⟨6843, 6851, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_25 :
    m9t06_05bbb_odBoxOk 5
      ⟨6851, 6859, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_26 :
    m9t06_05bbb_odBoxOk 5
      ⟨6859, 6867, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_27 :
    m9t06_05bbb_odBoxOk 5
      ⟨6867, 6875, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_28 :
    m9t06_05bbb_odBoxOk 5
      ⟨6875, 6883, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_29 :
    m9t06_05bbb_odBoxOk 5
      ⟨6883, 6891, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_30 :
    m9t06_05bbb_odBoxOk 5
      ⟨6891, 6899, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_31 :
    m9t06_05bbb_odBoxOk 5
      ⟨6899, 6907, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_32 :
    m9t06_05bbb_odBoxOk 5
      ⟨6907, 6915, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_33 :
    m9t06_05bbb_odBoxOk 5
      ⟨6915, 6923, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_34 :
    m9t06_05bbb_odBoxOk 5
      ⟨6923, 6931, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_35 :
    m9t06_05bbb_odBoxOk 5
      ⟨6931, 6939, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_36 :
    m9t06_05bbb_odBoxOk 5
      ⟨6939, 6947, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_37 :
    m9t06_05bbb_odBoxOk 5
      ⟨6947, 6955, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_38 :
    m9t06_05bbb_odBoxOk 5
      ⟨6955, 6963, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_39 :
    m9t06_05bbb_odBoxOk 5
      ⟨6963, 6971, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_40 :
    m9t06_05bbb_odBoxOk 5
      ⟨6971, 6979, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_41 :
    m9t06_05bbb_odBoxOk 5
      ⟨6979, 6987, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_42 :
    m9t06_05bbb_odBoxOk 5
      ⟨6987, 6995, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_43 :
    m9t06_05bbb_odBoxOk 5
      ⟨6995, 7003, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_44 :
    m9t06_05bbb_odBoxOk 5
      ⟨7003, 7011, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_45 :
    m9t06_05bbb_odBoxOk 5
      ⟨7011, 7019, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_46 :
    m9t06_05bbb_odBoxOk 5
      ⟨7019, 7027, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_47 :
    m9t06_05bbb_odBoxOk 5
      ⟨7027, 7035, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_48 :
    m9t06_05bbb_odBoxOk 5
      ⟨7035, 7043, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_49 :
    m9t06_05bbb_odBoxOk 5
      ⟨7043, 7051, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_50 :
    m9t06_05bbb_odBoxOk 5
      ⟨7051, 7059, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_51 :
    m9t06_05bbb_odBoxOk 5
      ⟨7059, 7067, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_52 :
    m9t06_05bbb_odBoxOk 5
      ⟨7067, 7075, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_53 :
    m9t06_05bbb_odBoxOk 5
      ⟨7075, 7083, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_54 :
    m9t06_05bbb_odBoxOk 5
      ⟨7083, 7091, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_55 :
    m9t06_05bbb_odBoxOk 5
      ⟨7091, 7099, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_56 :
    m9t06_05bbb_odBoxOk 5
      ⟨7099, 7107, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_57 :
    m9t06_05bbb_odBoxOk 5
      ⟨7107, 7115, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_58 :
    m9t06_05bbb_odBoxOk 5
      ⟨7115, 7123, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_59 :
    m9t06_05bbb_odBoxOk 5
      ⟨7123, 7131, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_60 :
    m9t06_05bbb_odBoxOk 5
      ⟨7131, 7139, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_61 :
    m9t06_05bbb_odBoxOk 5
      ⟨7139, 7147, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_62 :
    m9t06_05bbb_odBoxOk 5
      ⟨7147, 7155, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_63 :
    m9t06_05bbb_odBoxOk 5
      ⟨7155, 7163, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_64 :
    m9t06_05bbb_odBoxOk 5
      ⟨7163, 7171, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_65 :
    m9t06_05bbb_odBoxOk 5
      ⟨7171, 7179, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_66 :
    m9t06_05bbb_odBoxOk 5
      ⟨7179, 7187, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_67 :
    m9t06_05bbb_odBoxOk 5
      ⟨7187, 7195, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_68 :
    m9t06_05bbb_odBoxOk 5
      ⟨7195, 7203, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_69 :
    m9t06_05bbb_odBoxOk 5
      ⟨7203, 7211, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_70 :
    m9t06_05bbb_odBoxOk 5
      ⟨7211, 7227, 1024, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od5_g0_71 :
    m9t06_05bbb_odBoxOk 5
      ⟨7227, 7243, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private def m9t06_05bbb_od5_g0_boxes : List OddFastBox :=
  [⟨6635, 6651, 1024, 42, 14, 1, true⟩, ⟨6651, 6667, 1024, 42, 16, 1, true⟩,
   ⟨6667, 6675, 1024, 42, 14, 1, false⟩, ⟨6675, 6683, 1024, 42, 14, 1, false⟩,
   ⟨6683, 6691, 1024, 42, 14, 1, false⟩, ⟨6691, 6699, 1024, 42, 14, 1, false⟩,
   ⟨6699, 6707, 1024, 42, 15, 1, false⟩, ⟨6707, 6715, 1024, 42, 15, 1, false⟩,
   ⟨6715, 6723, 1024, 42, 15, 1, false⟩, ⟨6723, 6731, 1024, 42, 15, 1, false⟩,
   ⟨6731, 6739, 1024, 42, 15, 1, false⟩, ⟨6739, 6747, 1024, 42, 14, 1, false⟩,
   ⟨6747, 6755, 1024, 42, 14, 1, false⟩, ⟨6755, 6763, 1024, 42, 14, 1, false⟩,
   ⟨6763, 6771, 1024, 42, 14, 1, false⟩, ⟨6771, 6779, 1024, 42, 14, 1, false⟩,
   ⟨6779, 6787, 1024, 42, 14, 1, false⟩, ⟨6787, 6795, 1024, 42, 14, 1, false⟩,
   ⟨6795, 6803, 1024, 42, 14, 1, false⟩, ⟨6803, 6811, 1024, 42, 14, 1, false⟩,
   ⟨6811, 6819, 1024, 42, 14, 1, false⟩, ⟨6819, 6827, 1024, 42, 14, 1, false⟩,
   ⟨6827, 6835, 1024, 42, 14, 1, false⟩, ⟨6835, 6843, 1024, 42, 14, 1, false⟩,
   ⟨6843, 6851, 1024, 42, 14, 1, false⟩, ⟨6851, 6859, 1024, 42, 13, 1, false⟩,
   ⟨6859, 6867, 1024, 42, 13, 1, false⟩, ⟨6867, 6875, 1024, 42, 13, 1, false⟩,
   ⟨6875, 6883, 1024, 42, 13, 1, false⟩, ⟨6883, 6891, 1024, 42, 13, 1, false⟩,
   ⟨6891, 6899, 1024, 42, 13, 1, false⟩, ⟨6899, 6907, 1024, 42, 13, 1, false⟩,
   ⟨6907, 6915, 1024, 42, 13, 1, false⟩, ⟨6915, 6923, 1024, 42, 13, 1, false⟩,
   ⟨6923, 6931, 1024, 42, 13, 1, false⟩, ⟨6931, 6939, 1024, 42, 13, 1, false⟩,
   ⟨6939, 6947, 1024, 42, 13, 1, false⟩, ⟨6947, 6955, 1024, 42, 13, 1, false⟩,
   ⟨6955, 6963, 1024, 42, 13, 1, false⟩, ⟨6963, 6971, 1024, 42, 13, 1, false⟩,
   ⟨6971, 6979, 1024, 42, 13, 1, false⟩, ⟨6979, 6987, 1024, 42, 13, 1, false⟩,
   ⟨6987, 6995, 1024, 42, 13, 1, false⟩, ⟨6995, 7003, 1024, 42, 13, 1, false⟩,
   ⟨7003, 7011, 1024, 42, 13, 1, false⟩, ⟨7011, 7019, 1024, 42, 13, 1, false⟩,
   ⟨7019, 7027, 1024, 42, 13, 1, false⟩, ⟨7027, 7035, 1024, 42, 14, 1, false⟩,
   ⟨7035, 7043, 1024, 42, 14, 1, false⟩, ⟨7043, 7051, 1024, 42, 14, 1, false⟩,
   ⟨7051, 7059, 1024, 42, 14, 1, false⟩, ⟨7059, 7067, 1024, 42, 14, 1, false⟩,
   ⟨7067, 7075, 1024, 42, 14, 1, false⟩, ⟨7075, 7083, 1024, 42, 14, 1, false⟩,
   ⟨7083, 7091, 1024, 42, 14, 1, false⟩, ⟨7091, 7099, 1024, 42, 14, 1, false⟩,
   ⟨7099, 7107, 1024, 42, 14, 1, false⟩, ⟨7107, 7115, 1024, 42, 14, 1, false⟩,
   ⟨7115, 7123, 1024, 42, 14, 1, false⟩, ⟨7123, 7131, 1024, 42, 14, 1, false⟩,
   ⟨7131, 7139, 1024, 42, 14, 1, false⟩, ⟨7139, 7147, 1024, 42, 14, 1, false⟩,
   ⟨7147, 7155, 1024, 42, 14, 1, false⟩, ⟨7155, 7163, 1024, 42, 13, 1, false⟩,
   ⟨7163, 7171, 1024, 42, 13, 1, false⟩, ⟨7171, 7179, 1024, 41, 13, 1, false⟩,
   ⟨7179, 7187, 1024, 41, 13, 1, false⟩, ⟨7187, 7195, 1024, 41, 13, 1, false⟩,
   ⟨7195, 7203, 1024, 41, 13, 1, false⟩, ⟨7203, 7211, 1024, 41, 13, 1, false⟩,
   ⟨7211, 7227, 1024, 41, 15, 1, false⟩, ⟨7227, 7243, 1024, 41, 14, 1, false⟩]
private theorem m9t06_05bbb_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t06_05bbb_pPos m9t06_05bbb_pNeg m9t06_05bbb_pPosCol m9t06_05bbb_pNegCol
      2067 2068 5579 5580 4000 5 48 1 7243 1024 6635 1024 m9t06_05bbb_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od5_g0_71 <|
  checkOddSegFast_nil (by decide)

private theorem m9t06_05bbb_od5_g0 :
    OnRect 2067 2068 5579 5580 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t06_05bbb_alpha 48 1 5
        6635 1024 7243 1024) :=
  m9t06_05bbb_gOddSeg 5 6635 1024 (by decide) 7243 1024 (by decide)
    m9t06_05bbb_od5_g0_boxes rfl m9t06_05bbb_od5_g0_ok

private theorem m9t06_05bbb_od6_g0_0 :
    m9t06_05bbb_odBoxOk 6
      ⟨4051, 4054, 512, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od6_g0_1 :
    m9t06_05bbb_odBoxOk 6
      ⟨4054, 4057, 512, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od6_g0_2 :
    m9t06_05bbb_odBoxOk 6
      ⟨4057, 4060, 512, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od6_g0_3 :
    m9t06_05bbb_odBoxOk 6
      ⟨4060, 4063, 512, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od6_g0_4 :
    m9t06_05bbb_odBoxOk 6
      ⟨4063, 4066, 512, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od6_g0_5 :
    m9t06_05bbb_odBoxOk 6
      ⟨4066, 4069, 512, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od6_g0_6 :
    m9t06_05bbb_odBoxOk 6
      ⟨4069, 4075, 512, 41, 15, 1, false⟩ = true := by
  decide +kernel
private def m9t06_05bbb_od6_g0_boxes : List OddFastBox :=
  [⟨4051, 4054, 512, 47, 13, 1, false⟩, ⟨4054, 4057, 512, 47, 13, 1, false⟩,
   ⟨4057, 4060, 512, 47, 13, 1, false⟩, ⟨4060, 4063, 512, 47, 14, 1, false⟩,
   ⟨4063, 4066, 512, 47, 14, 1, false⟩, ⟨4066, 4069, 512, 47, 13, 1, false⟩,
   ⟨4069, 4075, 512, 41, 15, 1, false⟩]
private theorem m9t06_05bbb_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t06_05bbb_pPos m9t06_05bbb_pNeg m9t06_05bbb_pPosCol m9t06_05bbb_pNegCol
      2067 2068 5579 5580 4000 6 48 1 4075 512 4051 512 m9t06_05bbb_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od6_g0_6 <|
  checkOddSegFast_nil (by decide)

private theorem m9t06_05bbb_od6_g0 :
    OnRect 2067 2068 5579 5580 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t06_05bbb_alpha 48 1 6
        4051 512 4075 512) :=
  m9t06_05bbb_gOddSeg 6 4051 512 (by decide) 4075 512 (by decide)
    m9t06_05bbb_od6_g0_boxes rfl m9t06_05bbb_od6_g0_ok

private theorem m9t06_05bbb_od7_g0_0 :
    m9t06_05bbb_odBoxOk 7
      ⟨9025, 9041, 1024, 40, 15, 1, false⟩ = true := by
  decide +kernel
private def m9t06_05bbb_od7_g0_boxes : List OddFastBox :=
  [⟨9025, 9041, 1024, 40, 15, 1, false⟩]
private theorem m9t06_05bbb_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t06_05bbb_pPos m9t06_05bbb_pNeg m9t06_05bbb_pPosCol m9t06_05bbb_pNegCol
      2067 2068 5579 5580 4000 7 48 1 9041 1024 9025 1024 m9t06_05bbb_od7_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od7_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m9t06_05bbb_od7_g0 :
    OnRect 2067 2068 5579 5580 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t06_05bbb_alpha 48 1 7
        9025 1024 9041 1024) :=
  m9t06_05bbb_gOddSeg 7 9025 1024 (by decide) 9041 1024 (by decide)
    m9t06_05bbb_od7_g0_boxes rfl m9t06_05bbb_od7_g0_ok

private theorem m9t06_05bbb_od8_g0_0 :
    m9t06_05bbb_odBoxOk 8
      ⟨2591, 2594, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od8_g0_1 :
    m9t06_05bbb_odBoxOk 8
      ⟨2594, 2597, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od8_g0_2 :
    m9t06_05bbb_odBoxOk 8
      ⟨2597, 2600, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bbb_od8_g0_3 :
    m9t06_05bbb_odBoxOk 8
      ⟨2600, 2603, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private def m9t06_05bbb_od8_g0_boxes : List OddFastBox :=
  [⟨2591, 2594, 256, 38, 11, 1, false⟩, ⟨2594, 2597, 256, 38, 11, 1, false⟩,
   ⟨2597, 2600, 256, 38, 11, 1, false⟩, ⟨2600, 2603, 256, 38, 11, 1, false⟩]
private theorem m9t06_05bbb_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t06_05bbb_pPos m9t06_05bbb_pNeg m9t06_05bbb_pPosCol m9t06_05bbb_pNegCol
      2067 2068 5579 5580 4000 8 48 1 2603 256 2591 256 m9t06_05bbb_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od8_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od8_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t06_05bbb_od8_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m9t06_05bbb_od8_g0 :
    OnRect 2067 2068 5579 5580 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t06_05bbb_alpha 48 1 8
        2591 256 2603 256) :=
  m9t06_05bbb_gOddSeg 8 2591 256 (by decide) 2603 256 (by decide)
    m9t06_05bbb_od8_g0_boxes rfl m9t06_05bbb_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
