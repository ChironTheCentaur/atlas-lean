/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0907Core

/-!
# Tile-level gap boxes for `m9t09_07` (windows the parent `pcp016` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m9t09_07_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m9t09_07_m11 m9t09_07_m12 m9t09_07_m22
      m9t09_07_m11Col m9t09_07_m12Col m9t09_07_m22Col
      m9t09_07_hsI m9t09_07_hσI m9t09_07_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1032 1034 2803 2804 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t09_07_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t09_07_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m9t09_07_m11 m9t09_07_m12 m9t09_07_m22
    m9t09_07_m11Col m9t09_07_m12Col m9t09_07_m22Col
    (by decide) (by decide) (by decide) m9t09_07_mat_ok
    m9t09_07_m11Col_ok m9t09_07_m12Col_ok m9t09_07_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m9t09_07_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m9t09_07_pPos m9t09_07_pNeg
      m9t09_07_pPosCol m9t09_07_pNegCol
      1032 1034 2803 2804 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1032 1034 2803 2804 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t09_07_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m9t09_07_δ0I.Mem s35_scale
      (((2803 + 2804 - (1032 + 1034) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m9t09_07_hδI.Mem s35_scale
      (((2804 - 2803 + (1034 - 1032) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t09_07_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t09_07_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m9t09_07_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m9t09_07_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t09_07_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m9t09_07_psi_ok
    m9t09_07_pPosCol_ok m9t09_07_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m9t09_07_ev2_g0_0 :
    m9t09_07_evBoxOk 2
      ⟨384, 385, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t09_07_ev2_g0_1 :
    m9t09_07_evBoxOk 2
      ⟨385, 386, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private def m9t09_07_ev2_g0_boxes : List EvenFastBox :=
  [⟨384, 385, 128, 23, 7, 1⟩, ⟨385, 386, 128, 23, 6, 1⟩]
private theorem m9t09_07_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9t09_07_m11 m9t09_07_m12 m9t09_07_m22
      m9t09_07_m11Col m9t09_07_m12Col m9t09_07_m22Col
      m9t09_07_hsI m9t09_07_hσI m9t09_07_heI
      2 48 1 386 128 384 128 m9t09_07_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9t09_07_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9t09_07_ev2_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem m9t09_07_ev2_g0 :
    OnRect 1032 1034 2803 2804 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t09_07_alpha 48 1 2
        384 128 386 128) :=
  m9t09_07_gEvenSeg 2 384 128 (by decide) 386 128 (by decide)
    m9t09_07_ev2_g0_boxes rfl m9t09_07_ev2_g0_ok

private theorem m9t09_07_od1_g0_0 :
    m9t09_07_odBoxOk 1
      ⟨3365, 3379, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od1_g0_1 :
    m9t09_07_odBoxOk 1
      ⟨3379, 3393, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od1_g0_2 :
    m9t09_07_odBoxOk 1
      ⟨3393, 3407, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od1_g0_3 :
    m9t09_07_odBoxOk 1
      ⟨3407, 3421, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od1_g0_4 :
    m9t09_07_odBoxOk 1
      ⟨3421, 3435, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od1_g0_5 :
    m9t09_07_odBoxOk 1
      ⟨3435, 3449, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od1_g0_6 :
    m9t09_07_odBoxOk 1
      ⟨3449, 3463, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od1_g0_7 :
    m9t09_07_odBoxOk 1
      ⟨3463, 3477, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t09_07_od1_g0_boxes : List OddFastBox :=
  [⟨3365, 3379, 1024, 45, 13, 1, false⟩, ⟨3379, 3393, 1024, 45, 13, 1, false⟩,
   ⟨3393, 3407, 1024, 45, 13, 1, false⟩, ⟨3407, 3421, 1024, 45, 14, 1, false⟩,
   ⟨3421, 3435, 1024, 45, 14, 1, false⟩, ⟨3435, 3449, 1024, 45, 13, 1, false⟩,
   ⟨3449, 3463, 1024, 45, 13, 1, false⟩, ⟨3463, 3477, 1024, 45, 13, 1, false⟩]
private theorem m9t09_07_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t09_07_pPos m9t09_07_pNeg m9t09_07_pPosCol m9t09_07_pNegCol
      1032 1034 2803 2804 2000 1 48 1 3477 1024 3365 1024 m9t09_07_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od1_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od1_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od1_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od1_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od1_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od1_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od1_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t09_07_od1_g0 :
    OnRect 1032 1034 2803 2804 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t09_07_alpha 48 1 1
        3365 1024 3477 1024) :=
  m9t09_07_gOddSeg 1 3365 1024 (by decide) 3477 1024 (by decide)
    m9t09_07_od1_g0_boxes rfl m9t09_07_od1_g0_ok

private theorem m9t09_07_od2_g0_0 :
    m9t09_07_odBoxOk 2
      ⟨3871, 3887, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_1 :
    m9t09_07_odBoxOk 2
      ⟨3887, 3903, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_2 :
    m9t09_07_odBoxOk 2
      ⟨3903, 3919, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_3 :
    m9t09_07_odBoxOk 2
      ⟨3919, 3935, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_4 :
    m9t09_07_odBoxOk 2
      ⟨3935, 3951, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_5 :
    m9t09_07_odBoxOk 2
      ⟨3951, 3967, 1024, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_6 :
    m9t09_07_odBoxOk 2
      ⟨3967, 3975, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_7 :
    m9t09_07_odBoxOk 2
      ⟨3975, 3983, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_8 :
    m9t09_07_odBoxOk 2
      ⟨3983, 3991, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_9 :
    m9t09_07_odBoxOk 2
      ⟨3991, 3999, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_10 :
    m9t09_07_odBoxOk 2
      ⟨3999, 4007, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_11 :
    m9t09_07_odBoxOk 2
      ⟨4007, 4015, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_12 :
    m9t09_07_odBoxOk 2
      ⟨4015, 4023, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_13 :
    m9t09_07_odBoxOk 2
      ⟨4023, 4031, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_14 :
    m9t09_07_odBoxOk 2
      ⟨4031, 4039, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_15 :
    m9t09_07_odBoxOk 2
      ⟨4039, 4047, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_16 :
    m9t09_07_odBoxOk 2
      ⟨4047, 4055, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_17 :
    m9t09_07_odBoxOk 2
      ⟨4055, 4063, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_18 :
    m9t09_07_odBoxOk 2
      ⟨4063, 4071, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_19 :
    m9t09_07_odBoxOk 2
      ⟨4071, 4079, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_20 :
    m9t09_07_odBoxOk 2
      ⟨4079, 4087, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_21 :
    m9t09_07_odBoxOk 2
      ⟨4087, 4095, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_22 :
    m9t09_07_odBoxOk 2
      ⟨4095, 4103, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_23 :
    m9t09_07_odBoxOk 2
      ⟨4103, 4111, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_24 :
    m9t09_07_odBoxOk 2
      ⟨4111, 4119, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_25 :
    m9t09_07_odBoxOk 2
      ⟨4119, 4127, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_26 :
    m9t09_07_odBoxOk 2
      ⟨4127, 4135, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_27 :
    m9t09_07_odBoxOk 2
      ⟨4135, 4143, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_28 :
    m9t09_07_odBoxOk 2
      ⟨4143, 4151, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_29 :
    m9t09_07_odBoxOk 2
      ⟨4151, 4159, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_30 :
    m9t09_07_odBoxOk 2
      ⟨4159, 4167, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_31 :
    m9t09_07_odBoxOk 2
      ⟨4167, 4175, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_32 :
    m9t09_07_odBoxOk 2
      ⟨4175, 4183, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_33 :
    m9t09_07_odBoxOk 2
      ⟨4183, 4191, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_34 :
    m9t09_07_odBoxOk 2
      ⟨4191, 4199, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_35 :
    m9t09_07_odBoxOk 2
      ⟨4199, 4207, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_36 :
    m9t09_07_odBoxOk 2
      ⟨4207, 4215, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_37 :
    m9t09_07_odBoxOk 2
      ⟨4215, 4223, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_38 :
    m9t09_07_odBoxOk 2
      ⟨4223, 4231, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_39 :
    m9t09_07_odBoxOk 2
      ⟨4231, 4247, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_40 :
    m9t09_07_odBoxOk 2
      ⟨4247, 4263, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_41 :
    m9t09_07_odBoxOk 2
      ⟨4263, 4279, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_42 :
    m9t09_07_odBoxOk 2
      ⟨4279, 4295, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_43 :
    m9t09_07_odBoxOk 2
      ⟨4295, 4311, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_44 :
    m9t09_07_odBoxOk 2
      ⟨4311, 4327, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_45 :
    m9t09_07_odBoxOk 2
      ⟨4327, 4343, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_46 :
    m9t09_07_odBoxOk 2
      ⟨4343, 4359, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_47 :
    m9t09_07_odBoxOk 2
      ⟨4359, 4375, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_48 :
    m9t09_07_odBoxOk 2
      ⟨4375, 4391, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_49 :
    m9t09_07_odBoxOk 2
      ⟨4391, 4407, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_50 :
    m9t09_07_odBoxOk 2
      ⟨4407, 4423, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_51 :
    m9t09_07_odBoxOk 2
      ⟨4423, 4439, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_52 :
    m9t09_07_odBoxOk 2
      ⟨4439, 4455, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_53 :
    m9t09_07_odBoxOk 2
      ⟨4455, 4471, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_54 :
    m9t09_07_odBoxOk 2
      ⟨4471, 4487, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_55 :
    m9t09_07_odBoxOk 2
      ⟨4487, 4503, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_56 :
    m9t09_07_odBoxOk 2
      ⟨4503, 4519, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_57 :
    m9t09_07_odBoxOk 2
      ⟨4519, 4535, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_58 :
    m9t09_07_odBoxOk 2
      ⟨4535, 4551, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_59 :
    m9t09_07_odBoxOk 2
      ⟨4551, 4567, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_60 :
    m9t09_07_odBoxOk 2
      ⟨4567, 4583, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_61 :
    m9t09_07_odBoxOk 2
      ⟨4583, 4599, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_62 :
    m9t09_07_odBoxOk 2
      ⟨4599, 4615, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_63 :
    m9t09_07_odBoxOk 2
      ⟨4615, 4631, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_64 :
    m9t09_07_odBoxOk 2
      ⟨4631, 4647, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_65 :
    m9t09_07_odBoxOk 2
      ⟨4647, 4663, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_66 :
    m9t09_07_odBoxOk 2
      ⟨4663, 4679, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_67 :
    m9t09_07_odBoxOk 2
      ⟨4679, 4695, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_68 :
    m9t09_07_odBoxOk 2
      ⟨4695, 4711, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_69 :
    m9t09_07_odBoxOk 2
      ⟨4711, 4727, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_70 :
    m9t09_07_odBoxOk 2
      ⟨4727, 4743, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_71 :
    m9t09_07_odBoxOk 2
      ⟨4743, 4759, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_72 :
    m9t09_07_odBoxOk 2
      ⟨4759, 4775, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_73 :
    m9t09_07_odBoxOk 2
      ⟨4775, 4791, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_74 :
    m9t09_07_odBoxOk 2
      ⟨4791, 4807, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_75 :
    m9t09_07_odBoxOk 2
      ⟨4807, 4823, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_76 :
    m9t09_07_odBoxOk 2
      ⟨4823, 4839, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_77 :
    m9t09_07_odBoxOk 2
      ⟨4839, 4855, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_78 :
    m9t09_07_odBoxOk 2
      ⟨4855, 4871, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_79 :
    m9t09_07_odBoxOk 2
      ⟨4871, 4887, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_80 :
    m9t09_07_odBoxOk 2
      ⟨4887, 4903, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_81 :
    m9t09_07_odBoxOk 2
      ⟨4903, 4919, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_82 :
    m9t09_07_odBoxOk 2
      ⟨4919, 4935, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_83 :
    m9t09_07_odBoxOk 2
      ⟨4935, 4951, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_84 :
    m9t09_07_odBoxOk 2
      ⟨4951, 4967, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_85 :
    m9t09_07_odBoxOk 2
      ⟨4967, 4983, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_86 :
    m9t09_07_odBoxOk 2
      ⟨4983, 4999, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_87 :
    m9t09_07_odBoxOk 2
      ⟨4999, 5015, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_88 :
    m9t09_07_odBoxOk 2
      ⟨5015, 5031, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_89 :
    m9t09_07_odBoxOk 2
      ⟨5031, 5047, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_90 :
    m9t09_07_odBoxOk 2
      ⟨5047, 5063, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_91 :
    m9t09_07_odBoxOk 2
      ⟨5063, 5079, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_92 :
    m9t09_07_odBoxOk 2
      ⟨5079, 5095, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_93 :
    m9t09_07_odBoxOk 2
      ⟨5095, 5111, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_94 :
    m9t09_07_odBoxOk 2
      ⟨5111, 5127, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_95 :
    m9t09_07_odBoxOk 2
      ⟨5127, 5143, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_96 :
    m9t09_07_odBoxOk 2
      ⟨5143, 5159, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_97 :
    m9t09_07_odBoxOk 2
      ⟨5159, 5175, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_98 :
    m9t09_07_odBoxOk 2
      ⟨5175, 5191, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_99 :
    m9t09_07_odBoxOk 2
      ⟨5191, 5207, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_100 :
    m9t09_07_odBoxOk 2
      ⟨5207, 5223, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_101 :
    m9t09_07_odBoxOk 2
      ⟨5223, 5239, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_102 :
    m9t09_07_odBoxOk 2
      ⟨5239, 5255, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_103 :
    m9t09_07_odBoxOk 2
      ⟨5255, 5271, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_104 :
    m9t09_07_odBoxOk 2
      ⟨5271, 5287, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_105 :
    m9t09_07_odBoxOk 2
      ⟨5287, 5303, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_106 :
    m9t09_07_odBoxOk 2
      ⟨5303, 5319, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_107 :
    m9t09_07_odBoxOk 2
      ⟨5319, 5335, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_108 :
    m9t09_07_odBoxOk 2
      ⟨5335, 5351, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_109 :
    m9t09_07_odBoxOk 2
      ⟨5351, 5367, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od2_g0_110 :
    m9t09_07_odBoxOk 2
      ⟨5367, 5391, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t09_07_od2_g0_boxes_c0 : List OddFastBox :=
  [⟨3871, 3887, 1024, 45, 14, 1, false⟩, ⟨3887, 3903, 1024, 45, 15, 1, false⟩,
   ⟨3903, 3919, 1024, 45, 15, 1, false⟩, ⟨3919, 3935, 1024, 45, 15, 1, false⟩,
   ⟨3935, 3951, 1024, 45, 15, 1, false⟩, ⟨3951, 3967, 1024, 45, 16, 1, false⟩,
   ⟨3967, 3975, 1024, 45, 14, 1, false⟩, ⟨3975, 3983, 1024, 45, 14, 1, false⟩,
   ⟨3983, 3991, 1024, 45, 14, 1, false⟩, ⟨3991, 3999, 1024, 45, 14, 1, false⟩,
   ⟨3999, 4007, 1024, 45, 14, 1, false⟩, ⟨4007, 4015, 1024, 45, 14, 1, false⟩,
   ⟨4015, 4023, 1024, 45, 14, 1, false⟩, ⟨4023, 4031, 1024, 45, 14, 1, false⟩,
   ⟨4031, 4039, 1024, 45, 14, 1, false⟩, ⟨4039, 4047, 1024, 45, 14, 1, false⟩,
   ⟨4047, 4055, 1024, 45, 14, 1, false⟩, ⟨4055, 4063, 1024, 45, 14, 1, false⟩,
   ⟨4063, 4071, 1024, 45, 14, 1, false⟩, ⟨4071, 4079, 1024, 45, 14, 1, false⟩,
   ⟨4079, 4087, 1024, 45, 14, 1, false⟩, ⟨4087, 4095, 1024, 45, 14, 1, false⟩,
   ⟨4095, 4103, 1024, 45, 14, 1, false⟩, ⟨4103, 4111, 1024, 44, 14, 1, false⟩,
   ⟨4111, 4119, 1024, 44, 14, 1, false⟩, ⟨4119, 4127, 1024, 44, 14, 1, false⟩,
   ⟨4127, 4135, 1024, 44, 14, 1, false⟩, ⟨4135, 4143, 1024, 44, 14, 1, false⟩,
   ⟨4143, 4151, 1024, 44, 14, 1, false⟩, ⟨4151, 4159, 1024, 44, 14, 1, false⟩,
   ⟨4159, 4167, 1024, 44, 14, 1, false⟩, ⟨4167, 4175, 1024, 44, 14, 1, false⟩,
   ⟨4175, 4183, 1024, 44, 14, 1, false⟩, ⟨4183, 4191, 1024, 44, 14, 1, false⟩,
   ⟨4191, 4199, 1024, 44, 14, 1, false⟩, ⟨4199, 4207, 1024, 44, 14, 1, false⟩,
   ⟨4207, 4215, 1024, 44, 14, 1, false⟩, ⟨4215, 4223, 1024, 44, 14, 1, false⟩,
   ⟨4223, 4231, 1024, 44, 14, 1, false⟩, ⟨4231, 4247, 1024, 44, 16, 1, false⟩,
   ⟨4247, 4263, 1024, 44, 16, 1, false⟩, ⟨4263, 4279, 1024, 44, 15, 1, false⟩,
   ⟨4279, 4295, 1024, 44, 15, 1, false⟩, ⟨4295, 4311, 1024, 44, 15, 1, false⟩,
   ⟨4311, 4327, 1024, 44, 15, 1, false⟩, ⟨4327, 4343, 1024, 44, 15, 1, false⟩,
   ⟨4343, 4359, 1024, 44, 15, 1, false⟩, ⟨4359, 4375, 1024, 44, 15, 1, false⟩,
   ⟨4375, 4391, 1024, 44, 14, 1, false⟩, ⟨4391, 4407, 1024, 44, 14, 1, false⟩,
   ⟨4407, 4423, 1024, 44, 14, 1, false⟩, ⟨4423, 4439, 1024, 44, 14, 1, false⟩,
   ⟨4439, 4455, 1024, 44, 14, 1, false⟩, ⟨4455, 4471, 1024, 44, 14, 1, false⟩,
   ⟨4471, 4487, 1024, 44, 14, 1, false⟩, ⟨4487, 4503, 1024, 44, 14, 1, false⟩,
   ⟨4503, 4519, 1024, 44, 14, 1, false⟩, ⟨4519, 4535, 1024, 44, 14, 1, false⟩,
   ⟨4535, 4551, 1024, 44, 14, 1, false⟩, ⟨4551, 4567, 1024, 44, 14, 1, false⟩]
private def m9t09_07_od2_g0_boxes_c1 : List OddFastBox :=
  [⟨4567, 4583, 1024, 44, 14, 1, false⟩, ⟨4583, 4599, 1024, 44, 14, 1, false⟩,
   ⟨4599, 4615, 1024, 44, 14, 1, false⟩, ⟨4615, 4631, 1024, 44, 14, 1, false⟩,
   ⟨4631, 4647, 1024, 44, 14, 1, false⟩, ⟨4647, 4663, 1024, 44, 14, 1, false⟩,
   ⟨4663, 4679, 1024, 44, 14, 1, false⟩, ⟨4679, 4695, 1024, 44, 14, 1, false⟩,
   ⟨4695, 4711, 1024, 44, 14, 1, false⟩, ⟨4711, 4727, 1024, 44, 14, 1, false⟩,
   ⟨4727, 4743, 1024, 44, 14, 1, false⟩, ⟨4743, 4759, 1024, 44, 13, 1, false⟩,
   ⟨4759, 4775, 1024, 44, 13, 1, false⟩, ⟨4775, 4791, 1024, 44, 13, 1, false⟩,
   ⟨4791, 4807, 1024, 44, 13, 1, false⟩, ⟨4807, 4823, 1024, 44, 13, 1, false⟩,
   ⟨4823, 4839, 1024, 44, 13, 1, false⟩, ⟨4839, 4855, 1024, 44, 13, 1, false⟩,
   ⟨4855, 4871, 1024, 44, 13, 1, false⟩, ⟨4871, 4887, 1024, 44, 13, 1, false⟩,
   ⟨4887, 4903, 1024, 44, 13, 1, false⟩, ⟨4903, 4919, 1024, 44, 13, 1, false⟩,
   ⟨4919, 4935, 1024, 44, 13, 1, false⟩, ⟨4935, 4951, 1024, 44, 13, 1, false⟩,
   ⟨4951, 4967, 1024, 44, 13, 1, false⟩, ⟨4967, 4983, 1024, 44, 13, 1, false⟩,
   ⟨4983, 4999, 1024, 44, 13, 1, false⟩, ⟨4999, 5015, 1024, 44, 13, 1, false⟩,
   ⟨5015, 5031, 1024, 44, 13, 1, false⟩, ⟨5031, 5047, 1024, 44, 13, 1, false⟩,
   ⟨5047, 5063, 1024, 44, 13, 1, false⟩, ⟨5063, 5079, 1024, 44, 13, 1, false⟩,
   ⟨5079, 5095, 1024, 44, 13, 1, false⟩, ⟨5095, 5111, 1024, 44, 13, 1, false⟩,
   ⟨5111, 5127, 1024, 44, 13, 1, false⟩, ⟨5127, 5143, 1024, 43, 13, 1, false⟩,
   ⟨5143, 5159, 1024, 43, 13, 1, false⟩, ⟨5159, 5175, 1024, 43, 13, 1, false⟩,
   ⟨5175, 5191, 1024, 43, 13, 1, false⟩, ⟨5191, 5207, 1024, 43, 13, 1, false⟩,
   ⟨5207, 5223, 1024, 43, 13, 1, false⟩, ⟨5223, 5239, 1024, 43, 13, 1, false⟩,
   ⟨5239, 5255, 1024, 43, 13, 1, false⟩, ⟨5255, 5271, 1024, 43, 13, 1, false⟩,
   ⟨5271, 5287, 1024, 43, 12, 1, false⟩, ⟨5287, 5303, 1024, 43, 12, 1, false⟩,
   ⟨5303, 5319, 1024, 43, 12, 1, false⟩, ⟨5319, 5335, 1024, 43, 12, 1, false⟩,
   ⟨5335, 5351, 1024, 43, 12, 1, false⟩, ⟨5351, 5367, 1024, 43, 12, 1, false⟩,
   ⟨5367, 5391, 1024, 43, 13, 1, false⟩]
private def m9t09_07_od2_g0_boxes : List OddFastBox :=
  m9t09_07_od2_g0_boxes_c0 ++ m9t09_07_od2_g0_boxes_c1
private theorem m9t09_07_od2_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t09_07_pPos m9t09_07_pNeg m9t09_07_pPosCol m9t09_07_pNegCol
      1032 1034 2803 2804 2000 2 48 1 5391 1024
      4567 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t09_07_pPos m9t09_07_pNeg m9t09_07_pPosCol m9t09_07_pNegCol
      1032 1034 2803 2804 2000 2 48 1 5391 1024
      3871 1024 (m9t09_07_od2_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_59 <|
  hr
private theorem m9t09_07_od2_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t09_07_pPos m9t09_07_pNeg m9t09_07_pPosCol m9t09_07_pNegCol
      1032 1034 2803 2804 2000 2 48 1 5391 1024
      4567 1024 m9t09_07_od2_g0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_83 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_84 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_85 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_86 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_87 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_88 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_89 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_90 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_91 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_92 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_93 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_94 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_95 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_96 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_97 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_98 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_99 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_100 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_101 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_102 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_103 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_104 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_105 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_106 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_107 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_108 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_109 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od2_g0_110 <|
  checkOddSegFast_nil (by decide)
private theorem m9t09_07_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t09_07_pPos m9t09_07_pNeg m9t09_07_pPosCol m9t09_07_pNegCol
      1032 1034 2803 2804 2000 2 48 1 5391 1024
      3871 1024 m9t09_07_od2_g0_boxes = true :=
  m9t09_07_od2_g0_ok_s0 <|
  m9t09_07_od2_g0_ok_last

private theorem m9t09_07_od2_g0 :
    OnRect 1032 1034 2803 2804 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t09_07_alpha 48 1 2
        3871 1024 5391 1024) :=
  m9t09_07_gOddSeg 2 3871 1024 (by decide) 5391 1024 (by decide)
    m9t09_07_od2_g0_boxes rfl m9t09_07_od2_g0_ok

private theorem m9t09_07_od3_g0_0 :
    m9t09_07_odBoxOk 3
      ⟨256, 257, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private def m9t09_07_od3_g0_boxes : List OddFastBox :=
  [⟨256, 257, 64, 44, 15, 1, true⟩]
private theorem m9t09_07_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t09_07_pPos m9t09_07_pNeg m9t09_07_pPosCol m9t09_07_pNegCol
      1032 1034 2803 2804 2000 3 48 1 257 64 256 64 m9t09_07_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od3_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m9t09_07_od3_g0 :
    OnRect 1032 1034 2803 2804 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t09_07_alpha 48 1 3
        256 64 257 64) :=
  m9t09_07_gOddSeg 3 256 64 (by decide) 257 64 (by decide)
    m9t09_07_od3_g0_boxes rfl m9t09_07_od3_g0_ok

private theorem m9t09_07_od3_g1_0 :
    m9t09_07_odBoxOk 3
      ⟨4724, 4731, 1024, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od3_g1_1 :
    m9t09_07_odBoxOk 3
      ⟨4731, 4738, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od3_g1_2 :
    m9t09_07_odBoxOk 3
      ⟨4738, 4745, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od3_g1_3 :
    m9t09_07_odBoxOk 3
      ⟨4745, 4752, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od3_g1_4 :
    m9t09_07_odBoxOk 3
      ⟨4752, 4759, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od3_g1_5 :
    m9t09_07_odBoxOk 3
      ⟨4759, 4766, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od3_g1_6 :
    m9t09_07_odBoxOk 3
      ⟨4766, 4773, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od3_g1_7 :
    m9t09_07_odBoxOk 3
      ⟨4773, 4780, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od3_g1_8 :
    m9t09_07_odBoxOk 3
      ⟨4780, 4787, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od3_g1_9 :
    m9t09_07_odBoxOk 3
      ⟨4787, 4794, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od3_g1_10 :
    m9t09_07_odBoxOk 3
      ⟨4794, 4801, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od3_g1_11 :
    m9t09_07_odBoxOk 3
      ⟨4801, 4808, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od3_g1_12 :
    m9t09_07_odBoxOk 3
      ⟨4808, 4815, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od3_g1_13 :
    m9t09_07_odBoxOk 3
      ⟨4815, 4829, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od3_g1_14 :
    m9t09_07_odBoxOk 3
      ⟨4829, 4836, 1024, 50, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t09_07_od3_g1_boxes : List OddFastBox :=
  [⟨4724, 4731, 1024, 50, 13, 1, false⟩, ⟨4731, 4738, 1024, 50, 14, 1, false⟩,
   ⟨4738, 4745, 1024, 50, 14, 1, false⟩, ⟨4745, 4752, 1024, 50, 15, 1, false⟩,
   ⟨4752, 4759, 1024, 50, 15, 1, false⟩, ⟨4759, 4766, 1024, 50, 16, 1, false⟩,
   ⟨4766, 4773, 1024, 50, 18, 1, false⟩, ⟨4773, 4780, 1024, 50, 18, 1, false⟩,
   ⟨4780, 4787, 1024, 50, 17, 1, false⟩, ⟨4787, 4794, 1024, 50, 15, 1, false⟩,
   ⟨4794, 4801, 1024, 50, 15, 1, false⟩, ⟨4801, 4808, 1024, 50, 14, 1, false⟩,
   ⟨4808, 4815, 1024, 50, 14, 1, false⟩, ⟨4815, 4829, 1024, 44, 15, 1, false⟩,
   ⟨4829, 4836, 1024, 50, 13, 1, false⟩]
private theorem m9t09_07_od3_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t09_07_pPos m9t09_07_pNeg m9t09_07_pPosCol m9t09_07_pNegCol
      1032 1034 2803 2804 2000 3 48 1 4836 1024 4724 1024 m9t09_07_od3_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od3_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od3_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od3_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od3_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od3_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od3_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od3_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od3_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od3_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od3_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od3_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od3_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od3_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od3_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od3_g1_14 <|
  checkOddSegFast_nil (by decide)

private theorem m9t09_07_od3_g1 :
    OnRect 1032 1034 2803 2804 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t09_07_alpha 48 1 3
        4724 1024 4836 1024) :=
  m9t09_07_gOddSeg 3 4724 1024 (by decide) 4836 1024 (by decide)
    m9t09_07_od3_g1_boxes rfl m9t09_07_od3_g1_ok

private theorem m9t09_07_od4_g0_0 :
    m9t09_07_odBoxOk 4
      ⟨6195, 6207, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od4_g0_1 :
    m9t09_07_odBoxOk 4
      ⟨6207, 6219, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od4_g0_2 :
    m9t09_07_odBoxOk 4
      ⟨6219, 6231, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od4_g0_3 :
    m9t09_07_odBoxOk 4
      ⟨6231, 6243, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od4_g0_4 :
    m9t09_07_odBoxOk 4
      ⟨6243, 6255, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od4_g0_5 :
    m9t09_07_odBoxOk 4
      ⟨6255, 6267, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od4_g0_6 :
    m9t09_07_odBoxOk 4
      ⟨6267, 6279, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od4_g0_7 :
    m9t09_07_odBoxOk 4
      ⟨6279, 6291, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t09_07_od4_g0_boxes : List OddFastBox :=
  [⟨6195, 6207, 1024, 42, 13, 1, false⟩, ⟨6207, 6219, 1024, 42, 13, 1, false⟩,
   ⟨6219, 6231, 1024, 42, 14, 1, false⟩, ⟨6231, 6243, 1024, 42, 14, 1, false⟩,
   ⟨6243, 6255, 1024, 42, 14, 1, false⟩, ⟨6255, 6267, 1024, 42, 13, 1, false⟩,
   ⟨6267, 6279, 1024, 42, 13, 1, false⟩, ⟨6279, 6291, 1024, 42, 13, 1, false⟩]
private theorem m9t09_07_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t09_07_pPos m9t09_07_pNeg m9t09_07_pPosCol m9t09_07_pNegCol
      1032 1034 2803 2804 2000 4 48 1 6291 1024 6195 1024 m9t09_07_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od4_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t09_07_od4_g0 :
    OnRect 1032 1034 2803 2804 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t09_07_alpha 48 1 4
        6195 1024 6291 1024) :=
  m9t09_07_gOddSeg 4 6195 1024 (by decide) 6291 1024 (by decide)
    m9t09_07_od4_g0_boxes rfl m9t09_07_od4_g0_ok

private theorem m9t09_07_od5_g0_0 :
    m9t09_07_odBoxOk 5
      ⟨13242, 13259, 2048, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g0_1 :
    m9t09_07_odBoxOk 5
      ⟨13259, 13276, 2048, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g0_2 :
    m9t09_07_odBoxOk 5
      ⟨13276, 13293, 2048, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g0_3 :
    m9t09_07_odBoxOk 5
      ⟨13293, 13310, 2048, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g0_4 :
    m9t09_07_odBoxOk 5
      ⟨13310, 13327, 2048, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g0_5 :
    m9t09_07_odBoxOk 5
      ⟨13327, 13344, 2048, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g0_6 :
    m9t09_07_odBoxOk 5
      ⟨13344, 13361, 2048, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g0_7 :
    m9t09_07_odBoxOk 5
      ⟨13361, 13378, 2048, 42, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g0_8 :
    m9t09_07_odBoxOk 5
      ⟨26756, 26773, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g0_9 :
    m9t09_07_odBoxOk 5
      ⟨26773, 26790, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g0_10 :
    m9t09_07_odBoxOk 5
      ⟨26790, 26807, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g0_11 :
    m9t09_07_odBoxOk 5
      ⟨26807, 26824, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g0_12 :
    m9t09_07_odBoxOk 5
      ⟨26824, 26841, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g0_13 :
    m9t09_07_odBoxOk 5
      ⟨26841, 26858, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g0_14 :
    m9t09_07_odBoxOk 5
      ⟨26858, 26875, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g0_15 :
    m9t09_07_odBoxOk 5
      ⟨26875, 26892, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g0_16 :
    m9t09_07_odBoxOk 5
      ⟨26892, 26909, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g0_17 :
    m9t09_07_odBoxOk 5
      ⟨26909, 26943, 4096, 42, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g0_18 :
    m9t09_07_odBoxOk 5
      ⟨26943, 26977, 4096, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g0_19 :
    m9t09_07_odBoxOk 5
      ⟨26977, 27011, 4096, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g0_20 :
    m9t09_07_odBoxOk 5
      ⟨27011, 27045, 4096, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g0_21 :
    m9t09_07_odBoxOk 5
      ⟨27045, 27079, 4096, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g0_22 :
    m9t09_07_odBoxOk 5
      ⟨27079, 27113, 4096, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g0_23 :
    m9t09_07_odBoxOk 5
      ⟨27113, 27147, 4096, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g0_24 :
    m9t09_07_odBoxOk 5
      ⟨27147, 27181, 4096, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g0_25 :
    m9t09_07_odBoxOk 5
      ⟨27181, 27215, 4096, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g0_26 :
    m9t09_07_odBoxOk 5
      ⟨27215, 27249, 4096, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g0_27 :
    m9t09_07_odBoxOk 5
      ⟨27249, 27283, 4096, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g0_28 :
    m9t09_07_odBoxOk 5
      ⟨27283, 27317, 4096, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g0_29 :
    m9t09_07_odBoxOk 5
      ⟨27317, 27351, 4096, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g0_30 :
    m9t09_07_odBoxOk 5
      ⟨27351, 27385, 4096, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g0_31 :
    m9t09_07_odBoxOk 5
      ⟨27385, 27419, 4096, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g0_32 :
    m9t09_07_odBoxOk 5
      ⟨27419, 27453, 4096, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g0_33 :
    m9t09_07_odBoxOk 5
      ⟨27453, 27487, 4096, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g0_34 :
    m9t09_07_odBoxOk 5
      ⟨27487, 27521, 4096, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g0_35 :
    m9t09_07_odBoxOk 5
      ⟨27521, 27572, 4096, 42, 14, 1, false⟩ = true := by
  decide +kernel
private def m9t09_07_od5_g0_boxes : List OddFastBox :=
  [⟨13242, 13259, 2048, 42, 13, 1, true⟩, ⟨13259, 13276, 2048, 42, 13, 1, true⟩,
   ⟨13276, 13293, 2048, 42, 13, 1, true⟩, ⟨13293, 13310, 2048, 42, 14, 1, true⟩,
   ⟨13310, 13327, 2048, 42, 14, 1, true⟩, ⟨13327, 13344, 2048, 42, 15, 1, false⟩,
   ⟨13344, 13361, 2048, 42, 16, 1, false⟩, ⟨13361, 13378, 2048, 42, 17, 1, false⟩,
   ⟨26756, 26773, 4096, 48, 14, 1, false⟩, ⟨26773, 26790, 4096, 48, 14, 1, false⟩,
   ⟨26790, 26807, 4096, 48, 14, 1, false⟩, ⟨26807, 26824, 4096, 48, 14, 1, false⟩,
   ⟨26824, 26841, 4096, 48, 14, 1, false⟩, ⟨26841, 26858, 4096, 48, 14, 1, false⟩,
   ⟨26858, 26875, 4096, 48, 14, 1, false⟩, ⟨26875, 26892, 4096, 48, 14, 1, false⟩,
   ⟨26892, 26909, 4096, 48, 14, 1, false⟩, ⟨26909, 26943, 4096, 42, 18, 1, false⟩,
   ⟨26943, 26977, 4096, 42, 16, 1, false⟩, ⟨26977, 27011, 4096, 42, 16, 1, false⟩,
   ⟨27011, 27045, 4096, 42, 15, 1, false⟩, ⟨27045, 27079, 4096, 42, 15, 1, false⟩,
   ⟨27079, 27113, 4096, 42, 14, 1, false⟩, ⟨27113, 27147, 4096, 42, 14, 1, false⟩,
   ⟨27147, 27181, 4096, 42, 14, 1, false⟩, ⟨27181, 27215, 4096, 42, 14, 1, false⟩,
   ⟨27215, 27249, 4096, 42, 14, 1, false⟩, ⟨27249, 27283, 4096, 42, 14, 1, false⟩,
   ⟨27283, 27317, 4096, 42, 14, 1, false⟩, ⟨27317, 27351, 4096, 42, 14, 1, false⟩,
   ⟨27351, 27385, 4096, 42, 13, 1, false⟩, ⟨27385, 27419, 4096, 42, 13, 1, false⟩,
   ⟨27419, 27453, 4096, 42, 13, 1, false⟩, ⟨27453, 27487, 4096, 42, 13, 1, false⟩,
   ⟨27487, 27521, 4096, 42, 13, 1, false⟩, ⟨27521, 27572, 4096, 42, 14, 1, false⟩]
private theorem m9t09_07_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t09_07_pPos m9t09_07_pNeg m9t09_07_pPosCol m9t09_07_pNegCol
      1032 1034 2803 2804 2000 5 48 1 27572 4096 13242 2048 m9t09_07_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g0_35 <|
  checkOddSegFast_nil (by decide)

private theorem m9t09_07_od5_g0 :
    OnRect 1032 1034 2803 2804 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t09_07_alpha 48 1 5
        13242 2048 27572 4096) :=
  m9t09_07_gOddSeg 5 13242 2048 (by decide) 27572 4096 (by decide)
    m9t09_07_od5_g0_boxes rfl m9t09_07_od5_g0_ok

private theorem m9t09_07_od5_g1_0 :
    m9t09_07_odBoxOk 5
      ⟨14026, 14041, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g1_1 :
    m9t09_07_odBoxOk 5
      ⟨14041, 14056, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g1_2 :
    m9t09_07_odBoxOk 5
      ⟨14056, 14071, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g1_3 :
    m9t09_07_odBoxOk 5
      ⟨14071, 14086, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g1_4 :
    m9t09_07_odBoxOk 5
      ⟨14086, 14101, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g1_5 :
    m9t09_07_odBoxOk 5
      ⟨14101, 14116, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g1_6 :
    m9t09_07_odBoxOk 5
      ⟨14116, 14131, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g1_7 :
    m9t09_07_odBoxOk 5
      ⟨14131, 14146, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g1_8 :
    m9t09_07_odBoxOk 5
      ⟨14146, 14161, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g1_9 :
    m9t09_07_odBoxOk 5
      ⟨14161, 14176, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g1_10 :
    m9t09_07_odBoxOk 5
      ⟨14176, 14191, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g1_11 :
    m9t09_07_odBoxOk 5
      ⟨14191, 14206, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g1_12 :
    m9t09_07_odBoxOk 5
      ⟨14206, 14221, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g1_13 :
    m9t09_07_odBoxOk 5
      ⟨14221, 14236, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g1_14 :
    m9t09_07_odBoxOk 5
      ⟨14236, 14251, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g1_15 :
    m9t09_07_odBoxOk 5
      ⟨14251, 14266, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g1_16 :
    m9t09_07_odBoxOk 5
      ⟨14266, 14281, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g1_17 :
    m9t09_07_odBoxOk 5
      ⟨14281, 14296, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g1_18 :
    m9t09_07_odBoxOk 5
      ⟨14296, 14311, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g1_19 :
    m9t09_07_odBoxOk 5
      ⟨14311, 14326, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g1_20 :
    m9t09_07_odBoxOk 5
      ⟨14326, 14341, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g1_21 :
    m9t09_07_odBoxOk 5
      ⟨14341, 14356, 2048, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g1_22 :
    m9t09_07_odBoxOk 5
      ⟨14356, 14371, 2048, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g1_23 :
    m9t09_07_odBoxOk 5
      ⟨14371, 14386, 2048, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g1_24 :
    m9t09_07_odBoxOk 5
      ⟨14386, 14401, 2048, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g1_25 :
    m9t09_07_odBoxOk 5
      ⟨14401, 14416, 2048, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g1_26 :
    m9t09_07_odBoxOk 5
      ⟨14416, 14431, 2048, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g1_27 :
    m9t09_07_odBoxOk 5
      ⟨14431, 14446, 2048, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g1_28 :
    m9t09_07_odBoxOk 5
      ⟨14446, 14461, 2048, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g1_29 :
    m9t09_07_odBoxOk 5
      ⟨14461, 14476, 2048, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g1_30 :
    m9t09_07_odBoxOk 5
      ⟨14476, 14491, 2048, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od5_g1_31 :
    m9t09_07_odBoxOk 5
      ⟨14491, 14506, 2048, 47, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t09_07_od5_g1_boxes : List OddFastBox :=
  [⟨14026, 14041, 2048, 48, 13, 1, false⟩, ⟨14041, 14056, 2048, 48, 13, 1, false⟩,
   ⟨14056, 14071, 2048, 48, 13, 1, false⟩, ⟨14071, 14086, 2048, 48, 13, 1, false⟩,
   ⟨14086, 14101, 2048, 48, 13, 1, false⟩, ⟨14101, 14116, 2048, 48, 13, 1, false⟩,
   ⟨14116, 14131, 2048, 48, 13, 1, false⟩, ⟨14131, 14146, 2048, 48, 13, 1, false⟩,
   ⟨14146, 14161, 2048, 48, 13, 1, false⟩, ⟨14161, 14176, 2048, 48, 13, 1, false⟩,
   ⟨14176, 14191, 2048, 48, 13, 1, false⟩, ⟨14191, 14206, 2048, 48, 13, 1, false⟩,
   ⟨14206, 14221, 2048, 48, 13, 1, false⟩, ⟨14221, 14236, 2048, 48, 13, 1, false⟩,
   ⟨14236, 14251, 2048, 48, 13, 1, false⟩, ⟨14251, 14266, 2048, 48, 13, 1, false⟩,
   ⟨14266, 14281, 2048, 48, 13, 1, false⟩, ⟨14281, 14296, 2048, 48, 13, 1, false⟩,
   ⟨14296, 14311, 2048, 48, 13, 1, false⟩, ⟨14311, 14326, 2048, 48, 13, 1, false⟩,
   ⟨14326, 14341, 2048, 48, 13, 1, false⟩, ⟨14341, 14356, 2048, 47, 13, 1, false⟩,
   ⟨14356, 14371, 2048, 47, 13, 1, false⟩, ⟨14371, 14386, 2048, 47, 13, 1, false⟩,
   ⟨14386, 14401, 2048, 47, 13, 1, false⟩, ⟨14401, 14416, 2048, 47, 13, 1, false⟩,
   ⟨14416, 14431, 2048, 47, 13, 1, false⟩, ⟨14431, 14446, 2048, 47, 13, 1, false⟩,
   ⟨14446, 14461, 2048, 47, 13, 1, false⟩, ⟨14461, 14476, 2048, 47, 13, 1, false⟩,
   ⟨14476, 14491, 2048, 47, 13, 1, false⟩, ⟨14491, 14506, 2048, 47, 12, 1, false⟩]
private theorem m9t09_07_od5_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t09_07_pPos m9t09_07_pNeg m9t09_07_pPosCol m9t09_07_pNegCol
      1032 1034 2803 2804 2000 5 48 1 14506 2048 14026 2048 m9t09_07_od5_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g1_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g1_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g1_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g1_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od5_g1_31 <|
  checkOddSegFast_nil (by decide)

private theorem m9t09_07_od5_g1 :
    OnRect 1032 1034 2803 2804 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t09_07_alpha 48 1 5
        14026 2048 14506 2048) :=
  m9t09_07_gOddSeg 5 14026 2048 (by decide) 14506 2048 (by decide)
    m9t09_07_od5_g1_boxes rfl m9t09_07_od5_g1_ok

private theorem m9t09_07_od6_g0_0 :
    m9t09_07_odBoxOk 6
      ⟨4093, 4097, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od6_g0_1 :
    m9t09_07_odBoxOk 6
      ⟨4097, 4101, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od6_g0_2 :
    m9t09_07_odBoxOk 6
      ⟨4101, 4105, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od6_g0_3 :
    m9t09_07_odBoxOk 6
      ⟨4105, 4109, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od6_g0_4 :
    m9t09_07_odBoxOk 6
      ⟨4109, 4113, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od6_g0_5 :
    m9t09_07_odBoxOk 6
      ⟨4113, 4117, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od6_g0_6 :
    m9t09_07_odBoxOk 6
      ⟨4117, 4121, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_07_od6_g0_7 :
    m9t09_07_odBoxOk 6
      ⟨4121, 4125, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t09_07_od6_g0_boxes : List OddFastBox :=
  [⟨4093, 4097, 512, 41, 12, 1, false⟩, ⟨4097, 4101, 512, 40, 12, 1, false⟩,
   ⟨4101, 4105, 512, 40, 12, 1, false⟩, ⟨4105, 4109, 512, 40, 12, 1, false⟩,
   ⟨4109, 4113, 512, 40, 12, 1, false⟩, ⟨4113, 4117, 512, 40, 12, 1, false⟩,
   ⟨4117, 4121, 512, 40, 12, 1, false⟩, ⟨4121, 4125, 512, 40, 12, 1, false⟩]
private theorem m9t09_07_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t09_07_pPos m9t09_07_pNeg m9t09_07_pPosCol m9t09_07_pNegCol
      1032 1034 2803 2804 2000 6 48 1 4125 512 4093 512 m9t09_07_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od6_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_07_od6_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t09_07_od6_g0 :
    OnRect 1032 1034 2803 2804 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t09_07_alpha 48 1 6
        4093 512 4125 512) :=
  m9t09_07_gOddSeg 6 4093 512 (by decide) 4125 512 (by decide)
    m9t09_07_od6_g0_boxes rfl m9t09_07_od6_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
