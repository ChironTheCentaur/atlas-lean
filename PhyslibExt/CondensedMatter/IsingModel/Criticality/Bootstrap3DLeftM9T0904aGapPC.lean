/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904aCore

/-!
# Tile-level gap boxes for `m9t09_04a` (windows the parent `pcp016` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m9t09_04a_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m9t09_04a_m11 m9t09_04a_m12 m9t09_04a_m22
      m9t09_04a_m11Col m9t09_04a_m12Col m9t09_04a_m22Col
      m9t09_04a_hsI m9t09_04a_hσI m9t09_04a_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1032 1033 2800 2801 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t09_04a_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t09_04a_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m9t09_04a_m11 m9t09_04a_m12 m9t09_04a_m22
    m9t09_04a_m11Col m9t09_04a_m12Col m9t09_04a_m22Col
    (by decide) (by decide) (by decide) m9t09_04a_mat_ok
    m9t09_04a_m11Col_ok m9t09_04a_m12Col_ok m9t09_04a_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m9t09_04a_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m9t09_04a_pPos m9t09_04a_pNeg
      m9t09_04a_pPosCol m9t09_04a_pNegCol
      1032 1033 2800 2801 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1032 1033 2800 2801 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t09_04a_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m9t09_04a_δ0I.Mem s35_scale
      (((2800 + 2801 - (1032 + 1033) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m9t09_04a_hδI.Mem s35_scale
      (((2801 - 2800 + (1033 - 1032) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t09_04a_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t09_04a_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m9t09_04a_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m9t09_04a_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t09_04a_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m9t09_04a_psi_ok
    m9t09_04a_pPosCol_ok m9t09_04a_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m9t09_04a_ev2_g0_0 :
    m9t09_04a_evBoxOk 2
      ⟨384, 385, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t09_04a_ev2_g0_1 :
    m9t09_04a_evBoxOk 2
      ⟨385, 386, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private def m9t09_04a_ev2_g0_boxes : List EvenFastBox :=
  [⟨384, 385, 128, 23, 7, 1⟩, ⟨385, 386, 128, 23, 6, 1⟩]
private theorem m9t09_04a_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9t09_04a_m11 m9t09_04a_m12 m9t09_04a_m22
      m9t09_04a_m11Col m9t09_04a_m12Col m9t09_04a_m22Col
      m9t09_04a_hsI m9t09_04a_hσI m9t09_04a_heI
      2 48 1 386 128 384 128 m9t09_04a_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9t09_04a_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9t09_04a_ev2_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem m9t09_04a_ev2_g0 :
    OnRect 1032 1033 2800 2801 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t09_04a_alpha 48 1 2
        384 128 386 128) :=
  m9t09_04a_gEvenSeg 2 384 128 (by decide) 386 128 (by decide)
    m9t09_04a_ev2_g0_boxes rfl m9t09_04a_ev2_g0_ok

private theorem m9t09_04a_od1_g0_0 :
    m9t09_04a_odBoxOk 1
      ⟨3365, 3379, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od1_g0_1 :
    m9t09_04a_odBoxOk 1
      ⟨3379, 3393, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od1_g0_2 :
    m9t09_04a_odBoxOk 1
      ⟨3393, 3407, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od1_g0_3 :
    m9t09_04a_odBoxOk 1
      ⟨3407, 3421, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od1_g0_4 :
    m9t09_04a_odBoxOk 1
      ⟨3421, 3435, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od1_g0_5 :
    m9t09_04a_odBoxOk 1
      ⟨3435, 3449, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od1_g0_6 :
    m9t09_04a_odBoxOk 1
      ⟨3449, 3463, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od1_g0_7 :
    m9t09_04a_odBoxOk 1
      ⟨3463, 3477, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t09_04a_od1_g0_boxes : List OddFastBox :=
  [⟨3365, 3379, 1024, 45, 13, 1, false⟩, ⟨3379, 3393, 1024, 45, 13, 1, false⟩,
   ⟨3393, 3407, 1024, 45, 13, 1, false⟩, ⟨3407, 3421, 1024, 45, 13, 1, false⟩,
   ⟨3421, 3435, 1024, 45, 13, 1, false⟩, ⟨3435, 3449, 1024, 45, 13, 1, false⟩,
   ⟨3449, 3463, 1024, 45, 13, 1, false⟩, ⟨3463, 3477, 1024, 45, 13, 1, false⟩]
private theorem m9t09_04a_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t09_04a_pPos m9t09_04a_pNeg m9t09_04a_pPosCol m9t09_04a_pNegCol
      1032 1033 2800 2801 2000 1 48 1 3477 1024 3365 1024 m9t09_04a_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od1_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od1_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od1_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od1_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od1_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od1_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od1_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t09_04a_od1_g0 :
    OnRect 1032 1033 2800 2801 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t09_04a_alpha 48 1 1
        3365 1024 3477 1024) :=
  m9t09_04a_gOddSeg 1 3365 1024 (by decide) 3477 1024 (by decide)
    m9t09_04a_od1_g0_boxes rfl m9t09_04a_od1_g0_ok

private theorem m9t09_04a_od2_g0_0 :
    m9t09_04a_odBoxOk 2
      ⟨3871, 3887, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_1 :
    m9t09_04a_odBoxOk 2
      ⟨3887, 3903, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_2 :
    m9t09_04a_odBoxOk 2
      ⟨3903, 3919, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_3 :
    m9t09_04a_odBoxOk 2
      ⟨3919, 3935, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_4 :
    m9t09_04a_odBoxOk 2
      ⟨3935, 3951, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_5 :
    m9t09_04a_odBoxOk 2
      ⟨3951, 3967, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_6 :
    m9t09_04a_odBoxOk 2
      ⟨3967, 3983, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_7 :
    m9t09_04a_odBoxOk 2
      ⟨3983, 3999, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_8 :
    m9t09_04a_odBoxOk 2
      ⟨3999, 4015, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_9 :
    m9t09_04a_odBoxOk 2
      ⟨4015, 4031, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_10 :
    m9t09_04a_odBoxOk 2
      ⟨4031, 4047, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_11 :
    m9t09_04a_odBoxOk 2
      ⟨4047, 4063, 1024, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_12 :
    m9t09_04a_odBoxOk 2
      ⟨4063, 4079, 1024, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_13 :
    m9t09_04a_odBoxOk 2
      ⟨4079, 4087, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_14 :
    m9t09_04a_odBoxOk 2
      ⟨4087, 4095, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_15 :
    m9t09_04a_odBoxOk 2
      ⟨4095, 4103, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_16 :
    m9t09_04a_odBoxOk 2
      ⟨4103, 4111, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_17 :
    m9t09_04a_odBoxOk 2
      ⟨4111, 4119, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_18 :
    m9t09_04a_odBoxOk 2
      ⟨4119, 4127, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_19 :
    m9t09_04a_odBoxOk 2
      ⟨4127, 4135, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_20 :
    m9t09_04a_odBoxOk 2
      ⟨4135, 4143, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_21 :
    m9t09_04a_odBoxOk 2
      ⟨4143, 4151, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_22 :
    m9t09_04a_odBoxOk 2
      ⟨4151, 4159, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_23 :
    m9t09_04a_odBoxOk 2
      ⟨4159, 4167, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_24 :
    m9t09_04a_odBoxOk 2
      ⟨4167, 4175, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_25 :
    m9t09_04a_odBoxOk 2
      ⟨4175, 4183, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_26 :
    m9t09_04a_odBoxOk 2
      ⟨4183, 4191, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_27 :
    m9t09_04a_odBoxOk 2
      ⟨4191, 4199, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_28 :
    m9t09_04a_odBoxOk 2
      ⟨4199, 4207, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_29 :
    m9t09_04a_odBoxOk 2
      ⟨4207, 4215, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_30 :
    m9t09_04a_odBoxOk 2
      ⟨4215, 4223, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_31 :
    m9t09_04a_odBoxOk 2
      ⟨4223, 4231, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_32 :
    m9t09_04a_odBoxOk 2
      ⟨4231, 4239, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_33 :
    m9t09_04a_odBoxOk 2
      ⟨4239, 4247, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_34 :
    m9t09_04a_odBoxOk 2
      ⟨4247, 4263, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_35 :
    m9t09_04a_odBoxOk 2
      ⟨4263, 4279, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_36 :
    m9t09_04a_odBoxOk 2
      ⟨4279, 4295, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_37 :
    m9t09_04a_odBoxOk 2
      ⟨4295, 4311, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_38 :
    m9t09_04a_odBoxOk 2
      ⟨4311, 4327, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_39 :
    m9t09_04a_odBoxOk 2
      ⟨4327, 4343, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_40 :
    m9t09_04a_odBoxOk 2
      ⟨4343, 4359, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_41 :
    m9t09_04a_odBoxOk 2
      ⟨4359, 4375, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_42 :
    m9t09_04a_odBoxOk 2
      ⟨4375, 4391, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_43 :
    m9t09_04a_odBoxOk 2
      ⟨4391, 4407, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_44 :
    m9t09_04a_odBoxOk 2
      ⟨4407, 4423, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_45 :
    m9t09_04a_odBoxOk 2
      ⟨4423, 4439, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_46 :
    m9t09_04a_odBoxOk 2
      ⟨4439, 4455, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_47 :
    m9t09_04a_odBoxOk 2
      ⟨4455, 4471, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_48 :
    m9t09_04a_odBoxOk 2
      ⟨4471, 4487, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_49 :
    m9t09_04a_odBoxOk 2
      ⟨4487, 4503, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_50 :
    m9t09_04a_odBoxOk 2
      ⟨4503, 4519, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_51 :
    m9t09_04a_odBoxOk 2
      ⟨4519, 4535, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_52 :
    m9t09_04a_odBoxOk 2
      ⟨4535, 4551, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_53 :
    m9t09_04a_odBoxOk 2
      ⟨4551, 4567, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_54 :
    m9t09_04a_odBoxOk 2
      ⟨4567, 4583, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_55 :
    m9t09_04a_odBoxOk 2
      ⟨4583, 4599, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_56 :
    m9t09_04a_odBoxOk 2
      ⟨4599, 4615, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_57 :
    m9t09_04a_odBoxOk 2
      ⟨4615, 4631, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_58 :
    m9t09_04a_odBoxOk 2
      ⟨4631, 4647, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_59 :
    m9t09_04a_odBoxOk 2
      ⟨4647, 4663, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_60 :
    m9t09_04a_odBoxOk 2
      ⟨4663, 4679, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_61 :
    m9t09_04a_odBoxOk 2
      ⟨4679, 4695, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_62 :
    m9t09_04a_odBoxOk 2
      ⟨4695, 4711, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_63 :
    m9t09_04a_odBoxOk 2
      ⟨4711, 4727, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_64 :
    m9t09_04a_odBoxOk 2
      ⟨4727, 4743, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_65 :
    m9t09_04a_odBoxOk 2
      ⟨4743, 4759, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_66 :
    m9t09_04a_odBoxOk 2
      ⟨4759, 4775, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_67 :
    m9t09_04a_odBoxOk 2
      ⟨4775, 4791, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_68 :
    m9t09_04a_odBoxOk 2
      ⟨4791, 4807, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_69 :
    m9t09_04a_odBoxOk 2
      ⟨4807, 4823, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_70 :
    m9t09_04a_odBoxOk 2
      ⟨4823, 4839, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_71 :
    m9t09_04a_odBoxOk 2
      ⟨4839, 4855, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_72 :
    m9t09_04a_odBoxOk 2
      ⟨4855, 4871, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_73 :
    m9t09_04a_odBoxOk 2
      ⟨4871, 4887, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_74 :
    m9t09_04a_odBoxOk 2
      ⟨4887, 4903, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_75 :
    m9t09_04a_odBoxOk 2
      ⟨4903, 4919, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_76 :
    m9t09_04a_odBoxOk 2
      ⟨4919, 4935, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_77 :
    m9t09_04a_odBoxOk 2
      ⟨4935, 4951, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_78 :
    m9t09_04a_odBoxOk 2
      ⟨4951, 4967, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_79 :
    m9t09_04a_odBoxOk 2
      ⟨4967, 4983, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_80 :
    m9t09_04a_odBoxOk 2
      ⟨4983, 4999, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_81 :
    m9t09_04a_odBoxOk 2
      ⟨4999, 5015, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_82 :
    m9t09_04a_odBoxOk 2
      ⟨5015, 5031, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_83 :
    m9t09_04a_odBoxOk 2
      ⟨5031, 5047, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_84 :
    m9t09_04a_odBoxOk 2
      ⟨5047, 5063, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_85 :
    m9t09_04a_odBoxOk 2
      ⟨5063, 5079, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_86 :
    m9t09_04a_odBoxOk 2
      ⟨5079, 5095, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_87 :
    m9t09_04a_odBoxOk 2
      ⟨5095, 5111, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_88 :
    m9t09_04a_odBoxOk 2
      ⟨5111, 5127, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_89 :
    m9t09_04a_odBoxOk 2
      ⟨5127, 5143, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_90 :
    m9t09_04a_odBoxOk 2
      ⟨5143, 5159, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_91 :
    m9t09_04a_odBoxOk 2
      ⟨5159, 5175, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_92 :
    m9t09_04a_odBoxOk 2
      ⟨5175, 5191, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_93 :
    m9t09_04a_odBoxOk 2
      ⟨5191, 5207, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_94 :
    m9t09_04a_odBoxOk 2
      ⟨5207, 5223, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_95 :
    m9t09_04a_odBoxOk 2
      ⟨5223, 5239, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_96 :
    m9t09_04a_odBoxOk 2
      ⟨5239, 5255, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_97 :
    m9t09_04a_odBoxOk 2
      ⟨5255, 5271, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_98 :
    m9t09_04a_odBoxOk 2
      ⟨5271, 5287, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_99 :
    m9t09_04a_odBoxOk 2
      ⟨5287, 5303, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_100 :
    m9t09_04a_odBoxOk 2
      ⟨5303, 5319, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_101 :
    m9t09_04a_odBoxOk 2
      ⟨5319, 5335, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_102 :
    m9t09_04a_odBoxOk 2
      ⟨5335, 5351, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_103 :
    m9t09_04a_odBoxOk 2
      ⟨5351, 5367, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od2_g0_104 :
    m9t09_04a_odBoxOk 2
      ⟨5367, 5391, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private def m9t09_04a_od2_g0_boxes_c0 : List OddFastBox :=
  [⟨3871, 3887, 1024, 45, 14, 1, false⟩, ⟨3887, 3903, 1024, 45, 14, 1, false⟩,
   ⟨3903, 3919, 1024, 45, 14, 1, false⟩, ⟨3919, 3935, 1024, 45, 14, 1, false⟩,
   ⟨3935, 3951, 1024, 45, 14, 1, false⟩, ⟨3951, 3967, 1024, 45, 14, 1, false⟩,
   ⟨3967, 3983, 1024, 45, 15, 1, false⟩, ⟨3983, 3999, 1024, 45, 15, 1, false⟩,
   ⟨3999, 4015, 1024, 45, 15, 1, false⟩, ⟨4015, 4031, 1024, 45, 15, 1, false⟩,
   ⟨4031, 4047, 1024, 45, 15, 1, false⟩, ⟨4047, 4063, 1024, 45, 16, 1, false⟩,
   ⟨4063, 4079, 1024, 45, 16, 1, false⟩, ⟨4079, 4087, 1024, 45, 14, 1, false⟩,
   ⟨4087, 4095, 1024, 45, 14, 1, false⟩, ⟨4095, 4103, 1024, 45, 14, 1, false⟩,
   ⟨4103, 4111, 1024, 44, 14, 1, false⟩, ⟨4111, 4119, 1024, 44, 14, 1, false⟩,
   ⟨4119, 4127, 1024, 44, 14, 1, false⟩, ⟨4127, 4135, 1024, 44, 14, 1, false⟩,
   ⟨4135, 4143, 1024, 44, 14, 1, false⟩, ⟨4143, 4151, 1024, 44, 14, 1, false⟩,
   ⟨4151, 4159, 1024, 44, 14, 1, false⟩, ⟨4159, 4167, 1024, 44, 14, 1, false⟩,
   ⟨4167, 4175, 1024, 44, 14, 1, false⟩, ⟨4175, 4183, 1024, 44, 14, 1, false⟩,
   ⟨4183, 4191, 1024, 44, 14, 1, false⟩, ⟨4191, 4199, 1024, 44, 14, 1, false⟩,
   ⟨4199, 4207, 1024, 44, 14, 1, false⟩, ⟨4207, 4215, 1024, 44, 14, 1, false⟩,
   ⟨4215, 4223, 1024, 44, 14, 1, false⟩, ⟨4223, 4231, 1024, 44, 14, 1, false⟩,
   ⟨4231, 4239, 1024, 44, 14, 1, false⟩, ⟨4239, 4247, 1024, 44, 14, 1, false⟩,
   ⟨4247, 4263, 1024, 44, 16, 1, false⟩, ⟨4263, 4279, 1024, 44, 16, 1, false⟩,
   ⟨4279, 4295, 1024, 44, 16, 1, false⟩, ⟨4295, 4311, 1024, 44, 15, 1, false⟩,
   ⟨4311, 4327, 1024, 44, 15, 1, false⟩, ⟨4327, 4343, 1024, 44, 15, 1, false⟩,
   ⟨4343, 4359, 1024, 44, 15, 1, false⟩, ⟨4359, 4375, 1024, 44, 15, 1, false⟩,
   ⟨4375, 4391, 1024, 44, 15, 1, false⟩, ⟨4391, 4407, 1024, 44, 15, 1, false⟩,
   ⟨4407, 4423, 1024, 44, 15, 1, false⟩, ⟨4423, 4439, 1024, 44, 15, 1, false⟩,
   ⟨4439, 4455, 1024, 44, 15, 1, false⟩, ⟨4455, 4471, 1024, 44, 15, 1, false⟩,
   ⟨4471, 4487, 1024, 44, 15, 1, false⟩, ⟨4487, 4503, 1024, 44, 15, 1, false⟩,
   ⟨4503, 4519, 1024, 44, 15, 1, false⟩, ⟨4519, 4535, 1024, 44, 15, 1, false⟩,
   ⟨4535, 4551, 1024, 44, 15, 1, false⟩, ⟨4551, 4567, 1024, 44, 14, 1, false⟩,
   ⟨4567, 4583, 1024, 44, 14, 1, false⟩, ⟨4583, 4599, 1024, 44, 14, 1, false⟩,
   ⟨4599, 4615, 1024, 44, 14, 1, false⟩, ⟨4615, 4631, 1024, 44, 14, 1, false⟩,
   ⟨4631, 4647, 1024, 44, 14, 1, false⟩, ⟨4647, 4663, 1024, 44, 14, 1, false⟩]
private def m9t09_04a_od2_g0_boxes_c1 : List OddFastBox :=
  [⟨4663, 4679, 1024, 44, 14, 1, false⟩, ⟨4679, 4695, 1024, 44, 14, 1, false⟩,
   ⟨4695, 4711, 1024, 44, 14, 1, false⟩, ⟨4711, 4727, 1024, 44, 14, 1, false⟩,
   ⟨4727, 4743, 1024, 44, 14, 1, false⟩, ⟨4743, 4759, 1024, 44, 14, 1, false⟩,
   ⟨4759, 4775, 1024, 44, 14, 1, false⟩, ⟨4775, 4791, 1024, 44, 14, 1, false⟩,
   ⟨4791, 4807, 1024, 44, 14, 1, false⟩, ⟨4807, 4823, 1024, 44, 14, 1, false⟩,
   ⟨4823, 4839, 1024, 44, 14, 1, false⟩, ⟨4839, 4855, 1024, 44, 14, 1, false⟩,
   ⟨4855, 4871, 1024, 44, 14, 1, false⟩, ⟨4871, 4887, 1024, 44, 14, 1, false⟩,
   ⟨4887, 4903, 1024, 44, 14, 1, false⟩, ⟨4903, 4919, 1024, 44, 14, 1, false⟩,
   ⟨4919, 4935, 1024, 44, 14, 1, false⟩, ⟨4935, 4951, 1024, 44, 14, 1, false⟩,
   ⟨4951, 4967, 1024, 44, 14, 1, false⟩, ⟨4967, 4983, 1024, 44, 14, 1, false⟩,
   ⟨4983, 4999, 1024, 44, 14, 1, false⟩, ⟨4999, 5015, 1024, 44, 14, 1, false⟩,
   ⟨5015, 5031, 1024, 44, 14, 1, false⟩, ⟨5031, 5047, 1024, 44, 14, 1, false⟩,
   ⟨5047, 5063, 1024, 44, 14, 1, false⟩, ⟨5063, 5079, 1024, 44, 14, 1, false⟩,
   ⟨5079, 5095, 1024, 44, 14, 1, false⟩, ⟨5095, 5111, 1024, 44, 14, 1, false⟩,
   ⟨5111, 5127, 1024, 44, 13, 1, false⟩, ⟨5127, 5143, 1024, 43, 13, 1, false⟩,
   ⟨5143, 5159, 1024, 43, 13, 1, false⟩, ⟨5159, 5175, 1024, 43, 13, 1, false⟩,
   ⟨5175, 5191, 1024, 43, 13, 1, false⟩, ⟨5191, 5207, 1024, 43, 13, 1, false⟩,
   ⟨5207, 5223, 1024, 43, 13, 1, false⟩, ⟨5223, 5239, 1024, 43, 13, 1, false⟩,
   ⟨5239, 5255, 1024, 43, 13, 1, false⟩, ⟨5255, 5271, 1024, 43, 13, 1, false⟩,
   ⟨5271, 5287, 1024, 43, 13, 1, false⟩, ⟨5287, 5303, 1024, 43, 13, 1, false⟩,
   ⟨5303, 5319, 1024, 43, 13, 1, false⟩, ⟨5319, 5335, 1024, 43, 13, 1, false⟩,
   ⟨5335, 5351, 1024, 43, 13, 1, false⟩, ⟨5351, 5367, 1024, 43, 13, 1, false⟩,
   ⟨5367, 5391, 1024, 43, 14, 1, false⟩]
private def m9t09_04a_od2_g0_boxes : List OddFastBox :=
  m9t09_04a_od2_g0_boxes_c0 ++ m9t09_04a_od2_g0_boxes_c1
private theorem m9t09_04a_od2_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t09_04a_pPos m9t09_04a_pNeg m9t09_04a_pPosCol m9t09_04a_pNegCol
      1032 1033 2800 2801 2000 2 48 1 5391 1024
      4663 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t09_04a_pPos m9t09_04a_pNeg m9t09_04a_pPosCol m9t09_04a_pNegCol
      1032 1033 2800 2801 2000 2 48 1 5391 1024
      3871 1024 (m9t09_04a_od2_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_59 <|
  hr
private theorem m9t09_04a_od2_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t09_04a_pPos m9t09_04a_pNeg m9t09_04a_pPosCol m9t09_04a_pNegCol
      1032 1033 2800 2801 2000 2 48 1 5391 1024
      4663 1024 m9t09_04a_od2_g0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_83 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_84 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_85 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_86 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_87 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_88 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_89 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_90 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_91 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_92 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_93 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_94 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_95 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_96 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_97 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_98 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_99 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_100 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_101 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_102 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_103 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od2_g0_104 <|
  checkOddSegFast_nil (by decide)
private theorem m9t09_04a_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t09_04a_pPos m9t09_04a_pNeg m9t09_04a_pPosCol m9t09_04a_pNegCol
      1032 1033 2800 2801 2000 2 48 1 5391 1024
      3871 1024 m9t09_04a_od2_g0_boxes = true :=
  m9t09_04a_od2_g0_ok_s0 <|
  m9t09_04a_od2_g0_ok_last

private theorem m9t09_04a_od2_g0 :
    OnRect 1032 1033 2800 2801 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t09_04a_alpha 48 1 2
        3871 1024 5391 1024) :=
  m9t09_04a_gOddSeg 2 3871 1024 (by decide) 5391 1024 (by decide)
    m9t09_04a_od2_g0_boxes rfl m9t09_04a_od2_g0_ok

private theorem m9t09_04a_od3_g0_0 :
    m9t09_04a_odBoxOk 3
      ⟨256, 257, 64, 44, 17, 1, true⟩ = true := by
  decide +kernel
private def m9t09_04a_od3_g0_boxes : List OddFastBox :=
  [⟨256, 257, 64, 44, 17, 1, true⟩]
private theorem m9t09_04a_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t09_04a_pPos m9t09_04a_pNeg m9t09_04a_pPosCol m9t09_04a_pNegCol
      1032 1033 2800 2801 2000 3 48 1 257 64 256 64 m9t09_04a_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od3_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m9t09_04a_od3_g0 :
    OnRect 1032 1033 2800 2801 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t09_04a_alpha 48 1 3
        256 64 257 64) :=
  m9t09_04a_gOddSeg 3 256 64 (by decide) 257 64 (by decide)
    m9t09_04a_od3_g0_boxes rfl m9t09_04a_od3_g0_ok

private theorem m9t09_04a_od3_g1_0 :
    m9t09_04a_odBoxOk 3
      ⟨2362, 2369, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od3_g1_1 :
    m9t09_04a_odBoxOk 3
      ⟨2369, 2376, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od3_g1_2 :
    m9t09_04a_odBoxOk 3
      ⟨2376, 2383, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od3_g1_3 :
    m9t09_04a_odBoxOk 3
      ⟨2383, 2390, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od3_g1_4 :
    m9t09_04a_odBoxOk 3
      ⟨2390, 2397, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od3_g1_5 :
    m9t09_04a_odBoxOk 3
      ⟨2397, 2404, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od3_g1_6 :
    m9t09_04a_odBoxOk 3
      ⟨2404, 2411, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od3_g1_7 :
    m9t09_04a_odBoxOk 3
      ⟨2411, 2418, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t09_04a_od3_g1_boxes : List OddFastBox :=
  [⟨2362, 2369, 512, 44, 14, 1, false⟩, ⟨2369, 2376, 512, 44, 14, 1, false⟩,
   ⟨2376, 2383, 512, 44, 14, 1, false⟩, ⟨2383, 2390, 512, 44, 14, 1, false⟩,
   ⟨2390, 2397, 512, 44, 14, 1, false⟩, ⟨2397, 2404, 512, 44, 14, 1, false⟩,
   ⟨2404, 2411, 512, 44, 13, 1, false⟩, ⟨2411, 2418, 512, 44, 13, 1, false⟩]
private theorem m9t09_04a_od3_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t09_04a_pPos m9t09_04a_pNeg m9t09_04a_pPosCol m9t09_04a_pNegCol
      1032 1033 2800 2801 2000 3 48 1 2418 512 2362 512 m9t09_04a_od3_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od3_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od3_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od3_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od3_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od3_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od3_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od3_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od3_g1_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t09_04a_od3_g1 :
    OnRect 1032 1033 2800 2801 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t09_04a_alpha 48 1 3
        2362 512 2418 512) :=
  m9t09_04a_gOddSeg 3 2362 512 (by decide) 2418 512 (by decide)
    m9t09_04a_od3_g1_boxes rfl m9t09_04a_od3_g1_ok

private theorem m9t09_04a_od4_g0_0 :
    m9t09_04a_odBoxOk 4
      ⟨6195, 6207, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od4_g0_1 :
    m9t09_04a_odBoxOk 4
      ⟨6207, 6219, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od4_g0_2 :
    m9t09_04a_odBoxOk 4
      ⟨6219, 6231, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od4_g0_3 :
    m9t09_04a_odBoxOk 4
      ⟨6231, 6243, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od4_g0_4 :
    m9t09_04a_odBoxOk 4
      ⟨6243, 6255, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od4_g0_5 :
    m9t09_04a_odBoxOk 4
      ⟨6255, 6267, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od4_g0_6 :
    m9t09_04a_odBoxOk 4
      ⟨6267, 6279, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od4_g0_7 :
    m9t09_04a_odBoxOk 4
      ⟨6279, 6291, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t09_04a_od4_g0_boxes : List OddFastBox :=
  [⟨6195, 6207, 1024, 42, 12, 1, false⟩, ⟨6207, 6219, 1024, 42, 13, 1, false⟩,
   ⟨6219, 6231, 1024, 42, 13, 1, false⟩, ⟨6231, 6243, 1024, 42, 13, 1, false⟩,
   ⟨6243, 6255, 1024, 42, 13, 1, false⟩, ⟨6255, 6267, 1024, 42, 13, 1, false⟩,
   ⟨6267, 6279, 1024, 42, 12, 1, false⟩, ⟨6279, 6291, 1024, 42, 12, 1, false⟩]
private theorem m9t09_04a_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t09_04a_pPos m9t09_04a_pNeg m9t09_04a_pPosCol m9t09_04a_pNegCol
      1032 1033 2800 2801 2000 4 48 1 6291 1024 6195 1024 m9t09_04a_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od4_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t09_04a_od4_g0 :
    OnRect 1032 1033 2800 2801 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t09_04a_alpha 48 1 4
        6195 1024 6291 1024) :=
  m9t09_04a_gOddSeg 4 6195 1024 (by decide) 6291 1024 (by decide)
    m9t09_04a_od4_g0_boxes rfl m9t09_04a_od4_g0_ok

private theorem m9t09_04a_od5_g0_0 :
    m9t09_04a_odBoxOk 5
      ⟨6621, 6638, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od5_g0_1 :
    m9t09_04a_odBoxOk 5
      ⟨6638, 6655, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od5_g0_2 :
    m9t09_04a_odBoxOk 5
      ⟨6655, 6672, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od5_g0_3 :
    m9t09_04a_odBoxOk 5
      ⟨13344, 13361, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od5_g0_4 :
    m9t09_04a_odBoxOk 5
      ⟨13361, 13378, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od5_g0_5 :
    m9t09_04a_odBoxOk 5
      ⟨13378, 13395, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od5_g0_6 :
    m9t09_04a_odBoxOk 5
      ⟨13395, 13412, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od5_g0_7 :
    m9t09_04a_odBoxOk 5
      ⟨13412, 13429, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od5_g0_8 :
    m9t09_04a_odBoxOk 5
      ⟨13429, 13446, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od5_g0_9 :
    m9t09_04a_odBoxOk 5
      ⟨13446, 13463, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od5_g0_10 :
    m9t09_04a_odBoxOk 5
      ⟨13463, 13480, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od5_g0_11 :
    m9t09_04a_odBoxOk 5
      ⟨13480, 13497, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od5_g0_12 :
    m9t09_04a_odBoxOk 5
      ⟨13497, 13514, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od5_g0_13 :
    m9t09_04a_odBoxOk 5
      ⟨13514, 13531, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od5_g0_14 :
    m9t09_04a_odBoxOk 5
      ⟨13531, 13548, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od5_g0_15 :
    m9t09_04a_odBoxOk 5
      ⟨13548, 13565, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od5_g0_16 :
    m9t09_04a_odBoxOk 5
      ⟨13565, 13582, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od5_g0_17 :
    m9t09_04a_odBoxOk 5
      ⟨13582, 13599, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od5_g0_18 :
    m9t09_04a_odBoxOk 5
      ⟨13599, 13616, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od5_g0_19 :
    m9t09_04a_odBoxOk 5
      ⟨6808, 6825, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od5_g0_20 :
    m9t09_04a_odBoxOk 5
      ⟨6825, 6842, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od5_g0_21 :
    m9t09_04a_odBoxOk 5
      ⟨6842, 6859, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od5_g0_22 :
    m9t09_04a_odBoxOk 5
      ⟨6859, 6876, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od5_g0_23 :
    m9t09_04a_odBoxOk 5
      ⟨6876, 6893, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private def m9t09_04a_od5_g0_boxes : List OddFastBox :=
  [⟨6621, 6638, 1024, 42, 14, 1, true⟩, ⟨6638, 6655, 1024, 42, 14, 1, true⟩,
   ⟨6655, 6672, 1024, 42, 14, 1, true⟩, ⟨13344, 13361, 2048, 42, 13, 1, false⟩,
   ⟨13361, 13378, 2048, 42, 13, 1, false⟩, ⟨13378, 13395, 2048, 42, 13, 1, false⟩,
   ⟨13395, 13412, 2048, 42, 13, 1, false⟩, ⟨13412, 13429, 2048, 42, 13, 1, false⟩,
   ⟨13429, 13446, 2048, 42, 13, 1, false⟩, ⟨13446, 13463, 2048, 42, 13, 1, false⟩,
   ⟨13463, 13480, 2048, 42, 13, 1, false⟩, ⟨13480, 13497, 2048, 42, 13, 1, false⟩,
   ⟨13497, 13514, 2048, 42, 13, 1, false⟩, ⟨13514, 13531, 2048, 42, 13, 1, false⟩,
   ⟨13531, 13548, 2048, 42, 13, 1, false⟩, ⟨13548, 13565, 2048, 42, 13, 1, false⟩,
   ⟨13565, 13582, 2048, 42, 12, 1, false⟩, ⟨13582, 13599, 2048, 42, 12, 1, false⟩,
   ⟨13599, 13616, 2048, 42, 12, 1, false⟩, ⟨6808, 6825, 1024, 42, 15, 1, false⟩,
   ⟨6825, 6842, 1024, 42, 14, 1, false⟩, ⟨6842, 6859, 1024, 42, 14, 1, false⟩,
   ⟨6859, 6876, 1024, 42, 14, 1, false⟩, ⟨6876, 6893, 1024, 42, 14, 1, false⟩]
private theorem m9t09_04a_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t09_04a_pPos m9t09_04a_pNeg m9t09_04a_pPosCol m9t09_04a_pNegCol
      1032 1033 2800 2801 2000 5 48 1 6893 1024 6621 1024 m9t09_04a_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od5_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od5_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od5_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od5_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od5_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od5_g0_23 <|
  checkOddSegFast_nil (by decide)

private theorem m9t09_04a_od5_g0 :
    OnRect 1032 1033 2800 2801 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t09_04a_alpha 48 1 5
        6621 1024 6893 1024) :=
  m9t09_04a_gOddSeg 5 6621 1024 (by decide) 6893 1024 (by decide)
    m9t09_04a_od5_g0_boxes rfl m9t09_04a_od5_g0_ok

private theorem m9t09_04a_od5_g1_0 :
    m9t09_04a_odBoxOk 5
      ⟨7013, 7028, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od5_g1_1 :
    m9t09_04a_odBoxOk 5
      ⟨7028, 7043, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od5_g1_2 :
    m9t09_04a_odBoxOk 5
      ⟨7043, 7058, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od5_g1_3 :
    m9t09_04a_odBoxOk 5
      ⟨7058, 7073, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od5_g1_4 :
    m9t09_04a_odBoxOk 5
      ⟨7073, 7088, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od5_g1_5 :
    m9t09_04a_odBoxOk 5
      ⟨7088, 7103, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od5_g1_6 :
    m9t09_04a_odBoxOk 5
      ⟨7103, 7118, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od5_g1_7 :
    m9t09_04a_odBoxOk 5
      ⟨7118, 7133, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od5_g1_8 :
    m9t09_04a_odBoxOk 5
      ⟨7133, 7148, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od5_g1_9 :
    m9t09_04a_odBoxOk 5
      ⟨7148, 7163, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od5_g1_10 :
    m9t09_04a_odBoxOk 5
      ⟨7163, 7178, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od5_g1_11 :
    m9t09_04a_odBoxOk 5
      ⟨7178, 7193, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od5_g1_12 :
    m9t09_04a_odBoxOk 5
      ⟨7193, 7208, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od5_g1_13 :
    m9t09_04a_odBoxOk 5
      ⟨7208, 7223, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od5_g1_14 :
    m9t09_04a_odBoxOk 5
      ⟨7223, 7238, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od5_g1_15 :
    m9t09_04a_odBoxOk 5
      ⟨7238, 7253, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t09_04a_od5_g1_boxes : List OddFastBox :=
  [⟨7013, 7028, 1024, 42, 12, 1, false⟩, ⟨7028, 7043, 1024, 42, 12, 1, false⟩,
   ⟨7043, 7058, 1024, 42, 12, 1, false⟩, ⟨7058, 7073, 1024, 42, 12, 1, false⟩,
   ⟨7073, 7088, 1024, 42, 12, 1, false⟩, ⟨7088, 7103, 1024, 42, 12, 1, false⟩,
   ⟨7103, 7118, 1024, 42, 12, 1, false⟩, ⟨7118, 7133, 1024, 42, 12, 1, false⟩,
   ⟨7133, 7148, 1024, 42, 12, 1, false⟩, ⟨7148, 7163, 1024, 42, 12, 1, false⟩,
   ⟨7163, 7178, 1024, 42, 12, 1, false⟩, ⟨7178, 7193, 1024, 41, 12, 1, false⟩,
   ⟨7193, 7208, 1024, 41, 12, 1, false⟩, ⟨7208, 7223, 1024, 41, 12, 1, false⟩,
   ⟨7223, 7238, 1024, 41, 12, 1, false⟩, ⟨7238, 7253, 1024, 41, 12, 1, false⟩]
private theorem m9t09_04a_od5_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t09_04a_pPos m9t09_04a_pNeg m9t09_04a_pPosCol m9t09_04a_pNegCol
      1032 1033 2800 2801 2000 5 48 1 7253 1024 7013 1024 m9t09_04a_od5_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od5_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od5_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od5_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od5_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od5_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od5_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od5_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od5_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od5_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od5_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od5_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od5_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od5_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od5_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od5_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od5_g1_15 <|
  checkOddSegFast_nil (by decide)

private theorem m9t09_04a_od5_g1 :
    OnRect 1032 1033 2800 2801 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t09_04a_alpha 48 1 5
        7013 1024 7253 1024) :=
  m9t09_04a_gOddSeg 5 7013 1024 (by decide) 7253 1024 (by decide)
    m9t09_04a_od5_g1_boxes rfl m9t09_04a_od5_g1_ok

private theorem m9t09_04a_od6_g0_0 :
    m9t09_04a_odBoxOk 6
      ⟨4093, 4097, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od6_g0_1 :
    m9t09_04a_odBoxOk 6
      ⟨4097, 4101, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od6_g0_2 :
    m9t09_04a_odBoxOk 6
      ⟨4101, 4105, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od6_g0_3 :
    m9t09_04a_odBoxOk 6
      ⟨4105, 4109, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od6_g0_4 :
    m9t09_04a_odBoxOk 6
      ⟨4109, 4113, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od6_g0_5 :
    m9t09_04a_odBoxOk 6
      ⟨4113, 4117, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od6_g0_6 :
    m9t09_04a_odBoxOk 6
      ⟨4117, 4121, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04a_od6_g0_7 :
    m9t09_04a_odBoxOk 6
      ⟨4121, 4125, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t09_04a_od6_g0_boxes : List OddFastBox :=
  [⟨4093, 4097, 512, 41, 12, 1, false⟩, ⟨4097, 4101, 512, 40, 12, 1, false⟩,
   ⟨4101, 4105, 512, 40, 12, 1, false⟩, ⟨4105, 4109, 512, 40, 12, 1, false⟩,
   ⟨4109, 4113, 512, 40, 12, 1, false⟩, ⟨4113, 4117, 512, 40, 12, 1, false⟩,
   ⟨4117, 4121, 512, 40, 12, 1, false⟩, ⟨4121, 4125, 512, 40, 12, 1, false⟩]
private theorem m9t09_04a_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t09_04a_pPos m9t09_04a_pNeg m9t09_04a_pPosCol m9t09_04a_pNegCol
      1032 1033 2800 2801 2000 6 48 1 4125 512 4093 512 m9t09_04a_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od6_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04a_od6_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t09_04a_od6_g0 :
    OnRect 1032 1033 2800 2801 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t09_04a_alpha 48 1 6
        4093 512 4125 512) :=
  m9t09_04a_gOddSeg 6 4093 512 (by decide) 4125 512 (by decide)
    m9t09_04a_od6_g0_boxes rfl m9t09_04a_od6_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
