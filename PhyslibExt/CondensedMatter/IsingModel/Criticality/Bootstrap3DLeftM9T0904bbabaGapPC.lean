/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbabaCore

/-!
# Tile-level gap boxes for `m9t09_04bbaba` (windows the parent `pcp016` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m9t09_04bbaba_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m9t09_04bbaba_m11 m9t09_04bbaba_m12
        m9t09_04bbaba_m22
      m9t09_04bbaba_m11Col m9t09_04bbaba_m12Col m9t09_04bbaba_m22Col
      m9t09_04bbaba_hsI m9t09_04bbaba_hσI m9t09_04bbaba_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4135 4136 11200 11201 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t09_04bbaba_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t09_04bbaba_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m9t09_04bbaba_m11 m9t09_04bbaba_m12 m9t09_04bbaba_m22
    m9t09_04bbaba_m11Col m9t09_04bbaba_m12Col m9t09_04bbaba_m22Col
    (by decide) (by decide) (by decide) m9t09_04bbaba_mat_ok
    m9t09_04bbaba_m11Col_ok m9t09_04bbaba_m12Col_ok m9t09_04bbaba_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m9t09_04bbaba_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m9t09_04bbaba_pPos m9t09_04bbaba_pNeg
      m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4135 4136 11200 11201 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t09_04bbaba_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m9t09_04bbaba_δ0I.Mem s35_scale
      (((11200 + 11201 - (4135 + 4136) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m9t09_04bbaba_hδI.Mem s35_scale
      (((11201 - 11200 + (4136 - 4135) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t09_04bbaba_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t09_04bbaba_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m9t09_04bbaba_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m9t09_04bbaba_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide)
      m9t09_04bbaba_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m9t09_04bbaba_psi_ok
    m9t09_04bbaba_pPosCol_ok m9t09_04bbaba_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m9t09_04bbaba_ev2_g0_0 :
    m9t09_04bbaba_evBoxOk 2
      ⟨1536, 1537, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_ev2_g0_1 :
    m9t09_04bbaba_evBoxOk 2
      ⟨1537, 1539, 512, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_ev2_g0_2 :
    m9t09_04bbaba_evBoxOk 2
      ⟨1539, 1543, 512, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_ev2_g0_3 :
    m9t09_04bbaba_evBoxOk 2
      ⟨1543, 1544, 512, 27, 5, 1⟩ = true := by
  decide +kernel
private def m9t09_04bbaba_ev2_g0_boxes : List EvenFastBox :=
  [⟨1536, 1537, 512, 27, 8, 1⟩, ⟨1537, 1539, 512, 27, 6, 1⟩, ⟨1539, 1543, 512, 23, 6, 1⟩,
   ⟨1543, 1544, 512, 27, 5, 1⟩]
private theorem m9t09_04bbaba_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_m11 m9t09_04bbaba_m12 m9t09_04bbaba_m22
      m9t09_04bbaba_m11Col m9t09_04bbaba_m12Col m9t09_04bbaba_m22Col
      m9t09_04bbaba_hsI m9t09_04bbaba_hσI m9t09_04bbaba_heI
      2 48 1 1544 512 1536 512 m9t09_04bbaba_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m9t09_04bbaba_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m9t09_04bbaba_ev2_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m9t09_04bbaba_ev2_g0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m9t09_04bbaba_ev2_g0_3 <|
  checkEvenSegFast_nil (by decide)

private theorem m9t09_04bbaba_ev2_g0 :
    OnRect 4135 4136 11200 11201 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t09_04bbaba_alpha 48 1 2
        1536 512 1544 512) :=
  m9t09_04bbaba_gEvenSeg 2 1536 512 (by decide) 1544 512 (by decide)
    m9t09_04bbaba_ev2_g0_boxes rfl m9t09_04bbaba_ev2_g0_ok

private theorem m9t09_04bbaba_od1_g0_0 :
    m9t09_04bbaba_odBoxOk 1
      ⟨3365, 3379, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od1_g0_1 :
    m9t09_04bbaba_odBoxOk 1
      ⟨3379, 3393, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od1_g0_2 :
    m9t09_04bbaba_odBoxOk 1
      ⟨3393, 3407, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od1_g0_3 :
    m9t09_04bbaba_odBoxOk 1
      ⟨3407, 3421, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od1_g0_4 :
    m9t09_04bbaba_odBoxOk 1
      ⟨3421, 3435, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od1_g0_5 :
    m9t09_04bbaba_odBoxOk 1
      ⟨3435, 3449, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od1_g0_6 :
    m9t09_04bbaba_odBoxOk 1
      ⟨3449, 3463, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od1_g0_7 :
    m9t09_04bbaba_odBoxOk 1
      ⟨3463, 3477, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t09_04bbaba_od1_g0_boxes : List OddFastBox :=
  [⟨3365, 3379, 1024, 45, 13, 1, false⟩, ⟨3379, 3393, 1024, 45, 14, 1, false⟩,
   ⟨3393, 3407, 1024, 45, 14, 1, false⟩, ⟨3407, 3421, 1024, 45, 15, 1, false⟩,
   ⟨3421, 3435, 1024, 45, 14, 1, false⟩, ⟨3435, 3449, 1024, 45, 14, 1, false⟩,
   ⟨3449, 3463, 1024, 45, 14, 1, false⟩, ⟨3463, 3477, 1024, 45, 13, 1, false⟩]
private theorem m9t09_04bbaba_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 1 48 1 3477 1024 3365 1024 m9t09_04bbaba_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od1_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od1_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od1_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od1_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od1_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od1_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od1_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t09_04bbaba_od1_g0 :
    OnRect 4135 4136 11200 11201 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t09_04bbaba_alpha 48 1 1
        3365 1024 3477 1024) :=
  m9t09_04bbaba_gOddSeg 1 3365 1024 (by decide) 3477 1024 (by decide)
    m9t09_04bbaba_od1_g0_boxes rfl m9t09_04bbaba_od1_g0_ok

private theorem m9t09_04bbaba_od2_g0_0 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3871, 3887, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_1 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3887, 3903, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_2 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3903, 3919, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_3 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3919, 3927, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_4 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3927, 3935, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_5 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3935, 3943, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_6 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3943, 3951, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_7 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3951, 3959, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_8 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3959, 3967, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_9 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3967, 3975, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_10 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3975, 3983, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_11 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3983, 3991, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_12 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3991, 3999, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_13 :
    m9t09_04bbaba_odBoxOk 2
      ⟨3999, 4007, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_14 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4007, 4015, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_15 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4015, 4023, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_16 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4023, 4031, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_17 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4031, 4039, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_18 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4039, 4047, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_19 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4047, 4055, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_20 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4055, 4063, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_21 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4063, 4071, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_22 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4071, 4079, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_23 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4079, 4087, 1024, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_24 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4087, 4095, 1024, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_25 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4095, 4103, 1024, 45, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_26 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4103, 4107, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_27 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4107, 4111, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_28 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4111, 4115, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_29 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4115, 4119, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_30 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4119, 4123, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_31 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4123, 4127, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_32 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4127, 4131, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_33 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4131, 4135, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_34 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4135, 4139, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_35 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4139, 4143, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_36 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4143, 4147, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_37 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4147, 4151, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_38 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4151, 4155, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_39 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4155, 4159, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_40 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4159, 4163, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_41 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4163, 4167, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_42 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4167, 4171, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_43 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4171, 4175, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_44 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4175, 4177, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_45 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4177, 4179, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_46 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4179, 4181, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_47 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4181, 4183, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_48 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4183, 4185, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_49 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4185, 4187, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_50 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4187, 4189, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_51 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4189, 4191, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_52 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4191, 4193, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_53 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4193, 4195, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_54 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4195, 4197, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_55 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4197, 4199, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_56 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4199, 4201, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_57 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4201, 4203, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_58 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4203, 4205, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_59 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4205, 4207, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_60 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4207, 4209, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_61 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4209, 4211, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_62 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4211, 4213, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_63 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4213, 4215, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_64 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4215, 4217, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_65 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4217, 4219, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_66 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4219, 4221, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_67 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4221, 4223, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_68 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4223, 4225, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_69 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4225, 4227, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_70 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4227, 4229, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_71 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4229, 4231, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_72 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4231, 4233, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_73 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4233, 4235, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_74 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4235, 4237, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_75 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4237, 4239, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_76 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4239, 4241, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_77 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4241, 4243, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_78 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4243, 4245, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_79 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4245, 4247, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_80 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4247, 4249, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_81 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4249, 4251, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_82 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4251, 4253, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_83 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4253, 4255, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_84 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4255, 4257, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_85 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4257, 4259, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_86 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4259, 4263, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_87 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4263, 4267, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_88 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4267, 4271, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_89 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4271, 4275, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_90 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4275, 4279, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_91 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4279, 4283, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_92 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4283, 4287, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_93 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4287, 4291, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_94 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4291, 4295, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_95 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4295, 4299, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_96 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4299, 4303, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_97 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4303, 4307, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_98 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4307, 4311, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_99 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4311, 4315, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_100 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4315, 4319, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_101 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4319, 4323, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_102 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4323, 4327, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_103 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4327, 4331, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_104 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4331, 4335, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_105 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4335, 4339, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_106 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4339, 4343, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_107 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4343, 4347, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_108 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4347, 4351, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_109 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4351, 4355, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_110 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4355, 4359, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_111 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4359, 4363, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_112 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4363, 4367, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_113 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4367, 4371, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_114 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4371, 4375, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_115 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4375, 4379, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_116 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4379, 4383, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_117 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4383, 4387, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_118 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4387, 4395, 1024, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_119 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4395, 4403, 1024, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_120 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4403, 4411, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_121 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4411, 4419, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_122 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4419, 4427, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_123 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4427, 4435, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_124 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4435, 4443, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_125 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4443, 4451, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_126 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4451, 4459, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_127 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4459, 4467, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_128 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4467, 4475, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_129 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4475, 4483, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_130 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4483, 4491, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_131 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4491, 4499, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_132 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4499, 4507, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_133 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4507, 4515, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_134 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4515, 4523, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_135 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4523, 4531, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_136 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4531, 4539, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_137 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4539, 4547, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_138 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4547, 4555, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_139 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4555, 4563, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_140 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4563, 4571, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_141 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4571, 4579, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_142 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4579, 4587, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_143 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4587, 4595, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_144 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4595, 4603, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_145 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4603, 4611, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_146 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4611, 4619, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_147 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4619, 4627, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_148 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4627, 4635, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_149 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4635, 4643, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_150 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4643, 4651, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_151 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4651, 4659, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_152 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4659, 4667, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_153 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4667, 4675, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_154 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4675, 4683, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_155 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4683, 4691, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_156 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4691, 4699, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_157 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4699, 4707, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_158 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4707, 4715, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_159 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4715, 4723, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_160 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4723, 4731, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_161 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4731, 4739, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_162 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4739, 4747, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_163 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4747, 4755, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_164 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4755, 4763, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_165 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4763, 4771, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_166 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4771, 4779, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_167 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4779, 4787, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_168 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4787, 4795, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_169 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4795, 4803, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_170 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4803, 4811, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_171 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4811, 4819, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_172 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4819, 4827, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_173 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4827, 4835, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_174 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4835, 4843, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_175 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4843, 4851, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_176 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4851, 4859, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_177 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4859, 4867, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_178 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4867, 4875, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_179 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4875, 4883, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_180 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4883, 4891, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_181 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4891, 4899, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_182 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4899, 4907, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_183 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4907, 4915, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_184 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4915, 4923, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_185 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4923, 4931, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_186 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4931, 4939, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_187 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4939, 4947, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_188 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4947, 4955, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_189 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4955, 4963, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_190 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4963, 4971, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_191 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4971, 4979, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_192 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4979, 4987, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_193 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4987, 4995, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_194 :
    m9t09_04bbaba_odBoxOk 2
      ⟨4995, 5003, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_195 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5003, 5011, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_196 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5011, 5019, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_197 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5019, 5027, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_198 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5027, 5035, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_199 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5035, 5043, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_200 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5043, 5051, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_201 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5051, 5059, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_202 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5059, 5067, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_203 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5067, 5075, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_204 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5075, 5083, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_205 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5083, 5091, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_206 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5091, 5099, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_207 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5099, 5107, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_208 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5107, 5115, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_209 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5115, 5123, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_210 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5123, 5131, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_211 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5131, 5139, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_212 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5139, 5147, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_213 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5147, 5155, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_214 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5155, 5163, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_215 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5163, 5171, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_216 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5171, 5179, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_217 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5179, 5187, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_218 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5187, 5203, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_219 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5203, 5219, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_220 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5219, 5235, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_221 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5235, 5251, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_222 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5251, 5267, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_223 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5267, 5283, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_224 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5283, 5299, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_225 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5299, 5315, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_226 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5315, 5331, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_227 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5331, 5347, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_228 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5347, 5363, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_229 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5363, 5377, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od2_g0_230 :
    m9t09_04bbaba_odBoxOk 2
      ⟨5377, 5391, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t09_04bbaba_od2_g0_boxes_c0 : List OddFastBox :=
  [⟨3871, 3887, 1024, 45, 14, 1, false⟩, ⟨3887, 3903, 1024, 45, 15, 1, false⟩,
   ⟨3903, 3919, 1024, 45, 15, 1, false⟩, ⟨3919, 3927, 1024, 45, 13, 1, false⟩,
   ⟨3927, 3935, 1024, 45, 13, 1, false⟩, ⟨3935, 3943, 1024, 45, 13, 1, false⟩,
   ⟨3943, 3951, 1024, 45, 13, 1, false⟩, ⟨3951, 3959, 1024, 45, 14, 1, false⟩,
   ⟨3959, 3967, 1024, 45, 14, 1, false⟩, ⟨3967, 3975, 1024, 45, 14, 1, false⟩,
   ⟨3975, 3983, 1024, 45, 14, 1, false⟩, ⟨3983, 3991, 1024, 45, 14, 1, false⟩,
   ⟨3991, 3999, 1024, 45, 14, 1, false⟩, ⟨3999, 4007, 1024, 45, 14, 1, false⟩,
   ⟨4007, 4015, 1024, 45, 14, 1, false⟩, ⟨4015, 4023, 1024, 45, 14, 1, false⟩,
   ⟨4023, 4031, 1024, 45, 14, 1, false⟩, ⟨4031, 4039, 1024, 45, 15, 1, false⟩,
   ⟨4039, 4047, 1024, 45, 15, 1, false⟩, ⟨4047, 4055, 1024, 45, 15, 1, false⟩,
   ⟨4055, 4063, 1024, 45, 15, 1, false⟩, ⟨4063, 4071, 1024, 45, 15, 1, false⟩,
   ⟨4071, 4079, 1024, 45, 15, 1, false⟩, ⟨4079, 4087, 1024, 45, 16, 1, false⟩,
   ⟨4087, 4095, 1024, 45, 16, 1, false⟩, ⟨4095, 4103, 1024, 45, 17, 1, false⟩,
   ⟨4103, 4107, 1024, 50, 15, 1, false⟩, ⟨4107, 4111, 1024, 50, 15, 1, false⟩,
   ⟨4111, 4115, 1024, 50, 15, 1, false⟩, ⟨4115, 4119, 1024, 50, 15, 1, false⟩,
   ⟨4119, 4123, 1024, 50, 15, 1, false⟩, ⟨4123, 4127, 1024, 50, 15, 1, false⟩,
   ⟨4127, 4131, 1024, 50, 15, 1, false⟩, ⟨4131, 4135, 1024, 50, 15, 1, false⟩,
   ⟨4135, 4139, 1024, 50, 16, 1, false⟩, ⟨4139, 4143, 1024, 50, 16, 1, false⟩,
   ⟨4143, 4147, 1024, 50, 16, 1, false⟩, ⟨4147, 4151, 1024, 50, 16, 1, false⟩,
   ⟨4151, 4155, 1024, 50, 16, 1, false⟩, ⟨4155, 4159, 1024, 50, 16, 1, false⟩,
   ⟨4159, 4163, 1024, 50, 17, 1, false⟩, ⟨4163, 4167, 1024, 50, 17, 1, false⟩,
   ⟨4167, 4171, 1024, 50, 17, 1, false⟩, ⟨4171, 4175, 1024, 50, 18, 1, false⟩,
   ⟨4175, 4177, 1024, 50, 16, 1, false⟩, ⟨4177, 4179, 1024, 50, 16, 1, false⟩,
   ⟨4179, 4181, 1024, 50, 16, 1, false⟩, ⟨4181, 4183, 1024, 50, 16, 1, false⟩,
   ⟨4183, 4185, 1024, 50, 17, 1, false⟩, ⟨4185, 4187, 1024, 50, 17, 1, false⟩,
   ⟨4187, 4189, 1024, 50, 17, 1, false⟩, ⟨4189, 4191, 1024, 50, 17, 1, false⟩,
   ⟨4191, 4193, 1024, 50, 17, 1, false⟩, ⟨4193, 4195, 1024, 50, 17, 1, false⟩,
   ⟨4195, 4197, 1024, 50, 17, 1, false⟩, ⟨4197, 4199, 1024, 50, 17, 1, false⟩,
   ⟨4199, 4201, 1024, 50, 17, 1, false⟩, ⟨4201, 4203, 1024, 50, 17, 1, false⟩,
   ⟨4203, 4205, 1024, 50, 18, 1, false⟩, ⟨4205, 4207, 1024, 50, 18, 1, false⟩]
private def m9t09_04bbaba_od2_g0_boxes_c1 : List OddFastBox :=
  [⟨4207, 4209, 1024, 50, 18, 1, false⟩, ⟨4209, 4211, 1024, 50, 18, 1, false⟩,
   ⟨4211, 4213, 1024, 50, 18, 1, false⟩, ⟨4213, 4215, 1024, 50, 18, 1, false⟩,
   ⟨4215, 4217, 1024, 50, 18, 1, false⟩, ⟨4217, 4219, 1024, 50, 18, 1, false⟩,
   ⟨4219, 4221, 1024, 50, 18, 1, false⟩, ⟨4221, 4223, 1024, 50, 18, 1, false⟩,
   ⟨4223, 4225, 1024, 50, 18, 1, false⟩, ⟨4225, 4227, 1024, 50, 17, 1, false⟩,
   ⟨4227, 4229, 1024, 50, 17, 1, false⟩, ⟨4229, 4231, 1024, 50, 17, 1, false⟩,
   ⟨4231, 4233, 1024, 50, 17, 1, false⟩, ⟨4233, 4235, 1024, 50, 17, 1, false⟩,
   ⟨4235, 4237, 1024, 50, 17, 1, false⟩, ⟨4237, 4239, 1024, 50, 17, 1, false⟩,
   ⟨4239, 4241, 1024, 50, 17, 1, false⟩, ⟨4241, 4243, 1024, 50, 17, 1, false⟩,
   ⟨4243, 4245, 1024, 50, 17, 1, false⟩, ⟨4245, 4247, 1024, 50, 17, 1, false⟩,
   ⟨4247, 4249, 1024, 50, 16, 1, false⟩, ⟨4249, 4251, 1024, 50, 16, 1, false⟩,
   ⟨4251, 4253, 1024, 50, 16, 1, false⟩, ⟨4253, 4255, 1024, 50, 16, 1, false⟩,
   ⟨4255, 4257, 1024, 50, 16, 1, false⟩, ⟨4257, 4259, 1024, 50, 16, 1, false⟩,
   ⟨4259, 4263, 1024, 50, 18, 1, false⟩, ⟨4263, 4267, 1024, 50, 17, 1, false⟩,
   ⟨4267, 4271, 1024, 50, 17, 1, false⟩, ⟨4271, 4275, 1024, 50, 17, 1, false⟩,
   ⟨4275, 4279, 1024, 50, 17, 1, false⟩, ⟨4279, 4283, 1024, 50, 16, 1, false⟩,
   ⟨4283, 4287, 1024, 50, 16, 1, false⟩, ⟨4287, 4291, 1024, 50, 16, 1, false⟩,
   ⟨4291, 4295, 1024, 50, 16, 1, false⟩, ⟨4295, 4299, 1024, 50, 16, 1, false⟩,
   ⟨4299, 4303, 1024, 50, 16, 1, false⟩, ⟨4303, 4307, 1024, 50, 16, 1, false⟩,
   ⟨4307, 4311, 1024, 50, 16, 1, false⟩, ⟨4311, 4315, 1024, 50, 16, 1, false⟩,
   ⟨4315, 4319, 1024, 50, 15, 1, false⟩, ⟨4319, 4323, 1024, 50, 15, 1, false⟩,
   ⟨4323, 4327, 1024, 50, 15, 1, false⟩, ⟨4327, 4331, 1024, 50, 15, 1, false⟩,
   ⟨4331, 4335, 1024, 50, 15, 1, false⟩, ⟨4335, 4339, 1024, 50, 15, 1, false⟩,
   ⟨4339, 4343, 1024, 50, 15, 1, false⟩, ⟨4343, 4347, 1024, 50, 15, 1, false⟩,
   ⟨4347, 4351, 1024, 50, 15, 1, false⟩, ⟨4351, 4355, 1024, 50, 15, 1, false⟩,
   ⟨4355, 4359, 1024, 50, 15, 1, false⟩, ⟨4359, 4363, 1024, 50, 15, 1, false⟩,
   ⟨4363, 4367, 1024, 50, 15, 1, false⟩, ⟨4367, 4371, 1024, 50, 15, 1, false⟩,
   ⟨4371, 4375, 1024, 50, 15, 1, false⟩, ⟨4375, 4379, 1024, 50, 15, 1, false⟩,
   ⟨4379, 4383, 1024, 50, 15, 1, false⟩, ⟨4383, 4387, 1024, 50, 15, 1, false⟩,
   ⟨4387, 4395, 1024, 44, 17, 1, false⟩, ⟨4395, 4403, 1024, 44, 17, 1, false⟩]
private def m9t09_04bbaba_od2_g0_boxes_c2 : List OddFastBox :=
  [⟨4403, 4411, 1024, 44, 16, 1, false⟩, ⟨4411, 4419, 1024, 44, 16, 1, false⟩,
   ⟨4419, 4427, 1024, 44, 16, 1, false⟩, ⟨4427, 4435, 1024, 44, 16, 1, false⟩,
   ⟨4435, 4443, 1024, 44, 16, 1, false⟩, ⟨4443, 4451, 1024, 44, 16, 1, false⟩,
   ⟨4451, 4459, 1024, 44, 16, 1, false⟩, ⟨4459, 4467, 1024, 44, 15, 1, false⟩,
   ⟨4467, 4475, 1024, 44, 15, 1, false⟩, ⟨4475, 4483, 1024, 44, 15, 1, false⟩,
   ⟨4483, 4491, 1024, 44, 15, 1, false⟩, ⟨4491, 4499, 1024, 44, 15, 1, false⟩,
   ⟨4499, 4507, 1024, 44, 15, 1, false⟩, ⟨4507, 4515, 1024, 44, 15, 1, false⟩,
   ⟨4515, 4523, 1024, 44, 15, 1, false⟩, ⟨4523, 4531, 1024, 44, 15, 1, false⟩,
   ⟨4531, 4539, 1024, 44, 15, 1, false⟩, ⟨4539, 4547, 1024, 44, 15, 1, false⟩,
   ⟨4547, 4555, 1024, 44, 15, 1, false⟩, ⟨4555, 4563, 1024, 44, 15, 1, false⟩,
   ⟨4563, 4571, 1024, 44, 15, 1, false⟩, ⟨4571, 4579, 1024, 44, 15, 1, false⟩,
   ⟨4579, 4587, 1024, 44, 15, 1, false⟩, ⟨4587, 4595, 1024, 44, 15, 1, false⟩,
   ⟨4595, 4603, 1024, 44, 15, 1, false⟩, ⟨4603, 4611, 1024, 44, 15, 1, false⟩,
   ⟨4611, 4619, 1024, 44, 15, 1, false⟩, ⟨4619, 4627, 1024, 44, 15, 1, false⟩,
   ⟨4627, 4635, 1024, 44, 15, 1, false⟩, ⟨4635, 4643, 1024, 44, 15, 1, false⟩,
   ⟨4643, 4651, 1024, 44, 15, 1, false⟩, ⟨4651, 4659, 1024, 44, 15, 1, false⟩,
   ⟨4659, 4667, 1024, 44, 15, 1, false⟩, ⟨4667, 4675, 1024, 44, 15, 1, false⟩,
   ⟨4675, 4683, 1024, 44, 15, 1, false⟩, ⟨4683, 4691, 1024, 44, 15, 1, false⟩,
   ⟨4691, 4699, 1024, 44, 15, 1, false⟩, ⟨4699, 4707, 1024, 44, 15, 1, false⟩,
   ⟨4707, 4715, 1024, 44, 15, 1, false⟩, ⟨4715, 4723, 1024, 44, 15, 1, false⟩,
   ⟨4723, 4731, 1024, 44, 15, 1, false⟩, ⟨4731, 4739, 1024, 44, 16, 1, false⟩,
   ⟨4739, 4747, 1024, 44, 16, 1, false⟩, ⟨4747, 4755, 1024, 44, 16, 1, false⟩,
   ⟨4755, 4763, 1024, 44, 16, 1, false⟩, ⟨4763, 4771, 1024, 44, 16, 1, false⟩,
   ⟨4771, 4779, 1024, 44, 16, 1, false⟩, ⟨4779, 4787, 1024, 44, 16, 1, false⟩,
   ⟨4787, 4795, 1024, 44, 16, 1, false⟩, ⟨4795, 4803, 1024, 44, 16, 1, false⟩,
   ⟨4803, 4811, 1024, 44, 16, 1, false⟩, ⟨4811, 4819, 1024, 44, 16, 1, false⟩,
   ⟨4819, 4827, 1024, 44, 16, 1, false⟩, ⟨4827, 4835, 1024, 44, 16, 1, false⟩,
   ⟨4835, 4843, 1024, 44, 16, 1, false⟩, ⟨4843, 4851, 1024, 44, 16, 1, false⟩,
   ⟨4851, 4859, 1024, 44, 16, 1, false⟩, ⟨4859, 4867, 1024, 44, 16, 1, false⟩,
   ⟨4867, 4875, 1024, 44, 16, 1, false⟩, ⟨4875, 4883, 1024, 44, 15, 1, false⟩]
private def m9t09_04bbaba_od2_g0_boxes_c3 : List OddFastBox :=
  [⟨4883, 4891, 1024, 44, 15, 1, false⟩, ⟨4891, 4899, 1024, 44, 15, 1, false⟩,
   ⟨4899, 4907, 1024, 44, 15, 1, false⟩, ⟨4907, 4915, 1024, 44, 15, 1, false⟩,
   ⟨4915, 4923, 1024, 44, 15, 1, false⟩, ⟨4923, 4931, 1024, 44, 15, 1, false⟩,
   ⟨4931, 4939, 1024, 44, 15, 1, false⟩, ⟨4939, 4947, 1024, 44, 15, 1, false⟩,
   ⟨4947, 4955, 1024, 44, 15, 1, false⟩, ⟨4955, 4963, 1024, 44, 15, 1, false⟩,
   ⟨4963, 4971, 1024, 44, 15, 1, false⟩, ⟨4971, 4979, 1024, 44, 15, 1, false⟩,
   ⟨4979, 4987, 1024, 44, 15, 1, false⟩, ⟨4987, 4995, 1024, 44, 14, 1, false⟩,
   ⟨4995, 5003, 1024, 44, 14, 1, false⟩, ⟨5003, 5011, 1024, 44, 14, 1, false⟩,
   ⟨5011, 5019, 1024, 44, 14, 1, false⟩, ⟨5019, 5027, 1024, 44, 14, 1, false⟩,
   ⟨5027, 5035, 1024, 44, 14, 1, false⟩, ⟨5035, 5043, 1024, 44, 14, 1, false⟩,
   ⟨5043, 5051, 1024, 44, 14, 1, false⟩, ⟨5051, 5059, 1024, 44, 14, 1, false⟩,
   ⟨5059, 5067, 1024, 44, 14, 1, false⟩, ⟨5067, 5075, 1024, 44, 14, 1, false⟩,
   ⟨5075, 5083, 1024, 44, 14, 1, false⟩, ⟨5083, 5091, 1024, 44, 14, 1, false⟩,
   ⟨5091, 5099, 1024, 44, 14, 1, false⟩, ⟨5099, 5107, 1024, 44, 14, 1, false⟩,
   ⟨5107, 5115, 1024, 44, 13, 1, false⟩, ⟨5115, 5123, 1024, 44, 13, 1, false⟩,
   ⟨5123, 5131, 1024, 43, 13, 1, false⟩, ⟨5131, 5139, 1024, 43, 13, 1, false⟩,
   ⟨5139, 5147, 1024, 43, 13, 1, false⟩, ⟨5147, 5155, 1024, 43, 13, 1, false⟩,
   ⟨5155, 5163, 1024, 43, 13, 1, false⟩, ⟨5163, 5171, 1024, 43, 13, 1, false⟩,
   ⟨5171, 5179, 1024, 43, 13, 1, false⟩, ⟨5179, 5187, 1024, 43, 13, 1, false⟩,
   ⟨5187, 5203, 1024, 43, 15, 1, false⟩, ⟨5203, 5219, 1024, 43, 15, 1, false⟩,
   ⟨5219, 5235, 1024, 43, 15, 1, false⟩, ⟨5235, 5251, 1024, 43, 14, 1, false⟩,
   ⟨5251, 5267, 1024, 43, 14, 1, false⟩, ⟨5267, 5283, 1024, 43, 14, 1, false⟩,
   ⟨5283, 5299, 1024, 43, 14, 1, false⟩, ⟨5299, 5315, 1024, 43, 14, 1, false⟩,
   ⟨5315, 5331, 1024, 43, 13, 1, false⟩, ⟨5331, 5347, 1024, 43, 13, 1, false⟩,
   ⟨5347, 5363, 1024, 43, 13, 1, false⟩, ⟨5363, 5377, 1024, 43, 13, 1, false⟩,
   ⟨5377, 5391, 1024, 43, 13, 1, false⟩]
private def m9t09_04bbaba_od2_g0_boxes : List OddFastBox :=
  m9t09_04bbaba_od2_g0_boxes_c0 ++ m9t09_04bbaba_od2_g0_boxes_c1 ++
  m9t09_04bbaba_od2_g0_boxes_c2 ++ m9t09_04bbaba_od2_g0_boxes_c3
private theorem m9t09_04bbaba_od2_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 2 48 1 5391 1024
      4207 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 2 48 1 5391 1024
      3871 1024 (m9t09_04bbaba_od2_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_59 <|
  hr
private theorem m9t09_04bbaba_od2_g0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 2 48 1 5391 1024
      4403 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 2 48 1 5391 1024
      4207 1024 (m9t09_04bbaba_od2_g0_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_83 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_84 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_85 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_86 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_87 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_88 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_89 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_90 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_91 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_92 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_93 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_94 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_95 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_96 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_97 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_98 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_99 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_100 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_101 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_102 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_103 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_104 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_105 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_106 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_107 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_108 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_109 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_110 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_111 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_112 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_113 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_114 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_115 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_116 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_117 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_118 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_119 <|
  hr
private theorem m9t09_04bbaba_od2_g0_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 2 48 1 5391 1024
      4883 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 2 48 1 5391 1024
      4403 1024 (m9t09_04bbaba_od2_g0_boxes_c2 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_120 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_121 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_122 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_123 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_124 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_125 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_126 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_127 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_128 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_129 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_130 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_131 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_132 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_133 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_134 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_135 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_136 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_137 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_138 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_139 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_140 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_141 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_142 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_143 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_144 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_145 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_146 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_147 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_148 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_149 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_150 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_151 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_152 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_153 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_154 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_155 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_156 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_157 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_158 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_159 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_160 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_161 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_162 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_163 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_164 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_165 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_166 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_167 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_168 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_169 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_170 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_171 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_172 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_173 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_174 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_175 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_176 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_177 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_178 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_179 <|
  hr
private theorem m9t09_04bbaba_od2_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 2 48 1 5391 1024
      4883 1024 m9t09_04bbaba_od2_g0_boxes_c3 = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_180 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_181 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_182 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_183 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_184 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_185 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_186 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_187 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_188 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_189 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_190 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_191 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_192 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_193 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_194 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_195 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_196 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_197 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_198 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_199 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_200 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_201 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_202 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_203 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_204 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_205 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_206 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_207 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_208 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_209 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_210 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_211 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_212 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_213 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_214 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_215 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_216 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_217 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_218 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_219 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_220 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_221 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_222 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_223 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_224 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_225 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_226 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_227 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_228 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_229 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od2_g0_230 <|
  checkOddSegFast_nil (by decide)
private theorem m9t09_04bbaba_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 2 48 1 5391 1024
      3871 1024 m9t09_04bbaba_od2_g0_boxes = true :=
  m9t09_04bbaba_od2_g0_ok_s0 <|
  m9t09_04bbaba_od2_g0_ok_s1 <|
  m9t09_04bbaba_od2_g0_ok_s2 <|
  m9t09_04bbaba_od2_g0_ok_last

private theorem m9t09_04bbaba_od2_g0 :
    OnRect 4135 4136 11200 11201 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t09_04bbaba_alpha 48 1 2
        3871 1024 5391 1024) :=
  m9t09_04bbaba_gOddSeg 2 3871 1024 (by decide) 5391 1024 (by decide)
    m9t09_04bbaba_od2_g0_boxes rfl m9t09_04bbaba_od2_g0_ok

private theorem m9t09_04bbaba_od3_g0_0 :
    m9t09_04bbaba_odBoxOk 3
      ⟨512, 513, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od3_g0_1 :
    m9t09_04bbaba_odBoxOk 3
      ⟨513, 514, 128, 44, 12, 1, true⟩ = true := by
  decide +kernel
private def m9t09_04bbaba_od3_g0_boxes : List OddFastBox :=
  [⟨512, 513, 128, 44, 15, 1, true⟩, ⟨513, 514, 128, 44, 12, 1, true⟩]
private theorem m9t09_04bbaba_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 3 48 1 514 128 512 128 m9t09_04bbaba_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od3_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m9t09_04bbaba_od3_g0 :
    OnRect 4135 4136 11200 11201 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t09_04bbaba_alpha 48 1 3
        512 128 514 128) :=
  m9t09_04bbaba_gOddSeg 3 512 128 (by decide) 514 128 (by decide)
    m9t09_04bbaba_od3_g0_boxes rfl m9t09_04bbaba_od3_g0_ok

private theorem m9t09_04bbaba_od3_g1_0 :
    m9t09_04bbaba_odBoxOk 3
      ⟨2362, 2369, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od3_g1_1 :
    m9t09_04bbaba_odBoxOk 3
      ⟨2369, 2376, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od3_g1_2 :
    m9t09_04bbaba_odBoxOk 3
      ⟨4752, 4759, 1024, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od3_g1_3 :
    m9t09_04bbaba_odBoxOk 3
      ⟨4759, 4766, 1024, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od3_g1_4 :
    m9t09_04bbaba_odBoxOk 3
      ⟨4766, 4773, 1024, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od3_g1_5 :
    m9t09_04bbaba_odBoxOk 3
      ⟨4773, 4780, 1024, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od3_g1_6 :
    m9t09_04bbaba_odBoxOk 3
      ⟨2390, 2397, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od3_g1_7 :
    m9t09_04bbaba_odBoxOk 3
      ⟨2397, 2404, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od3_g1_8 :
    m9t09_04bbaba_odBoxOk 3
      ⟨2404, 2411, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od3_g1_9 :
    m9t09_04bbaba_odBoxOk 3
      ⟨2411, 2418, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t09_04bbaba_od3_g1_boxes : List OddFastBox :=
  [⟨2362, 2369, 512, 44, 14, 1, false⟩, ⟨2369, 2376, 512, 44, 16, 1, false⟩,
   ⟨4752, 4759, 1024, 50, 13, 1, false⟩, ⟨4759, 4766, 1024, 50, 13, 1, false⟩,
   ⟨4766, 4773, 1024, 50, 13, 1, false⟩, ⟨4773, 4780, 1024, 50, 13, 1, false⟩,
   ⟨2390, 2397, 512, 44, 16, 1, false⟩, ⟨2397, 2404, 512, 44, 14, 1, false⟩,
   ⟨2404, 2411, 512, 44, 14, 1, false⟩, ⟨2411, 2418, 512, 44, 13, 1, false⟩]
private theorem m9t09_04bbaba_od3_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 3 48 1 2418 512 2362 512 m9t09_04bbaba_od3_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od3_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od3_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od3_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od3_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od3_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od3_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od3_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od3_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od3_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od3_g1_9 <|
  checkOddSegFast_nil (by decide)

private theorem m9t09_04bbaba_od3_g1 :
    OnRect 4135 4136 11200 11201 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t09_04bbaba_alpha 48 1 3
        2362 512 2418 512) :=
  m9t09_04bbaba_gOddSeg 3 2362 512 (by decide) 2418 512 (by decide)
    m9t09_04bbaba_od3_g1_boxes rfl m9t09_04bbaba_od3_g1_ok

private theorem m9t09_04bbaba_od4_g0_0 :
    m9t09_04bbaba_odBoxOk 4
      ⟨6195, 6207, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_g0_1 :
    m9t09_04bbaba_odBoxOk 4
      ⟨6207, 6213, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_g0_2 :
    m9t09_04bbaba_odBoxOk 4
      ⟨6213, 6219, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_g0_3 :
    m9t09_04bbaba_odBoxOk 4
      ⟨6219, 6225, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_g0_4 :
    m9t09_04bbaba_odBoxOk 4
      ⟨6225, 6231, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_g0_5 :
    m9t09_04bbaba_odBoxOk 4
      ⟨6231, 6237, 1024, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_g0_6 :
    m9t09_04bbaba_odBoxOk 4
      ⟨6237, 6240, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_g0_7 :
    m9t09_04bbaba_odBoxOk 4
      ⟨3120, 3123, 512, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_g0_8 :
    m9t09_04bbaba_odBoxOk 4
      ⟨3123, 3126, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_g0_9 :
    m9t09_04bbaba_odBoxOk 4
      ⟨3126, 3129, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_g0_10 :
    m9t09_04bbaba_odBoxOk 4
      ⟨3129, 3132, 512, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_g0_11 :
    m9t09_04bbaba_odBoxOk 4
      ⟨1566, 1569, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od4_g0_12 :
    m9t09_04bbaba_odBoxOk 4
      ⟨6276, 6291, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private def m9t09_04bbaba_od4_g0_boxes : List OddFastBox :=
  [⟨6195, 6207, 1024, 42, 14, 1, false⟩, ⟨6207, 6213, 1024, 48, 13, 1, false⟩,
   ⟨6213, 6219, 1024, 48, 13, 1, false⟩, ⟨6219, 6225, 1024, 48, 14, 1, false⟩,
   ⟨6225, 6231, 1024, 48, 15, 1, false⟩, ⟨6231, 6237, 1024, 48, 17, 1, false⟩,
   ⟨6237, 6240, 1024, 48, 14, 1, false⟩, ⟨3120, 3123, 512, 48, 17, 1, false⟩,
   ⟨3123, 3126, 512, 48, 15, 1, false⟩, ⟨3126, 3129, 512, 48, 14, 1, false⟩,
   ⟨3129, 3132, 512, 48, 13, 1, false⟩, ⟨1566, 1569, 256, 42, 15, 1, false⟩,
   ⟨6276, 6291, 1024, 42, 15, 1, false⟩]
private theorem m9t09_04bbaba_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 4 48 1 6291 1024 6195 1024 m9t09_04bbaba_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od4_g0_12 <|
  checkOddSegFast_nil (by decide)

private theorem m9t09_04bbaba_od4_g0 :
    OnRect 4135 4136 11200 11201 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t09_04bbaba_alpha 48 1 4
        6195 1024 6291 1024) :=
  m9t09_04bbaba_gOddSeg 4 6195 1024 (by decide) 6291 1024 (by decide)
    m9t09_04bbaba_od4_g0_boxes rfl m9t09_04bbaba_od4_g0_ok

private theorem m9t09_04bbaba_od5_g0_0 :
    m9t09_04bbaba_odBoxOk 5
      ⟨13242, 13259, 2048, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_1 :
    m9t09_04bbaba_odBoxOk 5
      ⟨13259, 13276, 2048, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_2 :
    m9t09_04bbaba_odBoxOk 5
      ⟨13276, 13293, 2048, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_3 :
    m9t09_04bbaba_odBoxOk 5
      ⟨13293, 13310, 2048, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_4 :
    m9t09_04bbaba_odBoxOk 5
      ⟨13310, 13327, 2048, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_5 :
    m9t09_04bbaba_odBoxOk 5
      ⟨26654, 26671, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_6 :
    m9t09_04bbaba_odBoxOk 5
      ⟨26671, 26688, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_7 :
    m9t09_04bbaba_odBoxOk 5
      ⟨26688, 26705, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_8 :
    m9t09_04bbaba_odBoxOk 5
      ⟨26705, 26722, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_9 :
    m9t09_04bbaba_odBoxOk 5
      ⟨26722, 26739, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_10 :
    m9t09_04bbaba_odBoxOk 5
      ⟨26739, 26756, 4096, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_11 :
    m9t09_04bbaba_odBoxOk 5
      ⟨26756, 26773, 4096, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_12 :
    m9t09_04bbaba_odBoxOk 5
      ⟨26773, 26790, 4096, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_13 :
    m9t09_04bbaba_odBoxOk 5
      ⟨26790, 26807, 4096, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_14 :
    m9t09_04bbaba_odBoxOk 5
      ⟨26807, 26824, 4096, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_15 :
    m9t09_04bbaba_odBoxOk 5
      ⟨26824, 26841, 4096, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_16 :
    m9t09_04bbaba_odBoxOk 5
      ⟨26841, 26858, 4096, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_17 :
    m9t09_04bbaba_odBoxOk 5
      ⟨26858, 26875, 4096, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_18 :
    m9t09_04bbaba_odBoxOk 5
      ⟨26875, 26892, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_19 :
    m9t09_04bbaba_odBoxOk 5
      ⟨26892, 26909, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_20 :
    m9t09_04bbaba_odBoxOk 5
      ⟨26909, 26926, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_21 :
    m9t09_04bbaba_odBoxOk 5
      ⟨26926, 26943, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_22 :
    m9t09_04bbaba_odBoxOk 5
      ⟨26943, 26960, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_23 :
    m9t09_04bbaba_odBoxOk 5
      ⟨26960, 26977, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_24 :
    m9t09_04bbaba_odBoxOk 5
      ⟨26977, 26994, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_25 :
    m9t09_04bbaba_odBoxOk 5
      ⟨26994, 27011, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_26 :
    m9t09_04bbaba_odBoxOk 5
      ⟨27011, 27045, 4096, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_27 :
    m9t09_04bbaba_odBoxOk 5
      ⟨27045, 27079, 4096, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_28 :
    m9t09_04bbaba_odBoxOk 5
      ⟨27079, 27113, 4096, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_29 :
    m9t09_04bbaba_odBoxOk 5
      ⟨27113, 27147, 4096, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_30 :
    m9t09_04bbaba_odBoxOk 5
      ⟨27147, 27181, 4096, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_31 :
    m9t09_04bbaba_odBoxOk 5
      ⟨27181, 27215, 4096, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_32 :
    m9t09_04bbaba_odBoxOk 5
      ⟨27215, 27249, 4096, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_33 :
    m9t09_04bbaba_odBoxOk 5
      ⟨27249, 27283, 4096, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_34 :
    m9t09_04bbaba_odBoxOk 5
      ⟨27283, 27317, 4096, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_35 :
    m9t09_04bbaba_odBoxOk 5
      ⟨27317, 27351, 4096, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_36 :
    m9t09_04bbaba_odBoxOk 5
      ⟨27351, 27385, 4096, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_37 :
    m9t09_04bbaba_odBoxOk 5
      ⟨27385, 27419, 4096, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_38 :
    m9t09_04bbaba_odBoxOk 5
      ⟨27419, 27453, 4096, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_39 :
    m9t09_04bbaba_odBoxOk 5
      ⟨27453, 27487, 4096, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_40 :
    m9t09_04bbaba_odBoxOk 5
      ⟨27487, 27521, 4096, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g0_41 :
    m9t09_04bbaba_odBoxOk 5
      ⟨27521, 27572, 4096, 42, 14, 1, false⟩ = true := by
  decide +kernel
private def m9t09_04bbaba_od5_g0_boxes : List OddFastBox :=
  [⟨13242, 13259, 2048, 42, 13, 1, true⟩, ⟨13259, 13276, 2048, 42, 13, 1, true⟩,
   ⟨13276, 13293, 2048, 42, 14, 1, true⟩, ⟨13293, 13310, 2048, 42, 14, 1, true⟩,
   ⟨13310, 13327, 2048, 42, 14, 1, true⟩, ⟨26654, 26671, 4096, 48, 14, 1, false⟩,
   ⟨26671, 26688, 4096, 48, 14, 1, false⟩, ⟨26688, 26705, 4096, 48, 14, 1, false⟩,
   ⟨26705, 26722, 4096, 48, 14, 1, false⟩, ⟨26722, 26739, 4096, 48, 14, 1, false⟩,
   ⟨26739, 26756, 4096, 48, 15, 1, false⟩, ⟨26756, 26773, 4096, 48, 15, 1, false⟩,
   ⟨26773, 26790, 4096, 48, 15, 1, false⟩, ⟨26790, 26807, 4096, 48, 15, 1, false⟩,
   ⟨26807, 26824, 4096, 48, 15, 1, false⟩, ⟨26824, 26841, 4096, 48, 15, 1, false⟩,
   ⟨26841, 26858, 4096, 48, 15, 1, false⟩, ⟨26858, 26875, 4096, 48, 15, 1, false⟩,
   ⟨26875, 26892, 4096, 48, 14, 1, false⟩, ⟨26892, 26909, 4096, 48, 14, 1, false⟩,
   ⟨26909, 26926, 4096, 48, 14, 1, false⟩, ⟨26926, 26943, 4096, 48, 14, 1, false⟩,
   ⟨26943, 26960, 4096, 48, 14, 1, false⟩, ⟨26960, 26977, 4096, 48, 14, 1, false⟩,
   ⟨26977, 26994, 4096, 48, 14, 1, false⟩, ⟨26994, 27011, 4096, 48, 14, 1, false⟩,
   ⟨27011, 27045, 4096, 42, 16, 1, false⟩, ⟨27045, 27079, 4096, 42, 15, 1, false⟩,
   ⟨27079, 27113, 4096, 42, 14, 1, false⟩, ⟨27113, 27147, 4096, 42, 14, 1, false⟩,
   ⟨27147, 27181, 4096, 42, 14, 1, false⟩, ⟨27181, 27215, 4096, 42, 14, 1, false⟩,
   ⟨27215, 27249, 4096, 42, 14, 1, false⟩, ⟨27249, 27283, 4096, 42, 13, 1, false⟩,
   ⟨27283, 27317, 4096, 42, 13, 1, false⟩, ⟨27317, 27351, 4096, 42, 13, 1, false⟩,
   ⟨27351, 27385, 4096, 42, 13, 1, false⟩, ⟨27385, 27419, 4096, 42, 13, 1, false⟩,
   ⟨27419, 27453, 4096, 42, 13, 1, false⟩, ⟨27453, 27487, 4096, 42, 13, 1, false⟩,
   ⟨27487, 27521, 4096, 42, 13, 1, false⟩, ⟨27521, 27572, 4096, 42, 14, 1, false⟩]
private theorem m9t09_04bbaba_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 5 48 1 27572 4096 13242 2048 m9t09_04bbaba_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g0_41 <|
  checkOddSegFast_nil (by decide)

private theorem m9t09_04bbaba_od5_g0 :
    OnRect 4135 4136 11200 11201 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t09_04bbaba_alpha 48 1 5
        13242 2048 27572 4096) :=
  m9t09_04bbaba_gOddSeg 5 13242 2048 (by decide) 27572 4096 (by decide)
    m9t09_04bbaba_od5_g0_boxes rfl m9t09_04bbaba_od5_g0_ok

private theorem m9t09_04bbaba_od5_g1_0 :
    m9t09_04bbaba_odBoxOk 5
      ⟨7013, 7028, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g1_1 :
    m9t09_04bbaba_odBoxOk 5
      ⟨7028, 7043, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g1_2 :
    m9t09_04bbaba_odBoxOk 5
      ⟨7043, 7058, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g1_3 :
    m9t09_04bbaba_odBoxOk 5
      ⟨7058, 7073, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g1_4 :
    m9t09_04bbaba_odBoxOk 5
      ⟨7073, 7088, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g1_5 :
    m9t09_04bbaba_odBoxOk 5
      ⟨7088, 7103, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g1_6 :
    m9t09_04bbaba_odBoxOk 5
      ⟨7103, 7118, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g1_7 :
    m9t09_04bbaba_odBoxOk 5
      ⟨7118, 7133, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g1_8 :
    m9t09_04bbaba_odBoxOk 5
      ⟨7133, 7148, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g1_9 :
    m9t09_04bbaba_odBoxOk 5
      ⟨7148, 7163, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g1_10 :
    m9t09_04bbaba_odBoxOk 5
      ⟨7163, 7178, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g1_11 :
    m9t09_04bbaba_odBoxOk 5
      ⟨7178, 7193, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g1_12 :
    m9t09_04bbaba_odBoxOk 5
      ⟨7193, 7208, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g1_13 :
    m9t09_04bbaba_odBoxOk 5
      ⟨7208, 7223, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g1_14 :
    m9t09_04bbaba_odBoxOk 5
      ⟨7223, 7238, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od5_g1_15 :
    m9t09_04bbaba_odBoxOk 5
      ⟨7238, 7253, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t09_04bbaba_od5_g1_boxes : List OddFastBox :=
  [⟨7013, 7028, 1024, 42, 13, 1, false⟩, ⟨7028, 7043, 1024, 42, 13, 1, false⟩,
   ⟨7043, 7058, 1024, 42, 13, 1, false⟩, ⟨7058, 7073, 1024, 42, 13, 1, false⟩,
   ⟨7073, 7088, 1024, 42, 13, 1, false⟩, ⟨7088, 7103, 1024, 42, 13, 1, false⟩,
   ⟨7103, 7118, 1024, 42, 13, 1, false⟩, ⟨7118, 7133, 1024, 42, 13, 1, false⟩,
   ⟨7133, 7148, 1024, 42, 13, 1, false⟩, ⟨7148, 7163, 1024, 42, 13, 1, false⟩,
   ⟨7163, 7178, 1024, 42, 13, 1, false⟩, ⟨7178, 7193, 1024, 41, 13, 1, false⟩,
   ⟨7193, 7208, 1024, 41, 13, 1, false⟩, ⟨7208, 7223, 1024, 41, 13, 1, false⟩,
   ⟨7223, 7238, 1024, 41, 13, 1, false⟩, ⟨7238, 7253, 1024, 41, 12, 1, false⟩]
private theorem m9t09_04bbaba_od5_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 5 48 1 7253 1024 7013 1024 m9t09_04bbaba_od5_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od5_g1_15 <|
  checkOddSegFast_nil (by decide)

private theorem m9t09_04bbaba_od5_g1 :
    OnRect 4135 4136 11200 11201 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t09_04bbaba_alpha 48 1 5
        7013 1024 7253 1024) :=
  m9t09_04bbaba_gOddSeg 5 7013 1024 (by decide) 7253 1024 (by decide)
    m9t09_04bbaba_od5_g1_boxes rfl m9t09_04bbaba_od5_g1_ok

private theorem m9t09_04bbaba_od6_g0_0 :
    m9t09_04bbaba_odBoxOk 6
      ⟨4093, 4097, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od6_g0_1 :
    m9t09_04bbaba_odBoxOk 6
      ⟨4097, 4101, 512, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od6_g0_2 :
    m9t09_04bbaba_odBoxOk 6
      ⟨4101, 4105, 512, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od6_g0_3 :
    m9t09_04bbaba_odBoxOk 6
      ⟨4105, 4109, 512, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od6_g0_4 :
    m9t09_04bbaba_odBoxOk 6
      ⟨4109, 4113, 512, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od6_g0_5 :
    m9t09_04bbaba_odBoxOk 6
      ⟨4113, 4117, 512, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od6_g0_6 :
    m9t09_04bbaba_odBoxOk 6
      ⟨4117, 4121, 512, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaba_od6_g0_7 :
    m9t09_04bbaba_odBoxOk 6
      ⟨4121, 4125, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t09_04bbaba_od6_g0_boxes : List OddFastBox :=
  [⟨4093, 4097, 512, 41, 13, 1, false⟩, ⟨4097, 4101, 512, 40, 13, 1, false⟩,
   ⟨4101, 4105, 512, 40, 13, 1, false⟩, ⟨4105, 4109, 512, 40, 13, 1, false⟩,
   ⟨4109, 4113, 512, 40, 13, 1, false⟩, ⟨4113, 4117, 512, 40, 13, 1, false⟩,
   ⟨4117, 4121, 512, 40, 13, 1, false⟩, ⟨4121, 4125, 512, 40, 12, 1, false⟩]
private theorem m9t09_04bbaba_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg m9t09_04bbaba_pPosCol m9t09_04bbaba_pNegCol
      4135 4136 11200 11201 8000 6 48 1 4125 512 4093 512 m9t09_04bbaba_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od6_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t09_04bbaba_od6_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t09_04bbaba_od6_g0 :
    OnRect 4135 4136 11200 11201 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t09_04bbaba_alpha 48 1 6
        4093 512 4125 512) :=
  m9t09_04bbaba_gOddSeg 6 4093 512 (by decide) 4125 512 (by decide)
    m9t09_04bbaba_od6_g0_boxes rfl m9t09_04bbaba_od6_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
