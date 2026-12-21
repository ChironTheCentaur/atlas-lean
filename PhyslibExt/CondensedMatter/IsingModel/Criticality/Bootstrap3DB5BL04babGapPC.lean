/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL04babCore

/-!
# Tile-level gap boxes for `b5bl_04bab` (windows the parent `pcp017` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b5bl_04bab_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b5bl_04bab_m11 b5bl_04bab_m12 b5bl_04bab_m22
      b5bl_04bab_m11Col b5bl_04bab_m12Col b5bl_04bab_m22Col
      b5bl_04bab_hsI b5bl_04bab_hσI b5bl_04bab_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 82916 82944 221360 221435 160000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b5bl_04bab_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b5bl_04bab_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b5bl_04bab_m11 b5bl_04bab_m12 b5bl_04bab_m22
    b5bl_04bab_m11Col b5bl_04bab_m12Col b5bl_04bab_m22Col
    (by decide) (by decide) (by decide) b5bl_04bab_mat_ok
    b5bl_04bab_m11Col_ok b5bl_04bab_m12Col_ok b5bl_04bab_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b5bl_04bab_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b5bl_04bab_pPos b5bl_04bab_pNeg
      b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 82916 82944 221360 221435 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5bl_04bab_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b5bl_04bab_δ0I.Mem s35_scale
      (((221360 + 221435 - (82916 + 82944) : ℤ) : ℝ) / ((2 * 160000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b5bl_04bab_hδI.Mem s35_scale
      (((221435 - 221360 + (82944 - 82916) : ℤ) : ℝ) / ((2 * 160000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b5bl_04bab_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b5bl_04bab_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b5bl_04bab_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b5bl_04bab_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b5bl_04bab_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b5bl_04bab_psi_ok
    b5bl_04bab_pPosCol_ok b5bl_04bab_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b5bl_04bab_ev2_g0_0 :
    b5bl_04bab_evBoxOk 2
      ⟨768, 769, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_ev2_g0_1 :
    b5bl_04bab_evBoxOk 2
      ⟨769, 771, 256, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_ev2_g0_2 :
    b5bl_04bab_evBoxOk 2
      ⟨771, 772, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private def b5bl_04bab_ev2_g0_boxes : List EvenFastBox :=
  [⟨768, 769, 256, 27, 8, 1⟩, ⟨769, 771, 256, 23, 7, 1⟩, ⟨771, 772, 256, 27, 7, 1⟩]
private theorem b5bl_04bab_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_m11 b5bl_04bab_m12 b5bl_04bab_m22
      b5bl_04bab_m11Col b5bl_04bab_m12Col b5bl_04bab_m22Col
      b5bl_04bab_hsI b5bl_04bab_hσI b5bl_04bab_heI
      2 48 1 772 256 768 256 b5bl_04bab_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b5bl_04bab_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b5bl_04bab_ev2_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) b5bl_04bab_ev2_g0_2 <|
  checkEvenSegFast_nil (by decide)

private theorem b5bl_04bab_ev2_g0 :
    OnRect 82916 82944 221360 221435 160000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b5bl_04bab_alpha 48 1 2
        768 256 772 256) :=
  b5bl_04bab_gEvenSeg 2 768 256 (by decide) 772 256 (by decide)
    b5bl_04bab_ev2_g0_boxes rfl b5bl_04bab_ev2_g0_ok

private theorem b5bl_04bab_od0_g0_0 :
    b5bl_04bab_odBoxOk 0
      ⟨192, 193, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private def b5bl_04bab_od0_g0_boxes : List OddFastBox :=
  [⟨192, 193, 64, 45, 13, 1, false⟩]
private theorem b5bl_04bab_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 0 48 1 193 64 192 64 b5bl_04bab_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b5bl_04bab_od0_g0 :
    OnRect 82916 82944 221360 221435 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5bl_04bab_alpha 48 1 0
        192 64 193 64) :=
  b5bl_04bab_gOddSeg 0 192 64 (by decide) 193 64 (by decide)
    b5bl_04bab_od0_g0_boxes rfl b5bl_04bab_od0_g0_ok

private theorem b5bl_04bab_od0_g1_0 :
    b5bl_04bab_odBoxOk 0
      ⟨7467, 7479, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od0_g1_1 :
    b5bl_04bab_odBoxOk 0
      ⟨7479, 7491, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od0_g1_2 :
    b5bl_04bab_odBoxOk 0
      ⟨7491, 7503, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od0_g1_3 :
    b5bl_04bab_odBoxOk 0
      ⟨7503, 7515, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private def b5bl_04bab_od0_g1_boxes : List OddFastBox :=
  [⟨7467, 7479, 1024, 41, 11, 1, false⟩, ⟨7479, 7491, 1024, 41, 11, 1, false⟩,
   ⟨7491, 7503, 1024, 41, 11, 1, false⟩, ⟨7503, 7515, 1024, 41, 11, 1, false⟩]
private theorem b5bl_04bab_od0_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 0 48 1 7515 1024 7467 1024 b5bl_04bab_od0_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od0_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od0_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od0_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od0_g1_3 <|
  checkOddSegFast_nil (by decide)

private theorem b5bl_04bab_od0_g1 :
    OnRect 82916 82944 221360 221435 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5bl_04bab_alpha 48 1 0
        7467 1024 7515 1024) :=
  b5bl_04bab_gOddSeg 0 7467 1024 (by decide) 7515 1024 (by decide)
    b5bl_04bab_od0_g1_boxes rfl b5bl_04bab_od0_g1_ok

private theorem b5bl_04bab_od1_g0_0 :
    b5bl_04bab_odBoxOk 1
      ⟨128, 129, 64, 46, 15, 1, true⟩ = true := by
  decide +kernel
private def b5bl_04bab_od1_g0_boxes : List OddFastBox :=
  [⟨128, 129, 64, 46, 15, 1, true⟩]
private theorem b5bl_04bab_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 1 48 1 129 64 128 64 b5bl_04bab_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od1_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b5bl_04bab_od1_g0 :
    OnRect 82916 82944 221360 221435 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5bl_04bab_alpha 48 1 1
        128 64 129 64) :=
  b5bl_04bab_gOddSeg 1 128 64 (by decide) 129 64 (by decide)
    b5bl_04bab_od1_g0_boxes rfl b5bl_04bab_od1_g0_ok

private theorem b5bl_04bab_od2_g0_0 :
    b5bl_04bab_odBoxOk 2
      ⟨3711, 3727, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_1 :
    b5bl_04bab_odBoxOk 2
      ⟨3727, 3743, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_2 :
    b5bl_04bab_odBoxOk 2
      ⟨3743, 3759, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_3 :
    b5bl_04bab_odBoxOk 2
      ⟨3759, 3775, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_4 :
    b5bl_04bab_odBoxOk 2
      ⟨3775, 3791, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_5 :
    b5bl_04bab_odBoxOk 2
      ⟨3791, 3807, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_6 :
    b5bl_04bab_odBoxOk 2
      ⟨3807, 3823, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_7 :
    b5bl_04bab_odBoxOk 2
      ⟨3823, 3839, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_8 :
    b5bl_04bab_odBoxOk 2
      ⟨3839, 3855, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_9 :
    b5bl_04bab_odBoxOk 2
      ⟨3855, 3871, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_10 :
    b5bl_04bab_odBoxOk 2
      ⟨3871, 3887, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_11 :
    b5bl_04bab_odBoxOk 2
      ⟨3887, 3903, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_12 :
    b5bl_04bab_odBoxOk 2
      ⟨3903, 3919, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_13 :
    b5bl_04bab_odBoxOk 2
      ⟨3919, 3935, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_14 :
    b5bl_04bab_odBoxOk 2
      ⟨3935, 3951, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_15 :
    b5bl_04bab_odBoxOk 2
      ⟨3951, 3967, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_16 :
    b5bl_04bab_odBoxOk 2
      ⟨3967, 3983, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_17 :
    b5bl_04bab_odBoxOk 2
      ⟨3983, 3999, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_18 :
    b5bl_04bab_odBoxOk 2
      ⟨3999, 4015, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_19 :
    b5bl_04bab_odBoxOk 2
      ⟨4015, 4031, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_20 :
    b5bl_04bab_odBoxOk 2
      ⟨4031, 4047, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_21 :
    b5bl_04bab_odBoxOk 2
      ⟨4047, 4063, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_22 :
    b5bl_04bab_odBoxOk 2
      ⟨4063, 4079, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_23 :
    b5bl_04bab_odBoxOk 2
      ⟨4079, 4095, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_24 :
    b5bl_04bab_odBoxOk 2
      ⟨4095, 4111, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_25 :
    b5bl_04bab_odBoxOk 2
      ⟨4111, 4127, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_26 :
    b5bl_04bab_odBoxOk 2
      ⟨4127, 4143, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_27 :
    b5bl_04bab_odBoxOk 2
      ⟨4143, 4159, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_28 :
    b5bl_04bab_odBoxOk 2
      ⟨4159, 4175, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_29 :
    b5bl_04bab_odBoxOk 2
      ⟨4175, 4191, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_30 :
    b5bl_04bab_odBoxOk 2
      ⟨4191, 4207, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_31 :
    b5bl_04bab_odBoxOk 2
      ⟨4207, 4223, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_32 :
    b5bl_04bab_odBoxOk 2
      ⟨4223, 4239, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_33 :
    b5bl_04bab_odBoxOk 2
      ⟨4239, 4255, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_34 :
    b5bl_04bab_odBoxOk 2
      ⟨4255, 4271, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_35 :
    b5bl_04bab_odBoxOk 2
      ⟨4271, 4287, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_36 :
    b5bl_04bab_odBoxOk 2
      ⟨4287, 4303, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_37 :
    b5bl_04bab_odBoxOk 2
      ⟨4303, 4319, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_38 :
    b5bl_04bab_odBoxOk 2
      ⟨4319, 4335, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_39 :
    b5bl_04bab_odBoxOk 2
      ⟨4335, 4351, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_40 :
    b5bl_04bab_odBoxOk 2
      ⟨4351, 4367, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_41 :
    b5bl_04bab_odBoxOk 2
      ⟨4367, 4375, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_42 :
    b5bl_04bab_odBoxOk 2
      ⟨4375, 4383, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_43 :
    b5bl_04bab_odBoxOk 2
      ⟨4383, 4391, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_44 :
    b5bl_04bab_odBoxOk 2
      ⟨4391, 4399, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_45 :
    b5bl_04bab_odBoxOk 2
      ⟨4399, 4407, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_46 :
    b5bl_04bab_odBoxOk 2
      ⟨4407, 4415, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_47 :
    b5bl_04bab_odBoxOk 2
      ⟨4415, 4423, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_48 :
    b5bl_04bab_odBoxOk 2
      ⟨4423, 4431, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_49 :
    b5bl_04bab_odBoxOk 2
      ⟨4431, 4439, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_50 :
    b5bl_04bab_odBoxOk 2
      ⟨4439, 4447, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_51 :
    b5bl_04bab_odBoxOk 2
      ⟨4447, 4455, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_52 :
    b5bl_04bab_odBoxOk 2
      ⟨4455, 4463, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_53 :
    b5bl_04bab_odBoxOk 2
      ⟨4463, 4471, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_54 :
    b5bl_04bab_odBoxOk 2
      ⟨4471, 4479, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_55 :
    b5bl_04bab_odBoxOk 2
      ⟨4479, 4487, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_56 :
    b5bl_04bab_odBoxOk 2
      ⟨4487, 4495, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_57 :
    b5bl_04bab_odBoxOk 2
      ⟨4495, 4503, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_58 :
    b5bl_04bab_odBoxOk 2
      ⟨4503, 4511, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_59 :
    b5bl_04bab_odBoxOk 2
      ⟨4511, 4519, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_60 :
    b5bl_04bab_odBoxOk 2
      ⟨4519, 4527, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_61 :
    b5bl_04bab_odBoxOk 2
      ⟨4527, 4535, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_62 :
    b5bl_04bab_odBoxOk 2
      ⟨4535, 4543, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_63 :
    b5bl_04bab_odBoxOk 2
      ⟨4543, 4551, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_64 :
    b5bl_04bab_odBoxOk 2
      ⟨4551, 4559, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_65 :
    b5bl_04bab_odBoxOk 2
      ⟨4559, 4567, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_66 :
    b5bl_04bab_odBoxOk 2
      ⟨4567, 4575, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_67 :
    b5bl_04bab_odBoxOk 2
      ⟨4575, 4583, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_68 :
    b5bl_04bab_odBoxOk 2
      ⟨4583, 4591, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_69 :
    b5bl_04bab_odBoxOk 2
      ⟨4591, 4599, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_70 :
    b5bl_04bab_odBoxOk 2
      ⟨4599, 4607, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_71 :
    b5bl_04bab_odBoxOk 2
      ⟨4607, 4615, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_72 :
    b5bl_04bab_odBoxOk 2
      ⟨4615, 4623, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_73 :
    b5bl_04bab_odBoxOk 2
      ⟨4623, 4631, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_74 :
    b5bl_04bab_odBoxOk 2
      ⟨4631, 4639, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_75 :
    b5bl_04bab_odBoxOk 2
      ⟨4639, 4647, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_76 :
    b5bl_04bab_odBoxOk 2
      ⟨4647, 4655, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_77 :
    b5bl_04bab_odBoxOk 2
      ⟨4655, 4663, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_78 :
    b5bl_04bab_odBoxOk 2
      ⟨4663, 4671, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_79 :
    b5bl_04bab_odBoxOk 2
      ⟨4671, 4679, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_80 :
    b5bl_04bab_odBoxOk 2
      ⟨4679, 4687, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_81 :
    b5bl_04bab_odBoxOk 2
      ⟨4687, 4695, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_82 :
    b5bl_04bab_odBoxOk 2
      ⟨4695, 4703, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_83 :
    b5bl_04bab_odBoxOk 2
      ⟨4703, 4711, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_84 :
    b5bl_04bab_odBoxOk 2
      ⟨4711, 4719, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_85 :
    b5bl_04bab_odBoxOk 2
      ⟨4719, 4727, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_86 :
    b5bl_04bab_odBoxOk 2
      ⟨4727, 4735, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_87 :
    b5bl_04bab_odBoxOk 2
      ⟨4735, 4743, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_88 :
    b5bl_04bab_odBoxOk 2
      ⟨4743, 4751, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_89 :
    b5bl_04bab_odBoxOk 2
      ⟨4751, 4759, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_90 :
    b5bl_04bab_odBoxOk 2
      ⟨4759, 4767, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_91 :
    b5bl_04bab_odBoxOk 2
      ⟨4767, 4775, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_92 :
    b5bl_04bab_odBoxOk 2
      ⟨4775, 4783, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_93 :
    b5bl_04bab_odBoxOk 2
      ⟨4783, 4791, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_94 :
    b5bl_04bab_odBoxOk 2
      ⟨4791, 4799, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_95 :
    b5bl_04bab_odBoxOk 2
      ⟨4799, 4807, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_96 :
    b5bl_04bab_odBoxOk 2
      ⟨4807, 4815, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_97 :
    b5bl_04bab_odBoxOk 2
      ⟨4815, 4831, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_98 :
    b5bl_04bab_odBoxOk 2
      ⟨4831, 4847, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_99 :
    b5bl_04bab_odBoxOk 2
      ⟨4847, 4863, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_100 :
    b5bl_04bab_odBoxOk 2
      ⟨4863, 4879, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_101 :
    b5bl_04bab_odBoxOk 2
      ⟨4879, 4895, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_102 :
    b5bl_04bab_odBoxOk 2
      ⟨4895, 4911, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_103 :
    b5bl_04bab_odBoxOk 2
      ⟨4911, 4927, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_104 :
    b5bl_04bab_odBoxOk 2
      ⟨4927, 4943, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_105 :
    b5bl_04bab_odBoxOk 2
      ⟨4943, 4959, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_106 :
    b5bl_04bab_odBoxOk 2
      ⟨4959, 4975, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_107 :
    b5bl_04bab_odBoxOk 2
      ⟨4975, 4991, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_108 :
    b5bl_04bab_odBoxOk 2
      ⟨4991, 5007, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_109 :
    b5bl_04bab_odBoxOk 2
      ⟨5007, 5023, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_110 :
    b5bl_04bab_odBoxOk 2
      ⟨5023, 5039, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_111 :
    b5bl_04bab_odBoxOk 2
      ⟨5039, 5055, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_112 :
    b5bl_04bab_odBoxOk 2
      ⟨5055, 5071, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_113 :
    b5bl_04bab_odBoxOk 2
      ⟨5071, 5087, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_114 :
    b5bl_04bab_odBoxOk 2
      ⟨5087, 5103, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_115 :
    b5bl_04bab_odBoxOk 2
      ⟨5103, 5119, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_116 :
    b5bl_04bab_odBoxOk 2
      ⟨5119, 5135, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_117 :
    b5bl_04bab_odBoxOk 2
      ⟨5135, 5151, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_118 :
    b5bl_04bab_odBoxOk 2
      ⟨5151, 5167, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_g0_119 :
    b5bl_04bab_odBoxOk 2
      ⟨5167, 5183, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private def b5bl_04bab_od2_g0_boxes_c0 : List OddFastBox :=
  [⟨3711, 3727, 1024, 45, 12, 1, false⟩, ⟨3727, 3743, 1024, 45, 12, 1, false⟩,
   ⟨3743, 3759, 1024, 45, 12, 1, false⟩, ⟨3759, 3775, 1024, 45, 12, 1, false⟩,
   ⟨3775, 3791, 1024, 45, 12, 1, false⟩, ⟨3791, 3807, 1024, 45, 12, 1, false⟩,
   ⟨3807, 3823, 1024, 45, 13, 1, false⟩, ⟨3823, 3839, 1024, 45, 13, 1, false⟩,
   ⟨3839, 3855, 1024, 45, 13, 1, false⟩, ⟨3855, 3871, 1024, 45, 13, 1, false⟩,
   ⟨3871, 3887, 1024, 45, 13, 1, false⟩, ⟨3887, 3903, 1024, 45, 13, 1, false⟩,
   ⟨3903, 3919, 1024, 45, 14, 1, false⟩, ⟨3919, 3935, 1024, 45, 14, 1, false⟩,
   ⟨3935, 3951, 1024, 45, 14, 1, false⟩, ⟨3951, 3967, 1024, 45, 14, 1, false⟩,
   ⟨3967, 3983, 1024, 45, 14, 1, false⟩, ⟨3983, 3999, 1024, 45, 14, 1, false⟩,
   ⟨3999, 4015, 1024, 45, 14, 1, false⟩, ⟨4015, 4031, 1024, 45, 14, 1, false⟩,
   ⟨4031, 4047, 1024, 45, 14, 1, false⟩, ⟨4047, 4063, 1024, 45, 14, 1, false⟩,
   ⟨4063, 4079, 1024, 45, 14, 1, false⟩, ⟨4079, 4095, 1024, 45, 14, 1, false⟩,
   ⟨4095, 4111, 1024, 45, 14, 1, false⟩, ⟨4111, 4127, 1024, 44, 14, 1, false⟩,
   ⟨4127, 4143, 1024, 44, 14, 1, false⟩, ⟨4143, 4159, 1024, 44, 14, 1, false⟩,
   ⟨4159, 4175, 1024, 44, 14, 1, false⟩, ⟨4175, 4191, 1024, 44, 14, 1, false⟩,
   ⟨4191, 4207, 1024, 44, 14, 1, false⟩, ⟨4207, 4223, 1024, 44, 14, 1, false⟩,
   ⟨4223, 4239, 1024, 44, 14, 1, false⟩, ⟨4239, 4255, 1024, 44, 14, 1, false⟩,
   ⟨4255, 4271, 1024, 44, 14, 1, false⟩, ⟨4271, 4287, 1024, 44, 14, 1, false⟩,
   ⟨4287, 4303, 1024, 44, 14, 1, false⟩, ⟨4303, 4319, 1024, 44, 15, 1, false⟩,
   ⟨4319, 4335, 1024, 44, 15, 1, false⟩, ⟨4335, 4351, 1024, 44, 15, 1, false⟩,
   ⟨4351, 4367, 1024, 44, 16, 1, false⟩, ⟨4367, 4375, 1024, 44, 13, 1, false⟩,
   ⟨4375, 4383, 1024, 44, 13, 1, false⟩, ⟨4383, 4391, 1024, 44, 13, 1, false⟩,
   ⟨4391, 4399, 1024, 44, 13, 1, false⟩, ⟨4399, 4407, 1024, 44, 13, 1, false⟩,
   ⟨4407, 4415, 1024, 44, 13, 1, false⟩, ⟨4415, 4423, 1024, 44, 13, 1, false⟩,
   ⟨4423, 4431, 1024, 44, 13, 1, false⟩, ⟨4431, 4439, 1024, 44, 13, 1, false⟩,
   ⟨4439, 4447, 1024, 44, 13, 1, false⟩, ⟨4447, 4455, 1024, 44, 13, 1, false⟩,
   ⟨4455, 4463, 1024, 44, 13, 1, false⟩, ⟨4463, 4471, 1024, 44, 13, 1, false⟩,
   ⟨4471, 4479, 1024, 44, 13, 1, false⟩, ⟨4479, 4487, 1024, 44, 14, 1, false⟩,
   ⟨4487, 4495, 1024, 44, 14, 1, false⟩, ⟨4495, 4503, 1024, 44, 14, 1, false⟩,
   ⟨4503, 4511, 1024, 44, 14, 1, false⟩, ⟨4511, 4519, 1024, 44, 14, 1, false⟩]
private def b5bl_04bab_od2_g0_boxes_c1 : List OddFastBox :=
  [⟨4519, 4527, 1024, 44, 14, 1, false⟩, ⟨4527, 4535, 1024, 44, 14, 1, false⟩,
   ⟨4535, 4543, 1024, 44, 14, 1, false⟩, ⟨4543, 4551, 1024, 44, 15, 1, false⟩,
   ⟨4551, 4559, 1024, 44, 15, 1, false⟩, ⟨4559, 4567, 1024, 44, 15, 1, false⟩,
   ⟨4567, 4575, 1024, 44, 15, 1, false⟩, ⟨4575, 4583, 1024, 44, 15, 1, false⟩,
   ⟨4583, 4591, 1024, 44, 15, 1, false⟩, ⟨4591, 4599, 1024, 44, 15, 1, false⟩,
   ⟨4599, 4607, 1024, 44, 15, 1, false⟩, ⟨4607, 4615, 1024, 44, 15, 1, false⟩,
   ⟨4615, 4623, 1024, 44, 15, 1, false⟩, ⟨4623, 4631, 1024, 44, 15, 1, false⟩,
   ⟨4631, 4639, 1024, 44, 15, 1, false⟩, ⟨4639, 4647, 1024, 44, 15, 1, false⟩,
   ⟨4647, 4655, 1024, 44, 15, 1, false⟩, ⟨4655, 4663, 1024, 44, 15, 1, false⟩,
   ⟨4663, 4671, 1024, 44, 15, 1, false⟩, ⟨4671, 4679, 1024, 44, 15, 1, false⟩,
   ⟨4679, 4687, 1024, 44, 15, 1, false⟩, ⟨4687, 4695, 1024, 44, 14, 1, false⟩,
   ⟨4695, 4703, 1024, 44, 14, 1, false⟩, ⟨4703, 4711, 1024, 44, 14, 1, false⟩,
   ⟨4711, 4719, 1024, 44, 14, 1, false⟩, ⟨4719, 4727, 1024, 44, 14, 1, false⟩,
   ⟨4727, 4735, 1024, 44, 14, 1, false⟩, ⟨4735, 4743, 1024, 44, 13, 1, false⟩,
   ⟨4743, 4751, 1024, 44, 13, 1, false⟩, ⟨4751, 4759, 1024, 44, 13, 1, false⟩,
   ⟨4759, 4767, 1024, 44, 13, 1, false⟩, ⟨4767, 4775, 1024, 44, 13, 1, false⟩,
   ⟨4775, 4783, 1024, 44, 13, 1, false⟩, ⟨4783, 4791, 1024, 44, 13, 1, false⟩,
   ⟨4791, 4799, 1024, 44, 13, 1, false⟩, ⟨4799, 4807, 1024, 44, 13, 1, false⟩,
   ⟨4807, 4815, 1024, 44, 13, 1, false⟩, ⟨4815, 4831, 1024, 44, 15, 1, false⟩,
   ⟨4831, 4847, 1024, 44, 14, 1, false⟩, ⟨4847, 4863, 1024, 44, 14, 1, false⟩,
   ⟨4863, 4879, 1024, 44, 13, 1, false⟩, ⟨4879, 4895, 1024, 44, 13, 1, false⟩,
   ⟨4895, 4911, 1024, 44, 13, 1, false⟩, ⟨4911, 4927, 1024, 44, 13, 1, false⟩,
   ⟨4927, 4943, 1024, 44, 13, 1, false⟩, ⟨4943, 4959, 1024, 44, 12, 1, false⟩,
   ⟨4959, 4975, 1024, 44, 12, 1, false⟩, ⟨4975, 4991, 1024, 44, 12, 1, false⟩,
   ⟨4991, 5007, 1024, 44, 12, 1, false⟩, ⟨5007, 5023, 1024, 44, 12, 1, false⟩,
   ⟨5023, 5039, 1024, 44, 12, 1, false⟩, ⟨5039, 5055, 1024, 44, 12, 1, false⟩,
   ⟨5055, 5071, 1024, 44, 12, 1, false⟩, ⟨5071, 5087, 1024, 44, 11, 1, false⟩,
   ⟨5087, 5103, 1024, 44, 11, 1, false⟩, ⟨5103, 5119, 1024, 44, 11, 1, false⟩,
   ⟨5119, 5135, 1024, 44, 11, 1, false⟩, ⟨5135, 5151, 1024, 43, 11, 1, false⟩,
   ⟨5151, 5167, 1024, 43, 11, 1, false⟩, ⟨5167, 5183, 1024, 43, 11, 1, false⟩]
private def b5bl_04bab_od2_g0_boxes : List OddFastBox :=
  b5bl_04bab_od2_g0_boxes_c0 ++ b5bl_04bab_od2_g0_boxes_c1
private theorem b5bl_04bab_od2_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 2 48 1 5183 1024
      4519 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 2 48 1 5183 1024
      3711 1024 (b5bl_04bab_od2_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_59 <|
  hr
private theorem b5bl_04bab_od2_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 2 48 1 5183 1024
      4519 1024 b5bl_04bab_od2_g0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_83 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_84 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_85 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_86 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_87 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_88 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_89 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_90 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_91 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_92 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_93 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_94 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_95 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_96 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_97 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_98 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_99 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_100 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_101 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_102 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_103 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_104 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_105 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_106 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_107 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_108 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_109 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_110 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_111 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_112 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_113 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_114 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_115 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_116 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_117 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_118 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od2_g0_119 <|
  checkOddSegFast_nil (by decide)
private theorem b5bl_04bab_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 2 48 1 5183 1024
      3711 1024 b5bl_04bab_od2_g0_boxes = true :=
  b5bl_04bab_od2_g0_ok_s0 <|
  b5bl_04bab_od2_g0_ok_last

private theorem b5bl_04bab_od2_g0 :
    OnRect 82916 82944 221360 221435 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5bl_04bab_alpha 48 1 2
        3711 1024 5183 1024) :=
  b5bl_04bab_gOddSeg 2 3711 1024 (by decide) 5183 1024 (by decide)
    b5bl_04bab_od2_g0_boxes rfl b5bl_04bab_od2_g0_ok

private theorem b5bl_04bab_od3_g0_0 :
    b5bl_04bab_odBoxOk 3
      ⟨256, 257, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private def b5bl_04bab_od3_g0_boxes : List OddFastBox :=
  [⟨256, 257, 64, 44, 13, 1, true⟩]
private theorem b5bl_04bab_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 3 48 1 257 64 256 64 b5bl_04bab_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b5bl_04bab_od3_g0 :
    OnRect 82916 82944 221360 221435 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5bl_04bab_alpha 48 1 3
        256 64 257 64) :=
  b5bl_04bab_gOddSeg 3 256 64 (by decide) 257 64 (by decide)
    b5bl_04bab_od3_g0_boxes rfl b5bl_04bab_od3_g0_ok

private theorem b5bl_04bab_od3_g1_0 :
    b5bl_04bab_odBoxOk 3
      ⟨4369, 4401, 1024, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_1 :
    b5bl_04bab_odBoxOk 3
      ⟨4401, 4417, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_2 :
    b5bl_04bab_odBoxOk 3
      ⟨4417, 4433, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_3 :
    b5bl_04bab_odBoxOk 3
      ⟨4433, 4449, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_4 :
    b5bl_04bab_odBoxOk 3
      ⟨4449, 4465, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_5 :
    b5bl_04bab_odBoxOk 3
      ⟨4465, 4481, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_6 :
    b5bl_04bab_odBoxOk 3
      ⟨4481, 4497, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_7 :
    b5bl_04bab_odBoxOk 3
      ⟨4497, 4513, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_8 :
    b5bl_04bab_odBoxOk 3
      ⟨4513, 4529, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_9 :
    b5bl_04bab_odBoxOk 3
      ⟨4529, 4545, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_10 :
    b5bl_04bab_odBoxOk 3
      ⟨4545, 4561, 1024, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_11 :
    b5bl_04bab_odBoxOk 3
      ⟨4561, 4569, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_12 :
    b5bl_04bab_odBoxOk 3
      ⟨4569, 4577, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_13 :
    b5bl_04bab_odBoxOk 3
      ⟨4577, 4585, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_14 :
    b5bl_04bab_odBoxOk 3
      ⟨4585, 4593, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_15 :
    b5bl_04bab_odBoxOk 3
      ⟨4593, 4601, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_16 :
    b5bl_04bab_odBoxOk 3
      ⟨4601, 4609, 1024, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_17 :
    b5bl_04bab_odBoxOk 3
      ⟨4609, 4613, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_18 :
    b5bl_04bab_odBoxOk 3
      ⟨4613, 4617, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_19 :
    b5bl_04bab_odBoxOk 3
      ⟨4617, 4621, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_20 :
    b5bl_04bab_odBoxOk 3
      ⟨4621, 4625, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_21 :
    b5bl_04bab_odBoxOk 3
      ⟨4625, 4629, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_22 :
    b5bl_04bab_odBoxOk 3
      ⟨4629, 4633, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_23 :
    b5bl_04bab_odBoxOk 3
      ⟨4633, 4637, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_24 :
    b5bl_04bab_odBoxOk 3
      ⟨4637, 4641, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_25 :
    b5bl_04bab_odBoxOk 3
      ⟨4641, 4645, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_26 :
    b5bl_04bab_odBoxOk 3
      ⟨4645, 4649, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_27 :
    b5bl_04bab_odBoxOk 3
      ⟨4649, 4653, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_28 :
    b5bl_04bab_odBoxOk 3
      ⟨4653, 4657, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_29 :
    b5bl_04bab_odBoxOk 3
      ⟨4657, 4659, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_30 :
    b5bl_04bab_odBoxOk 3
      ⟨4659, 4661, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_31 :
    b5bl_04bab_odBoxOk 3
      ⟨4661, 4663, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_32 :
    b5bl_04bab_odBoxOk 3
      ⟨4663, 4665, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_33 :
    b5bl_04bab_odBoxOk 3
      ⟨4665, 4667, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_34 :
    b5bl_04bab_odBoxOk 3
      ⟨4667, 4669, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_35 :
    b5bl_04bab_odBoxOk 3
      ⟨4669, 4671, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_36 :
    b5bl_04bab_odBoxOk 3
      ⟨4671, 4673, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_37 :
    b5bl_04bab_odBoxOk 3
      ⟨4673, 4675, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_38 :
    b5bl_04bab_odBoxOk 3
      ⟨4675, 4677, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_39 :
    b5bl_04bab_odBoxOk 3
      ⟨4677, 4679, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_40 :
    b5bl_04bab_odBoxOk 3
      ⟨4679, 4681, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_41 :
    b5bl_04bab_odBoxOk 3
      ⟨4681, 4683, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_42 :
    b5bl_04bab_odBoxOk 3
      ⟨4683, 4685, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_43 :
    b5bl_04bab_odBoxOk 3
      ⟨4685, 4687, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_44 :
    b5bl_04bab_odBoxOk 3
      ⟨4687, 4691, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_45 :
    b5bl_04bab_odBoxOk 3
      ⟨4691, 4695, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_46 :
    b5bl_04bab_odBoxOk 3
      ⟨4695, 4699, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_47 :
    b5bl_04bab_odBoxOk 3
      ⟨4699, 4703, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_48 :
    b5bl_04bab_odBoxOk 3
      ⟨4703, 4707, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_49 :
    b5bl_04bab_odBoxOk 3
      ⟨4707, 4711, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_50 :
    b5bl_04bab_odBoxOk 3
      ⟨4711, 4715, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_51 :
    b5bl_04bab_odBoxOk 3
      ⟨4715, 4719, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_52 :
    b5bl_04bab_odBoxOk 3
      ⟨4719, 4723, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_53 :
    b5bl_04bab_odBoxOk 3
      ⟨4723, 4727, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_54 :
    b5bl_04bab_odBoxOk 3
      ⟨4727, 4731, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_55 :
    b5bl_04bab_odBoxOk 3
      ⟨4731, 4735, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_56 :
    b5bl_04bab_odBoxOk 3
      ⟨4735, 4739, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_57 :
    b5bl_04bab_odBoxOk 3
      ⟨4739, 4747, 1024, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_58 :
    b5bl_04bab_odBoxOk 3
      ⟨4747, 4755, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_59 :
    b5bl_04bab_odBoxOk 3
      ⟨4755, 4763, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_60 :
    b5bl_04bab_odBoxOk 3
      ⟨4763, 4771, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_61 :
    b5bl_04bab_odBoxOk 3
      ⟨4771, 4779, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_62 :
    b5bl_04bab_odBoxOk 3
      ⟨4779, 4787, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_63 :
    b5bl_04bab_odBoxOk 3
      ⟨4787, 4795, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_64 :
    b5bl_04bab_odBoxOk 3
      ⟨4795, 4803, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_65 :
    b5bl_04bab_odBoxOk 3
      ⟨4803, 4811, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_66 :
    b5bl_04bab_odBoxOk 3
      ⟨4811, 4819, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_67 :
    b5bl_04bab_odBoxOk 3
      ⟨4819, 4827, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_68 :
    b5bl_04bab_odBoxOk 3
      ⟨4827, 4835, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_69 :
    b5bl_04bab_odBoxOk 3
      ⟨4835, 4843, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_70 :
    b5bl_04bab_odBoxOk 3
      ⟨4843, 4851, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_71 :
    b5bl_04bab_odBoxOk 3
      ⟨4851, 4859, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_72 :
    b5bl_04bab_odBoxOk 3
      ⟨4859, 4867, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_73 :
    b5bl_04bab_odBoxOk 3
      ⟨4867, 4875, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_74 :
    b5bl_04bab_odBoxOk 3
      ⟨4875, 4883, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_75 :
    b5bl_04bab_odBoxOk 3
      ⟨4883, 4891, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_76 :
    b5bl_04bab_odBoxOk 3
      ⟨4891, 4907, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_77 :
    b5bl_04bab_odBoxOk 3
      ⟨4907, 4923, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_78 :
    b5bl_04bab_odBoxOk 3
      ⟨4923, 4939, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_79 :
    b5bl_04bab_odBoxOk 3
      ⟨4939, 4955, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_80 :
    b5bl_04bab_odBoxOk 3
      ⟨4955, 4971, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_81 :
    b5bl_04bab_odBoxOk 3
      ⟨4971, 4987, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_82 :
    b5bl_04bab_odBoxOk 3
      ⟨4987, 5003, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_83 :
    b5bl_04bab_odBoxOk 3
      ⟨5003, 5019, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_84 :
    b5bl_04bab_odBoxOk 3
      ⟨5019, 5035, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_85 :
    b5bl_04bab_odBoxOk 3
      ⟨5035, 5051, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_86 :
    b5bl_04bab_odBoxOk 3
      ⟨5051, 5067, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_87 :
    b5bl_04bab_odBoxOk 3
      ⟨5067, 5083, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_88 :
    b5bl_04bab_odBoxOk 3
      ⟨5083, 5099, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_89 :
    b5bl_04bab_odBoxOk 3
      ⟨5099, 5115, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_90 :
    b5bl_04bab_odBoxOk 3
      ⟨5115, 5131, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_91 :
    b5bl_04bab_odBoxOk 3
      ⟨5131, 5147, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_92 :
    b5bl_04bab_odBoxOk 3
      ⟨5147, 5163, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_93 :
    b5bl_04bab_odBoxOk 3
      ⟨5163, 5179, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_94 :
    b5bl_04bab_odBoxOk 3
      ⟨5179, 5195, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_95 :
    b5bl_04bab_odBoxOk 3
      ⟨5195, 5211, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_96 :
    b5bl_04bab_odBoxOk 3
      ⟨5211, 5227, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_97 :
    b5bl_04bab_odBoxOk 3
      ⟨5227, 5243, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_98 :
    b5bl_04bab_odBoxOk 3
      ⟨5243, 5259, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_99 :
    b5bl_04bab_odBoxOk 3
      ⟨5259, 5275, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_100 :
    b5bl_04bab_odBoxOk 3
      ⟨5275, 5291, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od3_g1_101 :
    b5bl_04bab_odBoxOk 3
      ⟨5291, 5313, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private def b5bl_04bab_od3_g1_boxes_c0 : List OddFastBox :=
  [⟨4369, 4401, 1024, 44, 16, 1, true⟩, ⟨4401, 4417, 1024, 44, 12, 1, true⟩,
   ⟨4417, 4433, 1024, 44, 12, 1, true⟩, ⟨4433, 4449, 1024, 44, 13, 1, true⟩,
   ⟨4449, 4465, 1024, 44, 13, 1, true⟩, ⟨4465, 4481, 1024, 44, 13, 1, true⟩,
   ⟨4481, 4497, 1024, 44, 13, 1, true⟩, ⟨4497, 4513, 1024, 44, 14, 1, true⟩,
   ⟨4513, 4529, 1024, 44, 14, 1, true⟩, ⟨4529, 4545, 1024, 44, 14, 1, true⟩,
   ⟨4545, 4561, 1024, 44, 16, 1, true⟩, ⟨4561, 4569, 1024, 44, 14, 1, true⟩,
   ⟨4569, 4577, 1024, 44, 14, 1, true⟩, ⟨4577, 4585, 1024, 44, 14, 1, true⟩,
   ⟨4585, 4593, 1024, 44, 14, 1, true⟩, ⟨4593, 4601, 1024, 44, 14, 1, true⟩,
   ⟨4601, 4609, 1024, 44, 15, 1, true⟩, ⟨4609, 4613, 1024, 50, 14, 1, false⟩,
   ⟨4613, 4617, 1024, 50, 14, 1, false⟩, ⟨4617, 4621, 1024, 50, 15, 1, false⟩,
   ⟨4621, 4625, 1024, 50, 15, 1, false⟩, ⟨4625, 4629, 1024, 50, 15, 1, false⟩,
   ⟨4629, 4633, 1024, 50, 15, 1, false⟩, ⟨4633, 4637, 1024, 50, 15, 1, false⟩,
   ⟨4637, 4641, 1024, 50, 16, 1, false⟩, ⟨4641, 4645, 1024, 50, 16, 1, false⟩,
   ⟨4645, 4649, 1024, 50, 16, 1, false⟩, ⟨4649, 4653, 1024, 50, 17, 1, false⟩,
   ⟨4653, 4657, 1024, 50, 18, 1, false⟩, ⟨4657, 4659, 1024, 50, 16, 1, false⟩,
   ⟨4659, 4661, 1024, 50, 16, 1, false⟩, ⟨4661, 4663, 1024, 50, 16, 1, false⟩,
   ⟨4663, 4665, 1024, 50, 16, 1, false⟩, ⟨4665, 4667, 1024, 50, 16, 1, false⟩,
   ⟨4667, 4669, 1024, 50, 16, 1, false⟩, ⟨4669, 4671, 1024, 50, 16, 1, false⟩,
   ⟨4671, 4673, 1024, 50, 16, 1, false⟩, ⟨4673, 4675, 1024, 50, 16, 1, false⟩,
   ⟨4675, 4677, 1024, 50, 16, 1, false⟩, ⟨4677, 4679, 1024, 50, 16, 1, false⟩,
   ⟨4679, 4681, 1024, 50, 16, 1, false⟩, ⟨4681, 4683, 1024, 50, 16, 1, false⟩,
   ⟨4683, 4685, 1024, 50, 16, 1, false⟩, ⟨4685, 4687, 1024, 50, 16, 1, false⟩,
   ⟨4687, 4691, 1024, 50, 18, 1, false⟩, ⟨4691, 4695, 1024, 50, 17, 1, false⟩,
   ⟨4695, 4699, 1024, 50, 16, 1, false⟩, ⟨4699, 4703, 1024, 50, 16, 1, false⟩,
   ⟨4703, 4707, 1024, 50, 16, 1, false⟩, ⟨4707, 4711, 1024, 50, 16, 1, false⟩,
   ⟨4711, 4715, 1024, 50, 15, 1, false⟩, ⟨4715, 4719, 1024, 50, 15, 1, false⟩,
   ⟨4719, 4723, 1024, 50, 15, 1, false⟩, ⟨4723, 4727, 1024, 50, 15, 1, false⟩,
   ⟨4727, 4731, 1024, 50, 14, 1, false⟩, ⟨4731, 4735, 1024, 50, 14, 1, false⟩,
   ⟨4735, 4739, 1024, 50, 14, 1, false⟩, ⟨4739, 4747, 1024, 44, 17, 1, false⟩,
   ⟨4747, 4755, 1024, 44, 16, 1, false⟩, ⟨4755, 4763, 1024, 44, 15, 1, false⟩]
private def b5bl_04bab_od3_g1_boxes_c1 : List OddFastBox :=
  [⟨4763, 4771, 1024, 44, 15, 1, false⟩, ⟨4771, 4779, 1024, 44, 14, 1, false⟩,
   ⟨4779, 4787, 1024, 44, 14, 1, false⟩, ⟨4787, 4795, 1024, 44, 14, 1, false⟩,
   ⟨4795, 4803, 1024, 44, 14, 1, false⟩, ⟨4803, 4811, 1024, 44, 14, 1, false⟩,
   ⟨4811, 4819, 1024, 44, 14, 1, false⟩, ⟨4819, 4827, 1024, 44, 14, 1, false⟩,
   ⟨4827, 4835, 1024, 44, 13, 1, false⟩, ⟨4835, 4843, 1024, 44, 13, 1, false⟩,
   ⟨4843, 4851, 1024, 44, 13, 1, false⟩, ⟨4851, 4859, 1024, 44, 13, 1, false⟩,
   ⟨4859, 4867, 1024, 44, 13, 1, false⟩, ⟨4867, 4875, 1024, 44, 13, 1, false⟩,
   ⟨4875, 4883, 1024, 44, 13, 1, false⟩, ⟨4883, 4891, 1024, 44, 13, 1, false⟩,
   ⟨4891, 4907, 1024, 44, 15, 1, false⟩, ⟨4907, 4923, 1024, 44, 15, 1, false⟩,
   ⟨4923, 4939, 1024, 44, 14, 1, false⟩, ⟨4939, 4955, 1024, 44, 14, 1, false⟩,
   ⟨4955, 4971, 1024, 44, 14, 1, false⟩, ⟨4971, 4987, 1024, 44, 14, 1, false⟩,
   ⟨4987, 5003, 1024, 44, 13, 1, false⟩, ⟨5003, 5019, 1024, 44, 13, 1, false⟩,
   ⟨5019, 5035, 1024, 44, 13, 1, false⟩, ⟨5035, 5051, 1024, 44, 13, 1, false⟩,
   ⟨5051, 5067, 1024, 44, 13, 1, false⟩, ⟨5067, 5083, 1024, 44, 13, 1, false⟩,
   ⟨5083, 5099, 1024, 44, 13, 1, false⟩, ⟨5099, 5115, 1024, 44, 12, 1, false⟩,
   ⟨5115, 5131, 1024, 44, 12, 1, false⟩, ⟨5131, 5147, 1024, 43, 12, 1, false⟩,
   ⟨5147, 5163, 1024, 43, 12, 1, false⟩, ⟨5163, 5179, 1024, 43, 12, 1, false⟩,
   ⟨5179, 5195, 1024, 43, 12, 1, false⟩, ⟨5195, 5211, 1024, 43, 12, 1, false⟩,
   ⟨5211, 5227, 1024, 43, 12, 1, false⟩, ⟨5227, 5243, 1024, 43, 12, 1, false⟩,
   ⟨5243, 5259, 1024, 43, 12, 1, false⟩, ⟨5259, 5275, 1024, 43, 11, 1, false⟩,
   ⟨5275, 5291, 1024, 43, 11, 1, false⟩, ⟨5291, 5313, 1024, 43, 12, 1, false⟩]
private def b5bl_04bab_od3_g1_boxes : List OddFastBox :=
  b5bl_04bab_od3_g1_boxes_c0 ++ b5bl_04bab_od3_g1_boxes_c1
private theorem b5bl_04bab_od3_g1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 3 48 1 5313 1024
      4763 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 3 48 1 5313 1024
      4369 1024 (b5bl_04bab_od3_g1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_27 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_28 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_29 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_30 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_31 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_32 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_33 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_34 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_35 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_36 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_37 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_38 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_39 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_40 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_41 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_42 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_43 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_44 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_45 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_46 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_47 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_48 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_49 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_50 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_51 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_52 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_53 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_54 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_55 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_56 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_57 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_58 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_59 <|
  hr
private theorem b5bl_04bab_od3_g1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 3 48 1 5313 1024
      4763 1024 b5bl_04bab_od3_g1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_60 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_61 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_62 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_63 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_64 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_65 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_66 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_67 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_68 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_69 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_70 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_71 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_72 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_73 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_74 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_75 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_76 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_77 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_78 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_79 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_80 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_81 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_82 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_83 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_84 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_85 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_86 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_87 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_88 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_89 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_90 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_91 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_92 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_93 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_94 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_95 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_96 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_97 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_98 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_99 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_100 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od3_g1_101 <|
  checkOddSegFast_nil (by decide)
private theorem b5bl_04bab_od3_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 3 48 1 5313 1024
      4369 1024 b5bl_04bab_od3_g1_boxes = true :=
  b5bl_04bab_od3_g1_ok_s0 <|
  b5bl_04bab_od3_g1_ok_last

private theorem b5bl_04bab_od3_g1 :
    OnRect 82916 82944 221360 221435 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5bl_04bab_alpha 48 1 3
        4369 1024 5313 1024) :=
  b5bl_04bab_gOddSeg 3 4369 1024 (by decide) 5313 1024 (by decide)
    b5bl_04bab_od3_g1_boxes rfl b5bl_04bab_od3_g1_ok

private theorem b5bl_04bab_od4_g0_0 :
    b5bl_04bab_odBoxOk 4
      ⟨3103, 3108, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od4_g0_1 :
    b5bl_04bab_odBoxOk 4
      ⟨3108, 3113, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od4_g0_2 :
    b5bl_04bab_odBoxOk 4
      ⟨3113, 3118, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od4_g0_3 :
    b5bl_04bab_odBoxOk 4
      ⟨3118, 3123, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od4_g0_4 :
    b5bl_04bab_odBoxOk 4
      ⟨3123, 3128, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od4_g0_5 :
    b5bl_04bab_odBoxOk 4
      ⟨6256, 6261, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od4_g0_6 :
    b5bl_04bab_odBoxOk 4
      ⟨6261, 6266, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od4_g0_7 :
    b5bl_04bab_odBoxOk 4
      ⟨6266, 6271, 1024, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od4_g0_8 :
    b5bl_04bab_odBoxOk 4
      ⟨12542, 12547, 2048, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od4_g0_9 :
    b5bl_04bab_odBoxOk 4
      ⟨12547, 12552, 2048, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od4_g0_10 :
    b5bl_04bab_odBoxOk 4
      ⟨25104, 25109, 4096, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od4_g0_11 :
    b5bl_04bab_odBoxOk 4
      ⟨25109, 25114, 4096, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od4_g0_12 :
    b5bl_04bab_odBoxOk 4
      ⟨25114, 25119, 4096, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od4_g0_13 :
    b5bl_04bab_odBoxOk 4
      ⟨25119, 25129, 4096, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od4_g0_14 :
    b5bl_04bab_odBoxOk 4
      ⟨25129, 25139, 4096, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od4_g0_15 :
    b5bl_04bab_odBoxOk 4
      ⟨25139, 25149, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od4_g0_16 :
    b5bl_04bab_odBoxOk 4
      ⟨25149, 25169, 4096, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od4_g0_17 :
    b5bl_04bab_odBoxOk 4
      ⟨25169, 25189, 4096, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od4_g0_18 :
    b5bl_04bab_odBoxOk 4
      ⟨25189, 25209, 4096, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od4_g0_19 :
    b5bl_04bab_odBoxOk 4
      ⟨25209, 25249, 4096, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od4_g0_20 :
    b5bl_04bab_odBoxOk 4
      ⟨25249, 25289, 4096, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od4_g0_21 :
    b5bl_04bab_odBoxOk 4
      ⟨25289, 25329, 4096, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od4_g0_22 :
    b5bl_04bab_odBoxOk 4
      ⟨25329, 25369, 4096, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od4_g0_23 :
    b5bl_04bab_odBoxOk 4
      ⟨25369, 25449, 4096, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od4_g0_24 :
    b5bl_04bab_odBoxOk 4
      ⟨25449, 25464, 4096, 48, 10, 1, false⟩ = true := by
  decide +kernel
private def b5bl_04bab_od4_g0_boxes : List OddFastBox :=
  [⟨3103, 3108, 512, 42, 11, 1, false⟩, ⟨3108, 3113, 512, 42, 12, 1, false⟩,
   ⟨3113, 3118, 512, 42, 12, 1, false⟩, ⟨3118, 3123, 512, 42, 13, 1, false⟩,
   ⟨3123, 3128, 512, 42, 15, 1, false⟩, ⟨6256, 6261, 1024, 48, 13, 1, false⟩,
   ⟨6261, 6266, 1024, 48, 14, 1, false⟩, ⟨6266, 6271, 1024, 48, 17, 1, false⟩,
   ⟨12542, 12547, 2048, 48, 15, 1, false⟩, ⟨12547, 12552, 2048, 48, 17, 1, false⟩,
   ⟨25104, 25109, 4096, 48, 16, 1, false⟩, ⟨25109, 25114, 4096, 48, 16, 1, false⟩,
   ⟨25114, 25119, 4096, 48, 16, 1, false⟩, ⟨25119, 25129, 4096, 48, 17, 1, false⟩,
   ⟨25129, 25139, 4096, 48, 15, 1, false⟩, ⟨25139, 25149, 4096, 48, 14, 1, false⟩,
   ⟨25149, 25169, 4096, 48, 15, 1, false⟩, ⟨25169, 25189, 4096, 48, 13, 1, false⟩,
   ⟨25189, 25209, 4096, 48, 13, 1, false⟩, ⟨25209, 25249, 4096, 42, 14, 1, false⟩,
   ⟨25249, 25289, 4096, 42, 13, 1, false⟩, ⟨25289, 25329, 4096, 42, 12, 1, false⟩,
   ⟨25329, 25369, 4096, 42, 11, 1, false⟩, ⟨25369, 25449, 4096, 42, 13, 1, false⟩,
   ⟨25449, 25464, 4096, 48, 10, 1, false⟩]
private theorem b5bl_04bab_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 4 48 1 25464 4096 3103 512 b5bl_04bab_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od4_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od4_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od4_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od4_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od4_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od4_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od4_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od4_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od4_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od4_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od4_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od4_g0_24 <|
  checkOddSegFast_nil (by decide)

private theorem b5bl_04bab_od4_g0 :
    OnRect 82916 82944 221360 221435 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5bl_04bab_alpha 48 1 4
        3103 512 25464 4096) :=
  b5bl_04bab_gOddSeg 4 3103 512 (by decide) 25464 4096 (by decide)
    b5bl_04bab_od4_g0_boxes rfl b5bl_04bab_od4_g0_ok

private theorem b5bl_04bab_od5_g0_0 :
    b5bl_04bab_odBoxOk 5
      ⟨6431, 6441, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_g0_1 :
    b5bl_04bab_odBoxOk 5
      ⟨6441, 6451, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_g0_2 :
    b5bl_04bab_odBoxOk 5
      ⟨6451, 6461, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_g0_3 :
    b5bl_04bab_odBoxOk 5
      ⟨6461, 6471, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_g0_4 :
    b5bl_04bab_odBoxOk 5
      ⟨6471, 6476, 1024, 48, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_g0_5 :
    b5bl_04bab_odBoxOk 5
      ⟨6476, 6481, 1024, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_g0_6 :
    b5bl_04bab_odBoxOk 5
      ⟨6481, 6486, 1024, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_g0_7 :
    b5bl_04bab_odBoxOk 5
      ⟨6486, 6491, 1024, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_g0_8 :
    b5bl_04bab_odBoxOk 5
      ⟨6491, 6496, 1024, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_g0_9 :
    b5bl_04bab_odBoxOk 5
      ⟨6496, 6501, 1024, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_g0_10 :
    b5bl_04bab_odBoxOk 5
      ⟨6501, 6506, 1024, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_g0_11 :
    b5bl_04bab_odBoxOk 5
      ⟨6506, 6511, 1024, 48, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_g0_12 :
    b5bl_04bab_odBoxOk 5
      ⟨6511, 6521, 1024, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_g0_13 :
    b5bl_04bab_odBoxOk 5
      ⟨6521, 6531, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_g0_14 :
    b5bl_04bab_odBoxOk 5
      ⟨6531, 6541, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_g0_15 :
    b5bl_04bab_odBoxOk 5
      ⟨6541, 6551, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_g0_16 :
    b5bl_04bab_odBoxOk 5
      ⟨6551, 6561, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_g0_17 :
    b5bl_04bab_odBoxOk 5
      ⟨6561, 6581, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_g0_18 :
    b5bl_04bab_odBoxOk 5
      ⟨6581, 6591, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private def b5bl_04bab_od5_g0_boxes : List OddFastBox :=
  [⟨6431, 6441, 1024, 42, 12, 1, true⟩, ⟨6441, 6451, 1024, 42, 12, 1, true⟩,
   ⟨6451, 6461, 1024, 42, 13, 1, true⟩, ⟨6461, 6471, 1024, 42, 14, 1, true⟩,
   ⟨6471, 6476, 1024, 48, 13, 1, true⟩, ⟨6476, 6481, 1024, 48, 14, 1, true⟩,
   ⟨6481, 6486, 1024, 48, 14, 1, true⟩, ⟨6486, 6491, 1024, 48, 14, 1, true⟩,
   ⟨6491, 6496, 1024, 48, 14, 1, true⟩, ⟨6496, 6501, 1024, 48, 14, 1, true⟩,
   ⟨6501, 6506, 1024, 48, 14, 1, true⟩, ⟨6506, 6511, 1024, 48, 14, 1, true⟩,
   ⟨6511, 6521, 1024, 42, 15, 1, true⟩, ⟨6521, 6531, 1024, 42, 14, 1, true⟩,
   ⟨6531, 6541, 1024, 42, 13, 1, true⟩, ⟨6541, 6551, 1024, 42, 12, 1, true⟩,
   ⟨6551, 6561, 1024, 42, 12, 1, true⟩, ⟨6561, 6581, 1024, 42, 14, 1, true⟩,
   ⟨6581, 6591, 1024, 42, 12, 1, true⟩]
private theorem b5bl_04bab_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 5 48 1 6591 1024 6431 1024 b5bl_04bab_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od5_g0_18 <|
  checkOddSegFast_nil (by decide)

private theorem b5bl_04bab_od5_g0 :
    OnRect 82916 82944 221360 221435 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5bl_04bab_alpha 48 1 5
        6431 1024 6591 1024) :=
  b5bl_04bab_gOddSeg 5 6431 1024 (by decide) 6591 1024 (by decide)
    b5bl_04bab_od5_g0_boxes rfl b5bl_04bab_od5_g0_ok

private theorem b5bl_04bab_od5_g1_0 :
    b5bl_04bab_odBoxOk 5
      ⟨7085, 7099, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_g1_1 :
    b5bl_04bab_odBoxOk 5
      ⟨7099, 7113, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_g1_2 :
    b5bl_04bab_odBoxOk 5
      ⟨7113, 7127, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_g1_3 :
    b5bl_04bab_odBoxOk 5
      ⟨7127, 7141, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_g1_4 :
    b5bl_04bab_odBoxOk 5
      ⟨7141, 7155, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_g1_5 :
    b5bl_04bab_odBoxOk 5
      ⟨7155, 7169, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_g1_6 :
    b5bl_04bab_odBoxOk 5
      ⟨7169, 7183, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_g1_7 :
    b5bl_04bab_odBoxOk 5
      ⟨7183, 7197, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_g1_8 :
    b5bl_04bab_odBoxOk 5
      ⟨7197, 7211, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_g1_9 :
    b5bl_04bab_odBoxOk 5
      ⟨7211, 7225, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_g1_10 :
    b5bl_04bab_odBoxOk 5
      ⟨7225, 7239, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_g1_11 :
    b5bl_04bab_odBoxOk 5
      ⟨7239, 7253, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_g1_12 :
    b5bl_04bab_odBoxOk 5
      ⟨7253, 7267, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_g1_13 :
    b5bl_04bab_odBoxOk 5
      ⟨7267, 7281, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_g1_14 :
    b5bl_04bab_odBoxOk 5
      ⟨7281, 7295, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od5_g1_15 :
    b5bl_04bab_odBoxOk 5
      ⟨7295, 7309, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private def b5bl_04bab_od5_g1_boxes : List OddFastBox :=
  [⟨7085, 7099, 1024, 42, 12, 1, false⟩, ⟨7099, 7113, 1024, 42, 12, 1, false⟩,
   ⟨7113, 7127, 1024, 42, 12, 1, false⟩, ⟨7127, 7141, 1024, 42, 12, 1, false⟩,
   ⟨7141, 7155, 1024, 42, 12, 1, false⟩, ⟨7155, 7169, 1024, 42, 12, 1, false⟩,
   ⟨7169, 7183, 1024, 41, 12, 1, false⟩, ⟨7183, 7197, 1024, 41, 12, 1, false⟩,
   ⟨7197, 7211, 1024, 41, 12, 1, false⟩, ⟨7211, 7225, 1024, 41, 12, 1, false⟩,
   ⟨7225, 7239, 1024, 41, 12, 1, false⟩, ⟨7239, 7253, 1024, 41, 12, 1, false⟩,
   ⟨7253, 7267, 1024, 41, 12, 1, false⟩, ⟨7267, 7281, 1024, 41, 11, 1, false⟩,
   ⟨7281, 7295, 1024, 41, 11, 1, false⟩, ⟨7295, 7309, 1024, 41, 11, 1, false⟩]
private theorem b5bl_04bab_od5_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 5 48 1 7309 1024 7085 1024 b5bl_04bab_od5_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od5_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od5_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od5_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od5_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od5_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od5_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od5_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od5_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od5_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od5_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od5_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od5_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od5_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od5_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od5_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od5_g1_15 <|
  checkOddSegFast_nil (by decide)

private theorem b5bl_04bab_od5_g1 :
    OnRect 82916 82944 221360 221435 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5bl_04bab_alpha 48 1 5
        7085 1024 7309 1024) :=
  b5bl_04bab_gOddSeg 5 7085 1024 (by decide) 7309 1024 (by decide)
    b5bl_04bab_od5_g1_boxes rfl b5bl_04bab_od5_g1_ok

private theorem b5bl_04bab_od6_g0_0 :
    b5bl_04bab_odBoxOk 6
      ⟨7841, 7855, 1024, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_g0_1 :
    b5bl_04bab_odBoxOk 6
      ⟨7855, 7862, 1024, 47, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_g0_2 :
    b5bl_04bab_odBoxOk 6
      ⟨7862, 7869, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_g0_3 :
    b5bl_04bab_odBoxOk 6
      ⟨7869, 7876, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_g0_4 :
    b5bl_04bab_odBoxOk 6
      ⟨7876, 7883, 1024, 47, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_g0_5 :
    b5bl_04bab_odBoxOk 6
      ⟨15766, 15773, 2048, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_g0_6 :
    b5bl_04bab_odBoxOk 6
      ⟨15773, 15780, 2048, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_g0_7 :
    b5bl_04bab_odBoxOk 6
      ⟨15780, 15787, 2048, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_g0_8 :
    b5bl_04bab_odBoxOk 6
      ⟨15787, 15794, 2048, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_g0_9 :
    b5bl_04bab_odBoxOk 6
      ⟨7897, 7904, 1024, 47, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_g0_10 :
    b5bl_04bab_odBoxOk 6
      ⟨7904, 7911, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_g0_11 :
    b5bl_04bab_odBoxOk 6
      ⟨7911, 7918, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_g0_12 :
    b5bl_04bab_odBoxOk 6
      ⟨7918, 7925, 1024, 47, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_g0_13 :
    b5bl_04bab_odBoxOk 6
      ⟨7925, 7932, 1024, 47, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_g0_14 :
    b5bl_04bab_odBoxOk 6
      ⟨3966, 3973, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od6_g0_15 :
    b5bl_04bab_odBoxOk 6
      ⟨7946, 7953, 1024, 47, 11, 1, false⟩ = true := by
  decide +kernel
private def b5bl_04bab_od6_g0_boxes : List OddFastBox :=
  [⟨7841, 7855, 1024, 41, 16, 1, false⟩, ⟨7855, 7862, 1024, 47, 12, 1, false⟩,
   ⟨7862, 7869, 1024, 47, 13, 1, false⟩, ⟨7869, 7876, 1024, 47, 13, 1, false⟩,
   ⟨7876, 7883, 1024, 47, 15, 1, false⟩, ⟨15766, 15773, 2048, 47, 13, 1, false⟩,
   ⟨15773, 15780, 2048, 47, 13, 1, false⟩, ⟨15780, 15787, 2048, 47, 13, 1, false⟩,
   ⟨15787, 15794, 2048, 47, 13, 1, false⟩, ⟨7897, 7904, 1024, 47, 16, 1, false⟩,
   ⟨7904, 7911, 1024, 47, 13, 1, false⟩, ⟨7911, 7918, 1024, 47, 13, 1, false⟩,
   ⟨7918, 7925, 1024, 47, 12, 1, false⟩, ⟨7925, 7932, 1024, 47, 12, 1, false⟩,
   ⟨3966, 3973, 512, 41, 13, 1, false⟩, ⟨7946, 7953, 1024, 47, 11, 1, false⟩]
private theorem b5bl_04bab_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 6 48 1 7953 1024 7841 1024 b5bl_04bab_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od6_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od6_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od6_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od6_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od6_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od6_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od6_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od6_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od6_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od6_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem b5bl_04bab_od6_g0 :
    OnRect 82916 82944 221360 221435 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5bl_04bab_alpha 48 1 6
        7841 1024 7953 1024) :=
  b5bl_04bab_gOddSeg 6 7841 1024 (by decide) 7953 1024 (by decide)
    b5bl_04bab_od6_g0_boxes rfl b5bl_04bab_od6_g0_ok

private theorem b5bl_04bab_od7_g0_0 :
    b5bl_04bab_odBoxOk 7
      ⟨9043, 9067, 1024, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od7_g0_1 :
    b5bl_04bab_odBoxOk 7
      ⟨9067, 9091, 1024, 40, 13, 1, false⟩ = true := by
  decide +kernel
private def b5bl_04bab_od7_g0_boxes : List OddFastBox :=
  [⟨9043, 9067, 1024, 40, 14, 1, false⟩, ⟨9067, 9091, 1024, 40, 13, 1, false⟩]
private theorem b5bl_04bab_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 7 48 1 9091 1024 9043 1024 b5bl_04bab_od7_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od7_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od7_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b5bl_04bab_od7_g0 :
    OnRect 82916 82944 221360 221435 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5bl_04bab_alpha 48 1 7
        9043 1024 9091 1024) :=
  b5bl_04bab_gOddSeg 7 9043 1024 (by decide) 9091 1024 (by decide)
    b5bl_04bab_od7_g0_boxes rfl b5bl_04bab_od7_g0_ok

private theorem b5bl_04bab_od8_g0_0 :
    b5bl_04bab_odBoxOk 8
      ⟨10439, 10447, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_g0_1 :
    b5bl_04bab_odBoxOk 8
      ⟨10447, 10455, 1024, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_g0_2 :
    b5bl_04bab_odBoxOk 8
      ⟨10455, 10463, 1024, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_g0_3 :
    b5bl_04bab_odBoxOk 8
      ⟨10463, 10471, 1024, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_g0_4 :
    b5bl_04bab_odBoxOk 8
      ⟨10471, 10479, 1024, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_g0_5 :
    b5bl_04bab_odBoxOk 8
      ⟨10479, 10487, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_g0_6 :
    b5bl_04bab_odBoxOk 8
      ⟨10487, 10495, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od8_g0_7 :
    b5bl_04bab_odBoxOk 8
      ⟨10495, 10503, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
private def b5bl_04bab_od8_g0_boxes : List OddFastBox :=
  [⟨10439, 10447, 1024, 38, 11, 1, false⟩, ⟨10447, 10455, 1024, 38, 12, 1, false⟩,
   ⟨10455, 10463, 1024, 38, 13, 1, false⟩, ⟨10463, 10471, 1024, 38, 13, 1, false⟩,
   ⟨10471, 10479, 1024, 38, 12, 1, false⟩, ⟨10479, 10487, 1024, 38, 11, 1, false⟩,
   ⟨10487, 10495, 1024, 38, 11, 1, false⟩, ⟨10495, 10503, 1024, 38, 11, 1, false⟩]
private theorem b5bl_04bab_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 8 48 1 10503 1024 10439 1024 b5bl_04bab_od8_g0_boxes = true
          :=
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od8_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od8_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od8_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od8_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od8_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od8_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5bl_04bab_od8_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem b5bl_04bab_od8_g0 :
    OnRect 82916 82944 221360 221435 160000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5bl_04bab_alpha 48 1 8
        10439 1024 10503 1024) :=
  b5bl_04bab_gOddSeg 8 10439 1024 (by decide) 10503 1024 (by decide)
    b5bl_04bab_od8_g0_boxes rfl b5bl_04bab_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
