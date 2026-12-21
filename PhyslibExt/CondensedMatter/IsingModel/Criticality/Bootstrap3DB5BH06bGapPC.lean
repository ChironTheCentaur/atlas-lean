/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH06bCore

/-!
# Tile-level gap boxes for `b5bh_06b` (windows the parent `pcp047` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b5bh_06b_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b5bh_06b_m11 b5bh_06b_m12 b5bh_06b_m22
      b5bh_06b_m11Col b5bh_06b_m12Col b5bh_06b_m22Col
      b5bh_06b_hsI b5bh_06b_hσI b5bh_06b_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 41444 41472 111190 111255 80000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b5bh_06b_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b5bh_06b_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b5bh_06b_m11 b5bh_06b_m12 b5bh_06b_m22
    b5bh_06b_m11Col b5bh_06b_m12Col b5bh_06b_m22Col
    (by decide) (by decide) (by decide) b5bh_06b_mat_ok
    b5bh_06b_m11Col_ok b5bh_06b_m12Col_ok b5bh_06b_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b5bh_06b_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b5bh_06b_pPos b5bh_06b_pNeg
      b5bh_06b_pPosCol b5bh_06b_pNegCol
      41444 41472 111190 111255 80000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 41444 41472 111190 111255 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5bh_06b_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b5bh_06b_δ0I.Mem s35_scale
      (((111190 + 111255 - (41444 + 41472) : ℤ) : ℝ) / ((2 * 80000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b5bh_06b_hδI.Mem s35_scale
      (((111255 - 111190 + (41472 - 41444) : ℤ) : ℝ) / ((2 * 80000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b5bh_06b_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b5bh_06b_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b5bh_06b_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b5bh_06b_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b5bh_06b_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b5bh_06b_psi_ok
    b5bh_06b_pPosCol_ok b5bh_06b_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b5bh_06b_od0_g0_0 :
    b5bh_06b_odBoxOk 0
      ⟨768, 769, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od0_g0_1 :
    b5bh_06b_odBoxOk 0
      ⟨769, 771, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od0_g0_2 :
    b5bh_06b_odBoxOk 0
      ⟨771, 772, 256, 51, 9, 1, false⟩ = true := by
  decide +kernel
private def b5bh_06b_od0_g0_boxes : List OddFastBox :=
  [⟨768, 769, 256, 51, 15, 1, false⟩, ⟨769, 771, 256, 45, 11, 1, false⟩,
   ⟨771, 772, 256, 51, 9, 1, false⟩]
private theorem b5bh_06b_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bh_06b_pPos b5bh_06b_pNeg b5bh_06b_pPosCol b5bh_06b_pNegCol
      41444 41472 111190 111255 80000 0 48 1 772 256 768 256 b5bh_06b_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od0_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od0_g0_2 <|
  checkOddSegFast_nil (by decide)

private theorem b5bh_06b_od0_g0 :
    OnRect 41444 41472 111190 111255 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5bh_06b_alpha 48 1 0
        768 256 772 256) :=
  b5bh_06b_gOddSeg 0 768 256 (by decide) 772 256 (by decide)
    b5bh_06b_od0_g0_boxes rfl b5bh_06b_od0_g0_ok

private theorem b5bh_06b_od1_g0_0 :
    b5bh_06b_odBoxOk 1
      ⟨512, 513, 256, 52, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od1_g0_1 :
    b5bh_06b_odBoxOk 1
      ⟨513, 515, 256, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od1_g0_2 :
    b5bh_06b_odBoxOk 1
      ⟨515, 516, 256, 52, 8, 1, true⟩ = true := by
  decide +kernel
private def b5bh_06b_od1_g0_boxes : List OddFastBox :=
  [⟨512, 513, 256, 52, 16, 4, true⟩, ⟨513, 515, 256, 46, 10, 1, true⟩,
   ⟨515, 516, 256, 52, 8, 1, true⟩]
private theorem b5bh_06b_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bh_06b_pPos b5bh_06b_pNeg b5bh_06b_pPosCol b5bh_06b_pNegCol
      41444 41472 111190 111255 80000 1 48 1 516 256 512 256 b5bh_06b_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od1_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od1_g0_2 <|
  checkOddSegFast_nil (by decide)

private theorem b5bh_06b_od1_g0 :
    OnRect 41444 41472 111190 111255 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5bh_06b_alpha 48 1 1
        512 256 516 256) :=
  b5bh_06b_gOddSeg 1 512 256 (by decide) 516 256 (by decide)
    b5bh_06b_od1_g0_boxes rfl b5bh_06b_od1_g0_ok

private theorem b5bh_06b_od2_g0_0 :
    b5bh_06b_odBoxOk 2
      ⟨3911, 3927, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_1 :
    b5bh_06b_odBoxOk 2
      ⟨3927, 3943, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_2 :
    b5bh_06b_odBoxOk 2
      ⟨3943, 3959, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_3 :
    b5bh_06b_odBoxOk 2
      ⟨3959, 3975, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_4 :
    b5bh_06b_odBoxOk 2
      ⟨3975, 3991, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_5 :
    b5bh_06b_odBoxOk 2
      ⟨3991, 4007, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_6 :
    b5bh_06b_odBoxOk 2
      ⟨4007, 4023, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_7 :
    b5bh_06b_odBoxOk 2
      ⟨4023, 4031, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_8 :
    b5bh_06b_odBoxOk 2
      ⟨4031, 4039, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_9 :
    b5bh_06b_odBoxOk 2
      ⟨4039, 4047, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_10 :
    b5bh_06b_odBoxOk 2
      ⟨4047, 4055, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_11 :
    b5bh_06b_odBoxOk 2
      ⟨4055, 4063, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_12 :
    b5bh_06b_odBoxOk 2
      ⟨4063, 4071, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_13 :
    b5bh_06b_odBoxOk 2
      ⟨4071, 4079, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_14 :
    b5bh_06b_odBoxOk 2
      ⟨4079, 4087, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_15 :
    b5bh_06b_odBoxOk 2
      ⟨4087, 4095, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_16 :
    b5bh_06b_odBoxOk 2
      ⟨4095, 4103, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_17 :
    b5bh_06b_odBoxOk 2
      ⟨4103, 4111, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_18 :
    b5bh_06b_odBoxOk 2
      ⟨4111, 4119, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_19 :
    b5bh_06b_odBoxOk 2
      ⟨4119, 4127, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_20 :
    b5bh_06b_odBoxOk 2
      ⟨4127, 4135, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_21 :
    b5bh_06b_odBoxOk 2
      ⟨4135, 4143, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_22 :
    b5bh_06b_odBoxOk 2
      ⟨4143, 4151, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_23 :
    b5bh_06b_odBoxOk 2
      ⟨4151, 4159, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_24 :
    b5bh_06b_odBoxOk 2
      ⟨4159, 4167, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_25 :
    b5bh_06b_odBoxOk 2
      ⟨4167, 4175, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_26 :
    b5bh_06b_odBoxOk 2
      ⟨4175, 4183, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_27 :
    b5bh_06b_odBoxOk 2
      ⟨4183, 4191, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_28 :
    b5bh_06b_odBoxOk 2
      ⟨4191, 4199, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_29 :
    b5bh_06b_odBoxOk 2
      ⟨4199, 4207, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_30 :
    b5bh_06b_odBoxOk 2
      ⟨4207, 4215, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_31 :
    b5bh_06b_odBoxOk 2
      ⟨4215, 4223, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_32 :
    b5bh_06b_odBoxOk 2
      ⟨4223, 4231, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_33 :
    b5bh_06b_odBoxOk 2
      ⟨4231, 4239, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_34 :
    b5bh_06b_odBoxOk 2
      ⟨4239, 4255, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_35 :
    b5bh_06b_odBoxOk 2
      ⟨4255, 4271, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_36 :
    b5bh_06b_odBoxOk 2
      ⟨4271, 4287, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_37 :
    b5bh_06b_odBoxOk 2
      ⟨4287, 4303, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_38 :
    b5bh_06b_odBoxOk 2
      ⟨4303, 4319, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_39 :
    b5bh_06b_odBoxOk 2
      ⟨4319, 4335, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_40 :
    b5bh_06b_odBoxOk 2
      ⟨4335, 4351, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_41 :
    b5bh_06b_odBoxOk 2
      ⟨4351, 4367, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_42 :
    b5bh_06b_odBoxOk 2
      ⟨4367, 4383, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_43 :
    b5bh_06b_odBoxOk 2
      ⟨4383, 4399, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_44 :
    b5bh_06b_odBoxOk 2
      ⟨4399, 4415, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_45 :
    b5bh_06b_odBoxOk 2
      ⟨4415, 4431, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_46 :
    b5bh_06b_odBoxOk 2
      ⟨4431, 4447, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_47 :
    b5bh_06b_odBoxOk 2
      ⟨4447, 4463, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_48 :
    b5bh_06b_odBoxOk 2
      ⟨4463, 4479, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_49 :
    b5bh_06b_odBoxOk 2
      ⟨4479, 4495, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_50 :
    b5bh_06b_odBoxOk 2
      ⟨4495, 4511, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_51 :
    b5bh_06b_odBoxOk 2
      ⟨4511, 4527, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_52 :
    b5bh_06b_odBoxOk 2
      ⟨4527, 4543, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_53 :
    b5bh_06b_odBoxOk 2
      ⟨4543, 4559, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_54 :
    b5bh_06b_odBoxOk 2
      ⟨4559, 4575, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_55 :
    b5bh_06b_odBoxOk 2
      ⟨4575, 4591, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_56 :
    b5bh_06b_odBoxOk 2
      ⟨4591, 4607, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_57 :
    b5bh_06b_odBoxOk 2
      ⟨4607, 4623, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_58 :
    b5bh_06b_odBoxOk 2
      ⟨4623, 4639, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_59 :
    b5bh_06b_odBoxOk 2
      ⟨4639, 4655, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_60 :
    b5bh_06b_odBoxOk 2
      ⟨4655, 4671, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_61 :
    b5bh_06b_odBoxOk 2
      ⟨4671, 4687, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_62 :
    b5bh_06b_odBoxOk 2
      ⟨4687, 4703, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_63 :
    b5bh_06b_odBoxOk 2
      ⟨4703, 4719, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_64 :
    b5bh_06b_odBoxOk 2
      ⟨4719, 4735, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_65 :
    b5bh_06b_odBoxOk 2
      ⟨4735, 4751, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_66 :
    b5bh_06b_odBoxOk 2
      ⟨4751, 4767, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_67 :
    b5bh_06b_odBoxOk 2
      ⟨4767, 4783, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_68 :
    b5bh_06b_odBoxOk 2
      ⟨4783, 4799, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_69 :
    b5bh_06b_odBoxOk 2
      ⟨4799, 4815, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_70 :
    b5bh_06b_odBoxOk 2
      ⟨4815, 4831, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_71 :
    b5bh_06b_odBoxOk 2
      ⟨4831, 4847, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_72 :
    b5bh_06b_odBoxOk 2
      ⟨4847, 4863, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_73 :
    b5bh_06b_odBoxOk 2
      ⟨4863, 4879, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_74 :
    b5bh_06b_odBoxOk 2
      ⟨4879, 4895, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_75 :
    b5bh_06b_odBoxOk 2
      ⟨4895, 4911, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_76 :
    b5bh_06b_odBoxOk 2
      ⟨4911, 4927, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_77 :
    b5bh_06b_odBoxOk 2
      ⟨4927, 4943, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_78 :
    b5bh_06b_odBoxOk 2
      ⟨4943, 4959, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_79 :
    b5bh_06b_odBoxOk 2
      ⟨4959, 4975, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_80 :
    b5bh_06b_odBoxOk 2
      ⟨4975, 4991, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_81 :
    b5bh_06b_odBoxOk 2
      ⟨4991, 5007, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_82 :
    b5bh_06b_odBoxOk 2
      ⟨5007, 5023, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_83 :
    b5bh_06b_odBoxOk 2
      ⟨5023, 5039, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_84 :
    b5bh_06b_odBoxOk 2
      ⟨5039, 5055, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_85 :
    b5bh_06b_odBoxOk 2
      ⟨5055, 5071, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_86 :
    b5bh_06b_odBoxOk 2
      ⟨5071, 5087, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_87 :
    b5bh_06b_odBoxOk 2
      ⟨5087, 5103, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_88 :
    b5bh_06b_odBoxOk 2
      ⟨5103, 5119, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_89 :
    b5bh_06b_odBoxOk 2
      ⟨5119, 5135, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_90 :
    b5bh_06b_odBoxOk 2
      ⟨5135, 5151, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_91 :
    b5bh_06b_odBoxOk 2
      ⟨5151, 5167, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_92 :
    b5bh_06b_odBoxOk 2
      ⟨5167, 5183, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_93 :
    b5bh_06b_odBoxOk 2
      ⟨5183, 5199, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_94 :
    b5bh_06b_odBoxOk 2
      ⟨5199, 5215, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_95 :
    b5bh_06b_odBoxOk 2
      ⟨5215, 5231, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_96 :
    b5bh_06b_odBoxOk 2
      ⟨5231, 5247, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_97 :
    b5bh_06b_odBoxOk 2
      ⟨5247, 5263, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_98 :
    b5bh_06b_odBoxOk 2
      ⟨5263, 5279, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_99 :
    b5bh_06b_odBoxOk 2
      ⟨5279, 5295, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_100 :
    b5bh_06b_odBoxOk 2
      ⟨5295, 5311, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_101 :
    b5bh_06b_odBoxOk 2
      ⟨5311, 5327, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_102 :
    b5bh_06b_odBoxOk 2
      ⟨5327, 5343, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_103 :
    b5bh_06b_odBoxOk 2
      ⟨5343, 5359, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_104 :
    b5bh_06b_odBoxOk 2
      ⟨5359, 5375, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_105 :
    b5bh_06b_odBoxOk 2
      ⟨5375, 5391, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_106 :
    b5bh_06b_odBoxOk 2
      ⟨5391, 5407, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_107 :
    b5bh_06b_odBoxOk 2
      ⟨5407, 5423, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_108 :
    b5bh_06b_odBoxOk 2
      ⟨5423, 5439, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_109 :
    b5bh_06b_odBoxOk 2
      ⟨5439, 5455, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_g0_110 :
    b5bh_06b_odBoxOk 2
      ⟨5455, 5479, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private def b5bh_06b_od2_g0_boxes_c0 : List OddFastBox :=
  [⟨3911, 3927, 1024, 45, 13, 1, false⟩, ⟨3927, 3943, 1024, 45, 13, 1, false⟩,
   ⟨3943, 3959, 1024, 45, 13, 1, false⟩, ⟨3959, 3975, 1024, 45, 13, 1, false⟩,
   ⟨3975, 3991, 1024, 45, 14, 1, false⟩, ⟨3991, 4007, 1024, 45, 14, 1, false⟩,
   ⟨4007, 4023, 1024, 45, 15, 1, false⟩, ⟨4023, 4031, 1024, 45, 13, 1, false⟩,
   ⟨4031, 4039, 1024, 45, 13, 1, false⟩, ⟨4039, 4047, 1024, 45, 13, 1, false⟩,
   ⟨4047, 4055, 1024, 45, 14, 1, false⟩, ⟨4055, 4063, 1024, 45, 14, 1, false⟩,
   ⟨4063, 4071, 1024, 45, 14, 1, false⟩, ⟨4071, 4079, 1024, 45, 14, 1, false⟩,
   ⟨4079, 4087, 1024, 45, 14, 1, false⟩, ⟨4087, 4095, 1024, 45, 14, 1, false⟩,
   ⟨4095, 4103, 1024, 45, 15, 1, false⟩, ⟨4103, 4111, 1024, 44, 15, 1, false⟩,
   ⟨4111, 4119, 1024, 44, 15, 1, false⟩, ⟨4119, 4127, 1024, 44, 15, 1, false⟩,
   ⟨4127, 4135, 1024, 44, 15, 1, false⟩, ⟨4135, 4143, 1024, 44, 14, 1, false⟩,
   ⟨4143, 4151, 1024, 44, 14, 1, false⟩, ⟨4151, 4159, 1024, 44, 14, 1, false⟩,
   ⟨4159, 4167, 1024, 44, 14, 1, false⟩, ⟨4167, 4175, 1024, 44, 14, 1, false⟩,
   ⟨4175, 4183, 1024, 44, 14, 1, false⟩, ⟨4183, 4191, 1024, 44, 14, 1, false⟩,
   ⟨4191, 4199, 1024, 44, 14, 1, false⟩, ⟨4199, 4207, 1024, 44, 13, 1, false⟩,
   ⟨4207, 4215, 1024, 44, 13, 1, false⟩, ⟨4215, 4223, 1024, 44, 13, 1, false⟩,
   ⟨4223, 4231, 1024, 44, 13, 1, false⟩, ⟨4231, 4239, 1024, 44, 13, 1, false⟩,
   ⟨4239, 4255, 1024, 44, 16, 1, false⟩, ⟨4255, 4271, 1024, 44, 15, 1, false⟩,
   ⟨4271, 4287, 1024, 44, 14, 1, false⟩, ⟨4287, 4303, 1024, 44, 14, 1, false⟩,
   ⟨4303, 4319, 1024, 44, 14, 1, false⟩, ⟨4319, 4335, 1024, 44, 13, 1, false⟩,
   ⟨4335, 4351, 1024, 44, 13, 1, false⟩, ⟨4351, 4367, 1024, 44, 13, 1, false⟩,
   ⟨4367, 4383, 1024, 44, 13, 1, false⟩, ⟨4383, 4399, 1024, 44, 13, 1, false⟩,
   ⟨4399, 4415, 1024, 44, 13, 1, false⟩, ⟨4415, 4431, 1024, 44, 13, 1, false⟩,
   ⟨4431, 4447, 1024, 44, 13, 1, false⟩, ⟨4447, 4463, 1024, 44, 13, 1, false⟩,
   ⟨4463, 4479, 1024, 44, 13, 1, false⟩, ⟨4479, 4495, 1024, 44, 13, 1, false⟩,
   ⟨4495, 4511, 1024, 44, 13, 1, false⟩, ⟨4511, 4527, 1024, 44, 13, 1, false⟩,
   ⟨4527, 4543, 1024, 44, 13, 1, false⟩, ⟨4543, 4559, 1024, 44, 13, 1, false⟩,
   ⟨4559, 4575, 1024, 44, 13, 1, false⟩, ⟨4575, 4591, 1024, 44, 13, 1, false⟩,
   ⟨4591, 4607, 1024, 44, 13, 1, false⟩, ⟨4607, 4623, 1024, 44, 13, 1, false⟩,
   ⟨4623, 4639, 1024, 44, 13, 1, false⟩, ⟨4639, 4655, 1024, 44, 13, 1, false⟩]
private def b5bh_06b_od2_g0_boxes_c1 : List OddFastBox :=
  [⟨4655, 4671, 1024, 44, 13, 1, false⟩, ⟨4671, 4687, 1024, 44, 13, 1, false⟩,
   ⟨4687, 4703, 1024, 44, 13, 1, false⟩, ⟨4703, 4719, 1024, 44, 13, 1, false⟩,
   ⟨4719, 4735, 1024, 44, 13, 1, false⟩, ⟨4735, 4751, 1024, 44, 13, 1, false⟩,
   ⟨4751, 4767, 1024, 44, 13, 1, false⟩, ⟨4767, 4783, 1024, 44, 13, 1, false⟩,
   ⟨4783, 4799, 1024, 44, 13, 1, false⟩, ⟨4799, 4815, 1024, 44, 13, 1, false⟩,
   ⟨4815, 4831, 1024, 44, 13, 1, false⟩, ⟨4831, 4847, 1024, 44, 13, 1, false⟩,
   ⟨4847, 4863, 1024, 44, 13, 1, false⟩, ⟨4863, 4879, 1024, 44, 13, 1, false⟩,
   ⟨4879, 4895, 1024, 44, 13, 1, false⟩, ⟨4895, 4911, 1024, 44, 13, 1, false⟩,
   ⟨4911, 4927, 1024, 44, 13, 1, false⟩, ⟨4927, 4943, 1024, 44, 13, 1, false⟩,
   ⟨4943, 4959, 1024, 44, 13, 1, false⟩, ⟨4959, 4975, 1024, 44, 13, 1, false⟩,
   ⟨4975, 4991, 1024, 44, 13, 1, false⟩, ⟨4991, 5007, 1024, 44, 13, 1, false⟩,
   ⟨5007, 5023, 1024, 44, 13, 1, false⟩, ⟨5023, 5039, 1024, 44, 13, 1, false⟩,
   ⟨5039, 5055, 1024, 44, 13, 1, false⟩, ⟨5055, 5071, 1024, 44, 13, 1, false⟩,
   ⟨5071, 5087, 1024, 44, 13, 1, false⟩, ⟨5087, 5103, 1024, 44, 13, 1, false⟩,
   ⟨5103, 5119, 1024, 44, 13, 1, false⟩, ⟨5119, 5135, 1024, 44, 13, 1, false⟩,
   ⟨5135, 5151, 1024, 43, 13, 1, false⟩, ⟨5151, 5167, 1024, 43, 13, 1, false⟩,
   ⟨5167, 5183, 1024, 43, 13, 1, false⟩, ⟨5183, 5199, 1024, 43, 13, 1, false⟩,
   ⟨5199, 5215, 1024, 43, 13, 1, false⟩, ⟨5215, 5231, 1024, 43, 13, 1, false⟩,
   ⟨5231, 5247, 1024, 43, 13, 1, false⟩, ⟨5247, 5263, 1024, 43, 13, 1, false⟩,
   ⟨5263, 5279, 1024, 43, 12, 1, false⟩, ⟨5279, 5295, 1024, 43, 12, 1, false⟩,
   ⟨5295, 5311, 1024, 43, 12, 1, false⟩, ⟨5311, 5327, 1024, 43, 12, 1, false⟩,
   ⟨5327, 5343, 1024, 43, 12, 1, false⟩, ⟨5343, 5359, 1024, 43, 12, 1, false⟩,
   ⟨5359, 5375, 1024, 43, 12, 1, false⟩, ⟨5375, 5391, 1024, 43, 12, 1, false⟩,
   ⟨5391, 5407, 1024, 43, 12, 1, false⟩, ⟨5407, 5423, 1024, 43, 12, 1, false⟩,
   ⟨5423, 5439, 1024, 43, 12, 1, false⟩, ⟨5439, 5455, 1024, 43, 12, 1, false⟩,
   ⟨5455, 5479, 1024, 43, 13, 1, false⟩]
private def b5bh_06b_od2_g0_boxes : List OddFastBox :=
  b5bh_06b_od2_g0_boxes_c0 ++ b5bh_06b_od2_g0_boxes_c1
private theorem b5bh_06b_od2_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bh_06b_pPos b5bh_06b_pNeg b5bh_06b_pPosCol b5bh_06b_pNegCol
      41444 41472 111190 111255 80000 2 48 1 5479 1024
      4655 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bh_06b_pPos b5bh_06b_pNeg b5bh_06b_pPosCol b5bh_06b_pNegCol
      41444 41472 111190 111255 80000 2 48 1 5479 1024
      3911 1024 (b5bh_06b_od2_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_59 <|
  hr
private theorem b5bh_06b_od2_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bh_06b_pPos b5bh_06b_pNeg b5bh_06b_pPosCol b5bh_06b_pNegCol
      41444 41472 111190 111255 80000 2 48 1 5479 1024
      4655 1024 b5bh_06b_od2_g0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_83 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_84 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_85 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_86 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_87 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_88 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_89 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_90 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_91 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_92 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_93 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_94 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_95 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_96 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_97 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_98 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_99 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_100 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_101 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_102 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_103 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_104 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_105 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_106 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_107 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_108 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_109 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od2_g0_110 <|
  checkOddSegFast_nil (by decide)
private theorem b5bh_06b_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bh_06b_pPos b5bh_06b_pNeg b5bh_06b_pPosCol b5bh_06b_pNegCol
      41444 41472 111190 111255 80000 2 48 1 5479 1024
      3911 1024 b5bh_06b_od2_g0_boxes = true :=
  b5bh_06b_od2_g0_ok_s0 <|
  b5bh_06b_od2_g0_ok_last

private theorem b5bh_06b_od2_g0 :
    OnRect 41444 41472 111190 111255 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5bh_06b_alpha 48 1 2
        3911 1024 5479 1024) :=
  b5bh_06b_gOddSeg 2 3911 1024 (by decide) 5479 1024 (by decide)
    b5bh_06b_od2_g0_boxes rfl b5bh_06b_od2_g0_ok

private theorem b5bh_06b_od3_g0_0 :
    b5bh_06b_odBoxOk 3
      ⟨256, 257, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private def b5bh_06b_od3_g0_boxes : List OddFastBox :=
  [⟨256, 257, 64, 44, 15, 1, true⟩]
private theorem b5bh_06b_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bh_06b_pPos b5bh_06b_pNeg b5bh_06b_pPosCol b5bh_06b_pNegCol
      41444 41472 111190 111255 80000 3 48 1 257 64 256 64 b5bh_06b_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b5bh_06b_od3_g0 :
    OnRect 41444 41472 111190 111255 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5bh_06b_alpha 48 1 3
        256 64 257 64) :=
  b5bh_06b_gOddSeg 3 256 64 (by decide) 257 64 (by decide)
    b5bh_06b_od3_g0_boxes rfl b5bh_06b_od3_g0_ok

private theorem b5bh_06b_od3_g1_0 :
    b5bh_06b_odBoxOk 3
      ⟨4522, 4537, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_1 :
    b5bh_06b_odBoxOk 3
      ⟨4537, 4552, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_2 :
    b5bh_06b_odBoxOk 3
      ⟨4552, 4567, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_3 :
    b5bh_06b_odBoxOk 3
      ⟨4567, 4582, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_4 :
    b5bh_06b_odBoxOk 3
      ⟨4582, 4597, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_5 :
    b5bh_06b_odBoxOk 3
      ⟨4597, 4612, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_6 :
    b5bh_06b_odBoxOk 3
      ⟨9224, 9239, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_7 :
    b5bh_06b_odBoxOk 3
      ⟨9239, 9254, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_8 :
    b5bh_06b_odBoxOk 3
      ⟨9254, 9269, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_9 :
    b5bh_06b_odBoxOk 3
      ⟨9269, 9284, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_10 :
    b5bh_06b_odBoxOk 3
      ⟨9284, 9299, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_11 :
    b5bh_06b_odBoxOk 3
      ⟨9299, 9314, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_12 :
    b5bh_06b_odBoxOk 3
      ⟨9314, 9329, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_13 :
    b5bh_06b_odBoxOk 3
      ⟨9329, 9344, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_14 :
    b5bh_06b_odBoxOk 3
      ⟨9344, 9359, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_15 :
    b5bh_06b_odBoxOk 3
      ⟨9359, 9374, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_16 :
    b5bh_06b_odBoxOk 3
      ⟨9374, 9389, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_17 :
    b5bh_06b_odBoxOk 3
      ⟨9389, 9404, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_18 :
    b5bh_06b_odBoxOk 3
      ⟨9404, 9419, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_19 :
    b5bh_06b_odBoxOk 3
      ⟨9419, 9434, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_20 :
    b5bh_06b_odBoxOk 3
      ⟨9434, 9449, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_21 :
    b5bh_06b_odBoxOk 3
      ⟨9449, 9464, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_22 :
    b5bh_06b_odBoxOk 3
      ⟨9464, 9479, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_23 :
    b5bh_06b_odBoxOk 3
      ⟨9479, 9494, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_24 :
    b5bh_06b_odBoxOk 3
      ⟨9494, 9509, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_25 :
    b5bh_06b_odBoxOk 3
      ⟨9509, 9524, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_26 :
    b5bh_06b_odBoxOk 3
      ⟨9524, 9539, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_27 :
    b5bh_06b_odBoxOk 3
      ⟨9539, 9554, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_28 :
    b5bh_06b_odBoxOk 3
      ⟨9554, 9569, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_29 :
    b5bh_06b_odBoxOk 3
      ⟨9569, 9584, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_30 :
    b5bh_06b_odBoxOk 3
      ⟨9584, 9599, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_31 :
    b5bh_06b_odBoxOk 3
      ⟨9599, 9614, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_32 :
    b5bh_06b_odBoxOk 3
      ⟨4807, 4822, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_33 :
    b5bh_06b_odBoxOk 3
      ⟨4822, 4837, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_34 :
    b5bh_06b_odBoxOk 3
      ⟨4837, 4852, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_35 :
    b5bh_06b_odBoxOk 3
      ⟨4852, 4867, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_36 :
    b5bh_06b_odBoxOk 3
      ⟨4867, 4882, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_37 :
    b5bh_06b_odBoxOk 3
      ⟨4882, 4897, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_38 :
    b5bh_06b_odBoxOk 3
      ⟨4897, 4912, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_39 :
    b5bh_06b_odBoxOk 3
      ⟨4912, 4927, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_40 :
    b5bh_06b_odBoxOk 3
      ⟨4927, 4942, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_41 :
    b5bh_06b_odBoxOk 3
      ⟨4942, 4957, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_42 :
    b5bh_06b_odBoxOk 3
      ⟨4957, 4972, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_43 :
    b5bh_06b_odBoxOk 3
      ⟨4972, 4987, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g1_44 :
    b5bh_06b_odBoxOk 3
      ⟨4987, 5002, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def b5bh_06b_od3_g1_boxes : List OddFastBox :=
  [⟨4522, 4537, 1024, 44, 12, 1, true⟩, ⟨4537, 4552, 1024, 44, 13, 1, true⟩,
   ⟨4552, 4567, 1024, 44, 13, 1, true⟩, ⟨4567, 4582, 1024, 44, 13, 1, true⟩,
   ⟨4582, 4597, 1024, 44, 14, 1, true⟩, ⟨4597, 4612, 1024, 44, 14, 1, true⟩,
   ⟨9224, 9239, 2048, 50, 13, 1, false⟩, ⟨9239, 9254, 2048, 50, 13, 1, false⟩,
   ⟨9254, 9269, 2048, 50, 14, 1, false⟩, ⟨9269, 9284, 2048, 50, 14, 1, false⟩,
   ⟨9284, 9299, 2048, 50, 14, 1, false⟩, ⟨9299, 9314, 2048, 50, 14, 1, false⟩,
   ⟨9314, 9329, 2048, 50, 14, 1, false⟩, ⟨9329, 9344, 2048, 50, 14, 1, false⟩,
   ⟨9344, 9359, 2048, 50, 14, 1, false⟩, ⟨9359, 9374, 2048, 50, 14, 1, false⟩,
   ⟨9374, 9389, 2048, 50, 14, 1, false⟩, ⟨9389, 9404, 2048, 50, 14, 1, false⟩,
   ⟨9404, 9419, 2048, 50, 14, 1, false⟩, ⟨9419, 9434, 2048, 50, 14, 1, false⟩,
   ⟨9434, 9449, 2048, 50, 14, 1, false⟩, ⟨9449, 9464, 2048, 50, 14, 1, false⟩,
   ⟨9464, 9479, 2048, 50, 14, 1, false⟩, ⟨9479, 9494, 2048, 50, 14, 1, false⟩,
   ⟨9494, 9509, 2048, 50, 14, 1, false⟩, ⟨9509, 9524, 2048, 50, 14, 1, false⟩,
   ⟨9524, 9539, 2048, 50, 14, 1, false⟩, ⟨9539, 9554, 2048, 50, 13, 1, false⟩,
   ⟨9554, 9569, 2048, 50, 13, 1, false⟩, ⟨9569, 9584, 2048, 50, 13, 1, false⟩,
   ⟨9584, 9599, 2048, 50, 13, 1, false⟩, ⟨9599, 9614, 2048, 50, 13, 1, false⟩,
   ⟨4807, 4822, 1024, 44, 16, 1, false⟩, ⟨4822, 4837, 1024, 44, 14, 1, false⟩,
   ⟨4837, 4852, 1024, 44, 14, 1, false⟩, ⟨4852, 4867, 1024, 44, 14, 1, false⟩,
   ⟨4867, 4882, 1024, 44, 14, 1, false⟩, ⟨4882, 4897, 1024, 44, 13, 1, false⟩,
   ⟨4897, 4912, 1024, 44, 13, 1, false⟩, ⟨4912, 4927, 1024, 44, 13, 1, false⟩,
   ⟨4927, 4942, 1024, 44, 13, 1, false⟩, ⟨4942, 4957, 1024, 44, 13, 1, false⟩,
   ⟨4957, 4972, 1024, 44, 12, 1, false⟩, ⟨4972, 4987, 1024, 44, 12, 1, false⟩,
   ⟨4987, 5002, 1024, 44, 12, 1, false⟩]
private theorem b5bh_06b_od3_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bh_06b_pPos b5bh_06b_pNeg b5bh_06b_pPosCol b5bh_06b_pNegCol
      41444 41472 111190 111255 80000 3 48 1 5002 1024 4522 1024 b5bh_06b_od3_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_27 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_28 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_29 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_30 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_31 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_32 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_33 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_34 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_35 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_36 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_37 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_38 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_39 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_40 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_41 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_42 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_43 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g1_44 <|
  checkOddSegFast_nil (by decide)

private theorem b5bh_06b_od3_g1 :
    OnRect 41444 41472 111190 111255 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5bh_06b_alpha 48 1 3
        4522 1024 5002 1024) :=
  b5bh_06b_gOddSeg 3 4522 1024 (by decide) 5002 1024 (by decide)
    b5bh_06b_od3_g1_boxes rfl b5bh_06b_od3_g1_ok

private theorem b5bh_06b_od3_g2_0 :
    b5bh_06b_odBoxOk 3
      ⟨5272, 5291, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g2_1 :
    b5bh_06b_odBoxOk 3
      ⟨5291, 5310, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g2_2 :
    b5bh_06b_odBoxOk 3
      ⟨5310, 5329, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g2_3 :
    b5bh_06b_odBoxOk 3
      ⟨5329, 5348, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g2_4 :
    b5bh_06b_odBoxOk 3
      ⟨5348, 5367, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g2_5 :
    b5bh_06b_odBoxOk 3
      ⟨5367, 5386, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g2_6 :
    b5bh_06b_odBoxOk 3
      ⟨5386, 5405, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g2_7 :
    b5bh_06b_odBoxOk 3
      ⟨5405, 5424, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g2_8 :
    b5bh_06b_odBoxOk 3
      ⟨5424, 5443, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g2_9 :
    b5bh_06b_odBoxOk 3
      ⟨5443, 5462, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g2_10 :
    b5bh_06b_odBoxOk 3
      ⟨5462, 5481, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g2_11 :
    b5bh_06b_odBoxOk 3
      ⟨5481, 5500, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g2_12 :
    b5bh_06b_odBoxOk 3
      ⟨5500, 5519, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g2_13 :
    b5bh_06b_odBoxOk 3
      ⟨5519, 5538, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g2_14 :
    b5bh_06b_odBoxOk 3
      ⟨5538, 5557, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od3_g2_15 :
    b5bh_06b_odBoxOk 3
      ⟨5557, 5576, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private def b5bh_06b_od3_g2_boxes : List OddFastBox :=
  [⟨5272, 5291, 1024, 43, 12, 1, false⟩, ⟨5291, 5310, 1024, 43, 12, 1, false⟩,
   ⟨5310, 5329, 1024, 43, 13, 1, false⟩, ⟨5329, 5348, 1024, 43, 13, 1, false⟩,
   ⟨5348, 5367, 1024, 43, 13, 1, false⟩, ⟨5367, 5386, 1024, 43, 13, 1, false⟩,
   ⟨5386, 5405, 1024, 43, 13, 1, false⟩, ⟨5405, 5424, 1024, 43, 13, 1, false⟩,
   ⟨5424, 5443, 1024, 43, 13, 1, false⟩, ⟨5443, 5462, 1024, 43, 13, 1, false⟩,
   ⟨5462, 5481, 1024, 43, 13, 1, false⟩, ⟨5481, 5500, 1024, 43, 13, 1, false⟩,
   ⟨5500, 5519, 1024, 43, 13, 1, false⟩, ⟨5519, 5538, 1024, 43, 13, 1, false⟩,
   ⟨5538, 5557, 1024, 43, 12, 1, false⟩, ⟨5557, 5576, 1024, 43, 12, 1, false⟩]
private theorem b5bh_06b_od3_g2_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bh_06b_pPos b5bh_06b_pNeg b5bh_06b_pPosCol b5bh_06b_pNegCol
      41444 41472 111190 111255 80000 3 48 1 5576 1024 5272 1024 b5bh_06b_od3_g2_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g2_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g2_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g2_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g2_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g2_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g2_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g2_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g2_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g2_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g2_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g2_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g2_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g2_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g2_13 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g2_14 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od3_g2_15 <|
  checkOddSegFast_nil (by decide)

private theorem b5bh_06b_od3_g2 :
    OnRect 41444 41472 111190 111255 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5bh_06b_alpha 48 1 3
        5272 1024 5576 1024) :=
  b5bh_06b_gOddSeg 3 5272 1024 (by decide) 5576 1024 (by decide)
    b5bh_06b_od3_g2_boxes rfl b5bh_06b_od3_g2_ok

private theorem b5bh_06b_od4_g0_0 :
    b5bh_06b_odBoxOk 4
      ⟨3117, 3123, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_g0_1 :
    b5bh_06b_odBoxOk 4
      ⟨3123, 3129, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_g0_2 :
    b5bh_06b_odBoxOk 4
      ⟨3129, 3132, 512, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_g0_3 :
    b5bh_06b_odBoxOk 4
      ⟨3132, 3135, 512, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_g0_4 :
    b5bh_06b_odBoxOk 4
      ⟨3135, 3138, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_g0_5 :
    b5bh_06b_odBoxOk 4
      ⟨3138, 3141, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_g0_6 :
    b5bh_06b_odBoxOk 4
      ⟨3141, 3144, 512, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_g0_7 :
    b5bh_06b_odBoxOk 4
      ⟨3144, 3147, 512, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_g0_8 :
    b5bh_06b_odBoxOk 4
      ⟨3147, 3150, 512, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_g0_9 :
    b5bh_06b_odBoxOk 4
      ⟨1575, 1578, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_g0_10 :
    b5bh_06b_odBoxOk 4
      ⟨6312, 6321, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_g0_11 :
    b5bh_06b_odBoxOk 4
      ⟨6321, 6330, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def b5bh_06b_od4_g0_boxes : List OddFastBox :=
  [⟨3117, 3123, 512, 42, 13, 1, false⟩, ⟨3123, 3129, 512, 42, 14, 1, false⟩,
   ⟨3129, 3132, 512, 48, 13, 1, false⟩, ⟨3132, 3135, 512, 48, 13, 1, false⟩,
   ⟨3135, 3138, 512, 48, 14, 1, false⟩, ⟨3138, 3141, 512, 48, 14, 1, false⟩,
   ⟨3141, 3144, 512, 48, 14, 1, false⟩, ⟨3144, 3147, 512, 48, 13, 1, false⟩,
   ⟨3147, 3150, 512, 48, 13, 1, false⟩, ⟨1575, 1578, 256, 42, 15, 1, false⟩,
   ⟨6312, 6321, 1024, 42, 12, 1, false⟩, ⟨6321, 6330, 1024, 42, 12, 1, false⟩]
private theorem b5bh_06b_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bh_06b_pPos b5bh_06b_pNeg b5bh_06b_pPosCol b5bh_06b_pNegCol
      41444 41472 111190 111255 80000 4 48 1 6330 1024 3117 512 b5bh_06b_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od4_g0_11 <|
  checkOddSegFast_nil (by decide)

private theorem b5bh_06b_od4_g0 :
    OnRect 41444 41472 111190 111255 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5bh_06b_alpha 48 1 4
        3117 512 6330 1024) :=
  b5bh_06b_gOddSeg 4 3117 512 (by decide) 6330 1024 (by decide)
    b5bh_06b_od4_g0_boxes rfl b5bh_06b_od4_g0_ok

private theorem b5bh_06b_od5_g0_0 :
    b5bh_06b_odBoxOk 5
      ⟨6503, 6519, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od5_g0_1 :
    b5bh_06b_odBoxOk 5
      ⟨6519, 6535, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od5_g0_2 :
    b5bh_06b_odBoxOk 5
      ⟨6535, 6551, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od5_g0_3 :
    b5bh_06b_odBoxOk 5
      ⟨6551, 6567, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od5_g0_4 :
    b5bh_06b_odBoxOk 5
      ⟨6567, 6583, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od5_g0_5 :
    b5bh_06b_odBoxOk 5
      ⟨6583, 6599, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od5_g0_6 :
    b5bh_06b_odBoxOk 5
      ⟨6599, 6615, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od5_g0_7 :
    b5bh_06b_odBoxOk 5
      ⟨6615, 6631, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private def b5bh_06b_od5_g0_boxes : List OddFastBox :=
  [⟨6503, 6519, 1024, 42, 13, 1, true⟩, ⟨6519, 6535, 1024, 42, 14, 1, true⟩,
   ⟨6535, 6551, 1024, 42, 14, 1, true⟩, ⟨6551, 6567, 1024, 42, 14, 1, true⟩,
   ⟨6567, 6583, 1024, 42, 14, 1, true⟩, ⟨6583, 6599, 1024, 42, 14, 1, true⟩,
   ⟨6599, 6615, 1024, 42, 13, 1, true⟩, ⟨6615, 6631, 1024, 42, 13, 1, true⟩]
private theorem b5bh_06b_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bh_06b_pPos b5bh_06b_pNeg b5bh_06b_pPosCol b5bh_06b_pNegCol
      41444 41472 111190 111255 80000 5 48 1 6631 1024 6503 1024 b5bh_06b_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od5_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem b5bh_06b_od5_g0 :
    OnRect 41444 41472 111190 111255 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5bh_06b_alpha 48 1 5
        6503 1024 6631 1024) :=
  b5bh_06b_gOddSeg 5 6503 1024 (by decide) 6631 1024 (by decide)
    b5bh_06b_od5_g0_boxes rfl b5bh_06b_od5_g0_ok

private theorem b5bh_06b_od5_g1_0 :
    b5bh_06b_odBoxOk 5
      ⟨7025, 7037, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od5_g1_1 :
    b5bh_06b_odBoxOk 5
      ⟨7037, 7049, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od5_g1_2 :
    b5bh_06b_odBoxOk 5
      ⟨7049, 7061, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od5_g1_3 :
    b5bh_06b_odBoxOk 5
      ⟨7061, 7073, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od5_g1_4 :
    b5bh_06b_odBoxOk 5
      ⟨7073, 7085, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od5_g1_5 :
    b5bh_06b_odBoxOk 5
      ⟨7085, 7091, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od5_g1_6 :
    b5bh_06b_odBoxOk 5
      ⟨7091, 7097, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od5_g1_7 :
    b5bh_06b_odBoxOk 5
      ⟨7097, 7103, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od5_g1_8 :
    b5bh_06b_odBoxOk 5
      ⟨7103, 7109, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od5_g1_9 :
    b5bh_06b_odBoxOk 5
      ⟨7109, 7115, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od5_g1_10 :
    b5bh_06b_odBoxOk 5
      ⟨7115, 7121, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od5_g1_11 :
    b5bh_06b_odBoxOk 5
      ⟨7121, 7127, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od5_g1_12 :
    b5bh_06b_odBoxOk 5
      ⟨7127, 7133, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od5_g1_13 :
    b5bh_06b_odBoxOk 5
      ⟨7133, 7139, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od5_g1_14 :
    b5bh_06b_odBoxOk 5
      ⟨7139, 7145, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od5_g1_15 :
    b5bh_06b_odBoxOk 5
      ⟨7145, 7151, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od5_g1_16 :
    b5bh_06b_odBoxOk 5
      ⟨7151, 7157, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od5_g1_17 :
    b5bh_06b_odBoxOk 5
      ⟨7157, 7163, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od5_g1_18 :
    b5bh_06b_odBoxOk 5
      ⟨7163, 7169, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od5_g1_19 :
    b5bh_06b_odBoxOk 5
      ⟨7169, 7181, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od5_g1_20 :
    b5bh_06b_odBoxOk 5
      ⟨7181, 7193, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od5_g1_21 :
    b5bh_06b_odBoxOk 5
      ⟨7193, 7205, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od5_g1_22 :
    b5bh_06b_odBoxOk 5
      ⟨7205, 7217, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private def b5bh_06b_od5_g1_boxes : List OddFastBox :=
  [⟨7025, 7037, 1024, 42, 12, 1, false⟩, ⟨7037, 7049, 1024, 42, 12, 1, false⟩,
   ⟨7049, 7061, 1024, 42, 13, 1, false⟩, ⟨7061, 7073, 1024, 42, 14, 1, false⟩,
   ⟨7073, 7085, 1024, 42, 15, 1, false⟩, ⟨7085, 7091, 1024, 48, 13, 1, false⟩,
   ⟨7091, 7097, 1024, 48, 13, 1, false⟩, ⟨7097, 7103, 1024, 48, 13, 1, false⟩,
   ⟨7103, 7109, 1024, 48, 13, 1, false⟩, ⟨7109, 7115, 1024, 48, 14, 1, false⟩,
   ⟨7115, 7121, 1024, 48, 14, 1, false⟩, ⟨7121, 7127, 1024, 48, 14, 1, false⟩,
   ⟨7127, 7133, 1024, 48, 14, 1, false⟩, ⟨7133, 7139, 1024, 48, 14, 1, false⟩,
   ⟨7139, 7145, 1024, 48, 14, 1, false⟩, ⟨7145, 7151, 1024, 48, 14, 1, false⟩,
   ⟨7151, 7157, 1024, 48, 13, 1, false⟩, ⟨7157, 7163, 1024, 48, 13, 1, false⟩,
   ⟨7163, 7169, 1024, 48, 13, 1, false⟩, ⟨7169, 7181, 1024, 41, 14, 1, false⟩,
   ⟨7181, 7193, 1024, 41, 13, 1, false⟩, ⟨7193, 7205, 1024, 41, 12, 1, false⟩,
   ⟨7205, 7217, 1024, 41, 12, 1, false⟩]
private theorem b5bh_06b_od5_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bh_06b_pPos b5bh_06b_pNeg b5bh_06b_pPosCol b5bh_06b_pNegCol
      41444 41472 111190 111255 80000 5 48 1 7217 1024 7025 1024 b5bh_06b_od5_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od5_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od5_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od5_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od5_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od5_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od5_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od5_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od5_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od5_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od5_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od5_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od5_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od5_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od5_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od5_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od5_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od5_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od5_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od5_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od5_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od5_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od5_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od5_g1_22 <|
  checkOddSegFast_nil (by decide)

private theorem b5bh_06b_od5_g1 :
    OnRect 41444 41472 111190 111255 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5bh_06b_alpha 48 1 5
        7025 1024 7217 1024) :=
  b5bh_06b_gOddSeg 5 7025 1024 (by decide) 7217 1024 (by decide)
    b5bh_06b_od5_g1_boxes rfl b5bh_06b_od5_g1_ok

private theorem b5bh_06b_od6_g0_0 :
    b5bh_06b_odBoxOk 6
      ⟨3977, 3983, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od6_g0_1 :
    b5bh_06b_odBoxOk 6
      ⟨3983, 3989, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od6_g0_2 :
    b5bh_06b_odBoxOk 6
      ⟨3989, 3995, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od6_g0_3 :
    b5bh_06b_odBoxOk 6
      ⟨3995, 4001, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private def b5bh_06b_od6_g0_boxes : List OddFastBox :=
  [⟨3977, 3983, 512, 41, 13, 1, false⟩, ⟨3983, 3989, 512, 41, 13, 1, false⟩,
   ⟨3989, 3995, 512, 41, 13, 1, false⟩, ⟨3995, 4001, 512, 41, 13, 1, false⟩]
private theorem b5bh_06b_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bh_06b_pPos b5bh_06b_pNeg b5bh_06b_pPosCol b5bh_06b_pNegCol
      41444 41472 111190 111255 80000 6 48 1 4001 512 3977 512 b5bh_06b_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od6_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b5bh_06b_od6_g0 :
    OnRect 41444 41472 111190 111255 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5bh_06b_alpha 48 1 6
        3977 512 4001 512) :=
  b5bh_06b_gOddSeg 6 3977 512 (by decide) 4001 512 (by decide)
    b5bh_06b_od6_g0_boxes rfl b5bh_06b_od6_g0_ok

private theorem b5bh_06b_od7_g0_0 :
    b5bh_06b_odBoxOk 7
      ⟨4529, 4537, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private def b5bh_06b_od7_g0_boxes : List OddFastBox :=
  [⟨4529, 4537, 512, 40, 12, 1, false⟩]
private theorem b5bh_06b_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bh_06b_pPos b5bh_06b_pNeg b5bh_06b_pPosCol b5bh_06b_pNegCol
      41444 41472 111190 111255 80000 7 48 1 4537 512 4529 512 b5bh_06b_od7_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5bh_06b_od7_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b5bh_06b_od7_g0 :
    OnRect 41444 41472 111190 111255 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5bh_06b_alpha 48 1 7
        4529 512 4537 512) :=
  b5bh_06b_gOddSeg 7 4529 512 (by decide) 4537 512 (by decide)
    b5bh_06b_od7_g0_boxes rfl b5bh_06b_od7_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
