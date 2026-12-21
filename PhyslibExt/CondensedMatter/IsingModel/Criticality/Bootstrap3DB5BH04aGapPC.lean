/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH04aCore

/-!
# Tile-level gap boxes for `b5bh_04a` (windows the parent `pcp047` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b5bh_04a_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b5bh_04a_m11 b5bh_04a_m12 b5bh_04a_m22
      b5bh_04a_m11Col b5bh_04a_m12Col b5bh_04a_m22Col
      b5bh_04a_hsI b5bh_04a_hσI b5bh_04a_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 41416 41444 111060 111125 80000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b5bh_04a_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b5bh_04a_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b5bh_04a_m11 b5bh_04a_m12 b5bh_04a_m22
    b5bh_04a_m11Col b5bh_04a_m12Col b5bh_04a_m22Col
    (by decide) (by decide) (by decide) b5bh_04a_mat_ok
    b5bh_04a_m11Col_ok b5bh_04a_m12Col_ok b5bh_04a_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b5bh_04a_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b5bh_04a_pPos b5bh_04a_pNeg
      b5bh_04a_pPosCol b5bh_04a_pNegCol
      41416 41444 111060 111125 80000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 41416 41444 111060 111125 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5bh_04a_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b5bh_04a_δ0I.Mem s35_scale
      (((111060 + 111125 - (41416 + 41444) : ℤ) : ℝ) / ((2 * 80000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b5bh_04a_hδI.Mem s35_scale
      (((111125 - 111060 + (41444 - 41416) : ℤ) : ℝ) / ((2 * 80000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b5bh_04a_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b5bh_04a_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b5bh_04a_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b5bh_04a_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b5bh_04a_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b5bh_04a_psi_ok
    b5bh_04a_pPosCol_ok b5bh_04a_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b5bh_04a_od0_g0_0 :
    b5bh_04a_odBoxOk 0
      ⟨192, 193, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private def b5bh_04a_od0_g0_boxes : List OddFastBox :=
  [⟨192, 193, 64, 45, 14, 1, false⟩]
private theorem b5bh_04a_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bh_04a_pPos b5bh_04a_pNeg b5bh_04a_pPosCol b5bh_04a_pNegCol
      41416 41444 111060 111125 80000 0 48 1 193 64 192 64 b5bh_04a_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b5bh_04a_od0_g0 :
    OnRect 41416 41444 111060 111125 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5bh_04a_alpha 48 1 0
        192 64 193 64) :=
  b5bh_04a_gOddSeg 0 192 64 (by decide) 193 64 (by decide)
    b5bh_04a_od0_g0_boxes rfl b5bh_04a_od0_g0_ok

private theorem b5bh_04a_od1_g0_0 :
    b5bh_04a_odBoxOk 1
      ⟨256, 257, 128, 46, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od1_g0_1 :
    b5bh_04a_odBoxOk 1
      ⟨257, 258, 128, 46, 9, 1, true⟩ = true := by
  decide +kernel
private def b5bh_04a_od1_g0_boxes : List OddFastBox :=
  [⟨256, 257, 128, 46, 15, 1, true⟩, ⟨257, 258, 128, 46, 9, 1, true⟩]
private theorem b5bh_04a_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bh_04a_pPos b5bh_04a_pNeg b5bh_04a_pPosCol b5bh_04a_pNegCol
      41416 41444 111060 111125 80000 1 48 1 258 128 256 128 b5bh_04a_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od1_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b5bh_04a_od1_g0 :
    OnRect 41416 41444 111060 111125 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5bh_04a_alpha 48 1 1
        256 128 258 128) :=
  b5bh_04a_gOddSeg 1 256 128 (by decide) 258 128 (by decide)
    b5bh_04a_od1_g0_boxes rfl b5bh_04a_od1_g0_ok

private theorem b5bh_04a_od2_g0_0 :
    b5bh_04a_odBoxOk 2
      ⟨3911, 3927, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_1 :
    b5bh_04a_odBoxOk 2
      ⟨3927, 3943, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_2 :
    b5bh_04a_odBoxOk 2
      ⟨3943, 3959, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_3 :
    b5bh_04a_odBoxOk 2
      ⟨3959, 3975, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_4 :
    b5bh_04a_odBoxOk 2
      ⟨3975, 3991, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_5 :
    b5bh_04a_odBoxOk 2
      ⟨3991, 4007, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_6 :
    b5bh_04a_odBoxOk 2
      ⟨4007, 4023, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_7 :
    b5bh_04a_odBoxOk 2
      ⟨4023, 4039, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_8 :
    b5bh_04a_odBoxOk 2
      ⟨4039, 4055, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_9 :
    b5bh_04a_odBoxOk 2
      ⟨4055, 4063, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_10 :
    b5bh_04a_odBoxOk 2
      ⟨4063, 4071, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_11 :
    b5bh_04a_odBoxOk 2
      ⟨4071, 4079, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_12 :
    b5bh_04a_odBoxOk 2
      ⟨4079, 4087, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_13 :
    b5bh_04a_odBoxOk 2
      ⟨4087, 4095, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_14 :
    b5bh_04a_odBoxOk 2
      ⟨4095, 4103, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_15 :
    b5bh_04a_odBoxOk 2
      ⟨4103, 4111, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_16 :
    b5bh_04a_odBoxOk 2
      ⟨4111, 4119, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_17 :
    b5bh_04a_odBoxOk 2
      ⟨4119, 4127, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_18 :
    b5bh_04a_odBoxOk 2
      ⟨4127, 4135, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_19 :
    b5bh_04a_odBoxOk 2
      ⟨4135, 4143, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_20 :
    b5bh_04a_odBoxOk 2
      ⟨4143, 4151, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_21 :
    b5bh_04a_odBoxOk 2
      ⟨4151, 4159, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_22 :
    b5bh_04a_odBoxOk 2
      ⟨4159, 4167, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_23 :
    b5bh_04a_odBoxOk 2
      ⟨4167, 4175, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_24 :
    b5bh_04a_odBoxOk 2
      ⟨4175, 4183, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_25 :
    b5bh_04a_odBoxOk 2
      ⟨4183, 4191, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_26 :
    b5bh_04a_odBoxOk 2
      ⟨4191, 4199, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_27 :
    b5bh_04a_odBoxOk 2
      ⟨4199, 4215, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_28 :
    b5bh_04a_odBoxOk 2
      ⟨4215, 4231, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_29 :
    b5bh_04a_odBoxOk 2
      ⟨4231, 4247, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_30 :
    b5bh_04a_odBoxOk 2
      ⟨4247, 4263, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_31 :
    b5bh_04a_odBoxOk 2
      ⟨4263, 4279, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_32 :
    b5bh_04a_odBoxOk 2
      ⟨4279, 4295, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_33 :
    b5bh_04a_odBoxOk 2
      ⟨4295, 4311, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_34 :
    b5bh_04a_odBoxOk 2
      ⟨4311, 4327, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_35 :
    b5bh_04a_odBoxOk 2
      ⟨4327, 4343, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_36 :
    b5bh_04a_odBoxOk 2
      ⟨4343, 4359, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_37 :
    b5bh_04a_odBoxOk 2
      ⟨4359, 4375, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_38 :
    b5bh_04a_odBoxOk 2
      ⟨4375, 4391, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_39 :
    b5bh_04a_odBoxOk 2
      ⟨4391, 4407, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_40 :
    b5bh_04a_odBoxOk 2
      ⟨4407, 4423, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_41 :
    b5bh_04a_odBoxOk 2
      ⟨4423, 4439, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_42 :
    b5bh_04a_odBoxOk 2
      ⟨4439, 4455, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_43 :
    b5bh_04a_odBoxOk 2
      ⟨4455, 4471, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_44 :
    b5bh_04a_odBoxOk 2
      ⟨4471, 4487, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_45 :
    b5bh_04a_odBoxOk 2
      ⟨4487, 4503, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_46 :
    b5bh_04a_odBoxOk 2
      ⟨4503, 4519, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_47 :
    b5bh_04a_odBoxOk 2
      ⟨4519, 4535, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_48 :
    b5bh_04a_odBoxOk 2
      ⟨4535, 4551, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_49 :
    b5bh_04a_odBoxOk 2
      ⟨4551, 4567, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_50 :
    b5bh_04a_odBoxOk 2
      ⟨4567, 4583, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_51 :
    b5bh_04a_odBoxOk 2
      ⟨4583, 4599, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_52 :
    b5bh_04a_odBoxOk 2
      ⟨4599, 4615, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_53 :
    b5bh_04a_odBoxOk 2
      ⟨4615, 4631, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_54 :
    b5bh_04a_odBoxOk 2
      ⟨4631, 4647, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_55 :
    b5bh_04a_odBoxOk 2
      ⟨4647, 4663, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_56 :
    b5bh_04a_odBoxOk 2
      ⟨4663, 4679, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_57 :
    b5bh_04a_odBoxOk 2
      ⟨4679, 4695, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_58 :
    b5bh_04a_odBoxOk 2
      ⟨4695, 4711, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_59 :
    b5bh_04a_odBoxOk 2
      ⟨4711, 4727, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_60 :
    b5bh_04a_odBoxOk 2
      ⟨4727, 4743, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_61 :
    b5bh_04a_odBoxOk 2
      ⟨4743, 4759, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_62 :
    b5bh_04a_odBoxOk 2
      ⟨4759, 4775, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_63 :
    b5bh_04a_odBoxOk 2
      ⟨4775, 4791, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_64 :
    b5bh_04a_odBoxOk 2
      ⟨4791, 4807, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_65 :
    b5bh_04a_odBoxOk 2
      ⟨4807, 4823, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_66 :
    b5bh_04a_odBoxOk 2
      ⟨4823, 4839, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_67 :
    b5bh_04a_odBoxOk 2
      ⟨4839, 4855, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_68 :
    b5bh_04a_odBoxOk 2
      ⟨4855, 4871, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_69 :
    b5bh_04a_odBoxOk 2
      ⟨4871, 4887, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_70 :
    b5bh_04a_odBoxOk 2
      ⟨4887, 4903, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_71 :
    b5bh_04a_odBoxOk 2
      ⟨4903, 4919, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_72 :
    b5bh_04a_odBoxOk 2
      ⟨4919, 4935, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_73 :
    b5bh_04a_odBoxOk 2
      ⟨4935, 4951, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_74 :
    b5bh_04a_odBoxOk 2
      ⟨4951, 4967, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_75 :
    b5bh_04a_odBoxOk 2
      ⟨4967, 4983, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_76 :
    b5bh_04a_odBoxOk 2
      ⟨4983, 4999, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_77 :
    b5bh_04a_odBoxOk 2
      ⟨4999, 5015, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_78 :
    b5bh_04a_odBoxOk 2
      ⟨5015, 5031, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_79 :
    b5bh_04a_odBoxOk 2
      ⟨5031, 5047, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_80 :
    b5bh_04a_odBoxOk 2
      ⟨5047, 5063, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_81 :
    b5bh_04a_odBoxOk 2
      ⟨5063, 5079, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_82 :
    b5bh_04a_odBoxOk 2
      ⟨5079, 5095, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_83 :
    b5bh_04a_odBoxOk 2
      ⟨5095, 5111, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_84 :
    b5bh_04a_odBoxOk 2
      ⟨5111, 5127, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_85 :
    b5bh_04a_odBoxOk 2
      ⟨5127, 5143, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_86 :
    b5bh_04a_odBoxOk 2
      ⟨5143, 5159, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_87 :
    b5bh_04a_odBoxOk 2
      ⟨5159, 5175, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_88 :
    b5bh_04a_odBoxOk 2
      ⟨5175, 5191, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_89 :
    b5bh_04a_odBoxOk 2
      ⟨5191, 5207, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_90 :
    b5bh_04a_odBoxOk 2
      ⟨5207, 5223, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_91 :
    b5bh_04a_odBoxOk 2
      ⟨5223, 5239, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_92 :
    b5bh_04a_odBoxOk 2
      ⟨5239, 5255, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_93 :
    b5bh_04a_odBoxOk 2
      ⟨5255, 5271, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_94 :
    b5bh_04a_odBoxOk 2
      ⟨5271, 5287, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_95 :
    b5bh_04a_odBoxOk 2
      ⟨5287, 5303, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_96 :
    b5bh_04a_odBoxOk 2
      ⟨5303, 5319, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_97 :
    b5bh_04a_odBoxOk 2
      ⟨5319, 5335, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_98 :
    b5bh_04a_odBoxOk 2
      ⟨5335, 5351, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_99 :
    b5bh_04a_odBoxOk 2
      ⟨5351, 5367, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_100 :
    b5bh_04a_odBoxOk 2
      ⟨5367, 5383, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_101 :
    b5bh_04a_odBoxOk 2
      ⟨5383, 5399, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_102 :
    b5bh_04a_odBoxOk 2
      ⟨5399, 5415, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_103 :
    b5bh_04a_odBoxOk 2
      ⟨5415, 5431, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_104 :
    b5bh_04a_odBoxOk 2
      ⟨5431, 5447, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_105 :
    b5bh_04a_odBoxOk 2
      ⟨5447, 5463, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od2_g0_106 :
    b5bh_04a_odBoxOk 2
      ⟨5463, 5479, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private def b5bh_04a_od2_g0_boxes_c0 : List OddFastBox :=
  [⟨3911, 3927, 1024, 45, 13, 1, false⟩, ⟨3927, 3943, 1024, 45, 13, 1, false⟩,
   ⟨3943, 3959, 1024, 45, 13, 1, false⟩, ⟨3959, 3975, 1024, 45, 13, 1, false⟩,
   ⟨3975, 3991, 1024, 45, 13, 1, false⟩, ⟨3991, 4007, 1024, 45, 13, 1, false⟩,
   ⟨4007, 4023, 1024, 45, 14, 1, false⟩, ⟨4023, 4039, 1024, 45, 15, 1, false⟩,
   ⟨4039, 4055, 1024, 45, 15, 1, false⟩, ⟨4055, 4063, 1024, 45, 13, 1, false⟩,
   ⟨4063, 4071, 1024, 45, 13, 1, false⟩, ⟨4071, 4079, 1024, 45, 13, 1, false⟩,
   ⟨4079, 4087, 1024, 45, 13, 1, false⟩, ⟨4087, 4095, 1024, 45, 13, 1, false⟩,
   ⟨4095, 4103, 1024, 45, 13, 1, false⟩, ⟨4103, 4111, 1024, 44, 13, 1, false⟩,
   ⟨4111, 4119, 1024, 44, 13, 1, false⟩, ⟨4119, 4127, 1024, 44, 13, 1, false⟩,
   ⟨4127, 4135, 1024, 44, 13, 1, false⟩, ⟨4135, 4143, 1024, 44, 13, 1, false⟩,
   ⟨4143, 4151, 1024, 44, 13, 1, false⟩, ⟨4151, 4159, 1024, 44, 13, 1, false⟩,
   ⟨4159, 4167, 1024, 44, 13, 1, false⟩, ⟨4167, 4175, 1024, 44, 13, 1, false⟩,
   ⟨4175, 4183, 1024, 44, 13, 1, false⟩, ⟨4183, 4191, 1024, 44, 13, 1, false⟩,
   ⟨4191, 4199, 1024, 44, 13, 1, false⟩, ⟨4199, 4215, 1024, 44, 15, 1, false⟩,
   ⟨4215, 4231, 1024, 44, 15, 1, false⟩, ⟨4231, 4247, 1024, 44, 15, 1, false⟩,
   ⟨4247, 4263, 1024, 44, 14, 1, false⟩, ⟨4263, 4279, 1024, 44, 14, 1, false⟩,
   ⟨4279, 4295, 1024, 44, 14, 1, false⟩, ⟨4295, 4311, 1024, 44, 13, 1, false⟩,
   ⟨4311, 4327, 1024, 44, 13, 1, false⟩, ⟨4327, 4343, 1024, 44, 13, 1, false⟩,
   ⟨4343, 4359, 1024, 44, 13, 1, false⟩, ⟨4359, 4375, 1024, 44, 13, 1, false⟩,
   ⟨4375, 4391, 1024, 44, 13, 1, false⟩, ⟨4391, 4407, 1024, 44, 13, 1, false⟩,
   ⟨4407, 4423, 1024, 44, 13, 1, false⟩, ⟨4423, 4439, 1024, 44, 13, 1, false⟩,
   ⟨4439, 4455, 1024, 44, 13, 1, false⟩, ⟨4455, 4471, 1024, 44, 13, 1, false⟩,
   ⟨4471, 4487, 1024, 44, 13, 1, false⟩, ⟨4487, 4503, 1024, 44, 13, 1, false⟩,
   ⟨4503, 4519, 1024, 44, 13, 1, false⟩, ⟨4519, 4535, 1024, 44, 13, 1, false⟩,
   ⟨4535, 4551, 1024, 44, 13, 1, false⟩, ⟨4551, 4567, 1024, 44, 13, 1, false⟩,
   ⟨4567, 4583, 1024, 44, 13, 1, false⟩, ⟨4583, 4599, 1024, 44, 13, 1, false⟩,
   ⟨4599, 4615, 1024, 44, 13, 1, false⟩, ⟨4615, 4631, 1024, 44, 13, 1, false⟩,
   ⟨4631, 4647, 1024, 44, 13, 1, false⟩, ⟨4647, 4663, 1024, 44, 13, 1, false⟩,
   ⟨4663, 4679, 1024, 44, 13, 1, false⟩, ⟨4679, 4695, 1024, 44, 13, 1, false⟩,
   ⟨4695, 4711, 1024, 44, 13, 1, false⟩, ⟨4711, 4727, 1024, 44, 13, 1, false⟩]
private def b5bh_04a_od2_g0_boxes_c1 : List OddFastBox :=
  [⟨4727, 4743, 1024, 44, 13, 1, false⟩, ⟨4743, 4759, 1024, 44, 13, 1, false⟩,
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
   ⟨5271, 5287, 1024, 43, 13, 1, false⟩, ⟨5287, 5303, 1024, 43, 13, 1, false⟩,
   ⟨5303, 5319, 1024, 43, 12, 1, false⟩, ⟨5319, 5335, 1024, 43, 12, 1, false⟩,
   ⟨5335, 5351, 1024, 43, 12, 1, false⟩, ⟨5351, 5367, 1024, 43, 12, 1, false⟩,
   ⟨5367, 5383, 1024, 43, 12, 1, false⟩, ⟨5383, 5399, 1024, 43, 12, 1, false⟩,
   ⟨5399, 5415, 1024, 43, 12, 1, false⟩, ⟨5415, 5431, 1024, 43, 12, 1, false⟩,
   ⟨5431, 5447, 1024, 43, 12, 1, false⟩, ⟨5447, 5463, 1024, 43, 12, 1, false⟩,
   ⟨5463, 5479, 1024, 43, 12, 1, false⟩]
private def b5bh_04a_od2_g0_boxes : List OddFastBox :=
  b5bh_04a_od2_g0_boxes_c0 ++ b5bh_04a_od2_g0_boxes_c1
private theorem b5bh_04a_od2_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bh_04a_pPos b5bh_04a_pNeg b5bh_04a_pPosCol b5bh_04a_pNegCol
      41416 41444 111060 111125 80000 2 48 1 5479 1024
      4727 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bh_04a_pPos b5bh_04a_pNeg b5bh_04a_pPosCol b5bh_04a_pNegCol
      41416 41444 111060 111125 80000 2 48 1 5479 1024
      3911 1024 (b5bh_04a_od2_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_59 <|
  hr
private theorem b5bh_04a_od2_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bh_04a_pPos b5bh_04a_pNeg b5bh_04a_pPosCol b5bh_04a_pNegCol
      41416 41444 111060 111125 80000 2 48 1 5479 1024
      4727 1024 b5bh_04a_od2_g0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_83 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_84 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_85 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_86 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_87 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_88 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_89 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_90 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_91 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_92 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_93 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_94 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_95 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_96 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_97 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_98 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_99 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_100 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_101 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_102 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_103 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_104 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_105 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od2_g0_106 <|
  checkOddSegFast_nil (by decide)
private theorem b5bh_04a_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bh_04a_pPos b5bh_04a_pNeg b5bh_04a_pPosCol b5bh_04a_pNegCol
      41416 41444 111060 111125 80000 2 48 1 5479 1024
      3911 1024 b5bh_04a_od2_g0_boxes = true :=
  b5bh_04a_od2_g0_ok_s0 <|
  b5bh_04a_od2_g0_ok_last

private theorem b5bh_04a_od2_g0 :
    OnRect 41416 41444 111060 111125 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5bh_04a_alpha 48 1 2
        3911 1024 5479 1024) :=
  b5bh_04a_gOddSeg 2 3911 1024 (by decide) 5479 1024 (by decide)
    b5bh_04a_od2_g0_boxes rfl b5bh_04a_od2_g0_ok

private theorem b5bh_04a_od3_g0_0 :
    b5bh_04a_odBoxOk 3
      ⟨256, 257, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private def b5bh_04a_od3_g0_boxes : List OddFastBox :=
  [⟨256, 257, 64, 44, 15, 1, true⟩]
private theorem b5bh_04a_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bh_04a_pPos b5bh_04a_pNeg b5bh_04a_pPosCol b5bh_04a_pNegCol
      41416 41444 111060 111125 80000 3 48 1 257 64 256 64 b5bh_04a_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b5bh_04a_od3_g0 :
    OnRect 41416 41444 111060 111125 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5bh_04a_alpha 48 1 3
        256 64 257 64) :=
  b5bh_04a_gOddSeg 3 256 64 (by decide) 257 64 (by decide)
    b5bh_04a_od3_g0_boxes rfl b5bh_04a_od3_g0_ok

private theorem b5bh_04a_od3_g1_0 :
    b5bh_04a_odBoxOk 3
      ⟨4522, 4537, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_1 :
    b5bh_04a_odBoxOk 3
      ⟨4537, 4552, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_2 :
    b5bh_04a_odBoxOk 3
      ⟨4552, 4567, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_3 :
    b5bh_04a_odBoxOk 3
      ⟨4567, 4582, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_4 :
    b5bh_04a_odBoxOk 3
      ⟨4582, 4597, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_5 :
    b5bh_04a_odBoxOk 3
      ⟨4597, 4612, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_6 :
    b5bh_04a_odBoxOk 3
      ⟨9224, 9239, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_7 :
    b5bh_04a_odBoxOk 3
      ⟨9239, 9254, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_8 :
    b5bh_04a_odBoxOk 3
      ⟨9254, 9269, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_9 :
    b5bh_04a_odBoxOk 3
      ⟨9269, 9284, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_10 :
    b5bh_04a_odBoxOk 3
      ⟨9284, 9299, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_11 :
    b5bh_04a_odBoxOk 3
      ⟨9299, 9314, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_12 :
    b5bh_04a_odBoxOk 3
      ⟨9314, 9329, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_13 :
    b5bh_04a_odBoxOk 3
      ⟨9329, 9344, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_14 :
    b5bh_04a_odBoxOk 3
      ⟨9344, 9359, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_15 :
    b5bh_04a_odBoxOk 3
      ⟨9359, 9374, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_16 :
    b5bh_04a_odBoxOk 3
      ⟨9374, 9389, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_17 :
    b5bh_04a_odBoxOk 3
      ⟨9389, 9404, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_18 :
    b5bh_04a_odBoxOk 3
      ⟨9404, 9419, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_19 :
    b5bh_04a_odBoxOk 3
      ⟨9419, 9434, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_20 :
    b5bh_04a_odBoxOk 3
      ⟨9434, 9449, 2048, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_21 :
    b5bh_04a_odBoxOk 3
      ⟨9449, 9464, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_22 :
    b5bh_04a_odBoxOk 3
      ⟨9464, 9479, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_23 :
    b5bh_04a_odBoxOk 3
      ⟨9479, 9494, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_24 :
    b5bh_04a_odBoxOk 3
      ⟨9494, 9509, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_25 :
    b5bh_04a_odBoxOk 3
      ⟨9509, 9524, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_26 :
    b5bh_04a_odBoxOk 3
      ⟨9524, 9539, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_27 :
    b5bh_04a_odBoxOk 3
      ⟨9539, 9554, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_28 :
    b5bh_04a_odBoxOk 3
      ⟨9554, 9569, 2048, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_29 :
    b5bh_04a_odBoxOk 3
      ⟨9569, 9584, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_30 :
    b5bh_04a_odBoxOk 3
      ⟨9584, 9599, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_31 :
    b5bh_04a_odBoxOk 3
      ⟨9599, 9614, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_32 :
    b5bh_04a_odBoxOk 3
      ⟨9614, 9629, 2048, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_33 :
    b5bh_04a_odBoxOk 3
      ⟨9629, 9659, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_34 :
    b5bh_04a_odBoxOk 3
      ⟨9659, 9689, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_35 :
    b5bh_04a_odBoxOk 3
      ⟨9689, 9719, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_36 :
    b5bh_04a_odBoxOk 3
      ⟨9719, 9749, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_37 :
    b5bh_04a_odBoxOk 3
      ⟨9749, 9779, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_38 :
    b5bh_04a_odBoxOk 3
      ⟨9779, 9809, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_39 :
    b5bh_04a_odBoxOk 3
      ⟨9809, 9839, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_40 :
    b5bh_04a_odBoxOk 3
      ⟨9839, 9869, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_41 :
    b5bh_04a_odBoxOk 3
      ⟨9869, 9899, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_42 :
    b5bh_04a_odBoxOk 3
      ⟨9899, 9929, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_43 :
    b5bh_04a_odBoxOk 3
      ⟨9929, 9959, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g1_44 :
    b5bh_04a_odBoxOk 3
      ⟨9959, 10004, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private def b5bh_04a_od3_g1_boxes : List OddFastBox :=
  [⟨4522, 4537, 1024, 44, 13, 1, true⟩, ⟨4537, 4552, 1024, 44, 13, 1, true⟩,
   ⟨4552, 4567, 1024, 44, 13, 1, true⟩, ⟨4567, 4582, 1024, 44, 14, 1, true⟩,
   ⟨4582, 4597, 1024, 44, 14, 1, true⟩, ⟨4597, 4612, 1024, 44, 14, 1, true⟩,
   ⟨9224, 9239, 2048, 50, 14, 1, false⟩, ⟨9239, 9254, 2048, 50, 14, 1, false⟩,
   ⟨9254, 9269, 2048, 50, 14, 1, false⟩, ⟨9269, 9284, 2048, 50, 14, 1, false⟩,
   ⟨9284, 9299, 2048, 50, 14, 1, false⟩, ⟨9299, 9314, 2048, 50, 14, 1, false⟩,
   ⟨9314, 9329, 2048, 50, 15, 1, false⟩, ⟨9329, 9344, 2048, 50, 15, 1, false⟩,
   ⟨9344, 9359, 2048, 50, 15, 1, false⟩, ⟨9359, 9374, 2048, 50, 15, 1, false⟩,
   ⟨9374, 9389, 2048, 50, 15, 1, false⟩, ⟨9389, 9404, 2048, 50, 15, 1, false⟩,
   ⟨9404, 9419, 2048, 50, 15, 1, false⟩, ⟨9419, 9434, 2048, 50, 15, 1, false⟩,
   ⟨9434, 9449, 2048, 50, 15, 1, false⟩, ⟨9449, 9464, 2048, 50, 14, 1, false⟩,
   ⟨9464, 9479, 2048, 50, 14, 1, false⟩, ⟨9479, 9494, 2048, 50, 14, 1, false⟩,
   ⟨9494, 9509, 2048, 50, 14, 1, false⟩, ⟨9509, 9524, 2048, 50, 14, 1, false⟩,
   ⟨9524, 9539, 2048, 50, 14, 1, false⟩, ⟨9539, 9554, 2048, 50, 14, 1, false⟩,
   ⟨9554, 9569, 2048, 50, 14, 1, false⟩, ⟨9569, 9584, 2048, 50, 13, 1, false⟩,
   ⟨9584, 9599, 2048, 50, 13, 1, false⟩, ⟨9599, 9614, 2048, 50, 13, 1, false⟩,
   ⟨9614, 9629, 2048, 50, 13, 1, false⟩, ⟨9629, 9659, 2048, 44, 15, 1, false⟩,
   ⟨9659, 9689, 2048, 44, 14, 1, false⟩, ⟨9689, 9719, 2048, 44, 14, 1, false⟩,
   ⟨9719, 9749, 2048, 44, 14, 1, false⟩, ⟨9749, 9779, 2048, 44, 13, 1, false⟩,
   ⟨9779, 9809, 2048, 44, 13, 1, false⟩, ⟨9809, 9839, 2048, 44, 13, 1, false⟩,
   ⟨9839, 9869, 2048, 44, 13, 1, false⟩, ⟨9869, 9899, 2048, 44, 13, 1, false⟩,
   ⟨9899, 9929, 2048, 44, 12, 1, false⟩, ⟨9929, 9959, 2048, 44, 12, 1, false⟩,
   ⟨9959, 10004, 2048, 44, 14, 1, false⟩]
private theorem b5bh_04a_od3_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bh_04a_pPos b5bh_04a_pNeg b5bh_04a_pPosCol b5bh_04a_pNegCol
      41416 41444 111060 111125 80000 3 48 1 10004 2048 4522 1024 b5bh_04a_od3_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_27 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_28 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_29 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_30 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_31 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_32 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_33 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_34 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_35 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_36 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_37 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_38 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_39 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_40 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_41 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_42 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_43 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g1_44 <|
  checkOddSegFast_nil (by decide)

private theorem b5bh_04a_od3_g1 :
    OnRect 41416 41444 111060 111125 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5bh_04a_alpha 48 1 3
        4522 1024 10004 2048) :=
  b5bh_04a_gOddSeg 3 4522 1024 (by decide) 10004 2048 (by decide)
    b5bh_04a_od3_g1_boxes rfl b5bh_04a_od3_g1_ok

private theorem b5bh_04a_od3_g2_0 :
    b5bh_04a_odBoxOk 3
      ⟨5272, 5291, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g2_1 :
    b5bh_04a_odBoxOk 3
      ⟨5291, 5310, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g2_2 :
    b5bh_04a_odBoxOk 3
      ⟨5310, 5329, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g2_3 :
    b5bh_04a_odBoxOk 3
      ⟨5329, 5348, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g2_4 :
    b5bh_04a_odBoxOk 3
      ⟨5348, 5367, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g2_5 :
    b5bh_04a_odBoxOk 3
      ⟨5367, 5386, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g2_6 :
    b5bh_04a_odBoxOk 3
      ⟨5386, 5405, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g2_7 :
    b5bh_04a_odBoxOk 3
      ⟨5405, 5424, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g2_8 :
    b5bh_04a_odBoxOk 3
      ⟨5424, 5443, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g2_9 :
    b5bh_04a_odBoxOk 3
      ⟨5443, 5462, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g2_10 :
    b5bh_04a_odBoxOk 3
      ⟨5462, 5481, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g2_11 :
    b5bh_04a_odBoxOk 3
      ⟨5481, 5500, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g2_12 :
    b5bh_04a_odBoxOk 3
      ⟨5500, 5519, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g2_13 :
    b5bh_04a_odBoxOk 3
      ⟨5519, 5538, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g2_14 :
    b5bh_04a_odBoxOk 3
      ⟨5538, 5557, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od3_g2_15 :
    b5bh_04a_odBoxOk 3
      ⟨5557, 5576, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private def b5bh_04a_od3_g2_boxes : List OddFastBox :=
  [⟨5272, 5291, 1024, 43, 12, 1, false⟩, ⟨5291, 5310, 1024, 43, 12, 1, false⟩,
   ⟨5310, 5329, 1024, 43, 12, 1, false⟩, ⟨5329, 5348, 1024, 43, 12, 1, false⟩,
   ⟨5348, 5367, 1024, 43, 12, 1, false⟩, ⟨5367, 5386, 1024, 43, 12, 1, false⟩,
   ⟨5386, 5405, 1024, 43, 12, 1, false⟩, ⟨5405, 5424, 1024, 43, 12, 1, false⟩,
   ⟨5424, 5443, 1024, 43, 12, 1, false⟩, ⟨5443, 5462, 1024, 43, 12, 1, false⟩,
   ⟨5462, 5481, 1024, 43, 12, 1, false⟩, ⟨5481, 5500, 1024, 43, 12, 1, false⟩,
   ⟨5500, 5519, 1024, 43, 12, 1, false⟩, ⟨5519, 5538, 1024, 43, 12, 1, false⟩,
   ⟨5538, 5557, 1024, 43, 12, 1, false⟩, ⟨5557, 5576, 1024, 43, 12, 1, false⟩]
private theorem b5bh_04a_od3_g2_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bh_04a_pPos b5bh_04a_pNeg b5bh_04a_pPosCol b5bh_04a_pNegCol
      41416 41444 111060 111125 80000 3 48 1 5576 1024 5272 1024 b5bh_04a_od3_g2_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g2_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g2_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g2_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g2_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g2_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g2_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g2_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g2_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g2_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g2_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g2_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g2_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g2_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g2_13 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g2_14 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od3_g2_15 <|
  checkOddSegFast_nil (by decide)

private theorem b5bh_04a_od3_g2 :
    OnRect 41416 41444 111060 111125 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5bh_04a_alpha 48 1 3
        5272 1024 5576 1024) :=
  b5bh_04a_gOddSeg 3 5272 1024 (by decide) 5576 1024 (by decide)
    b5bh_04a_od3_g2_boxes rfl b5bh_04a_od3_g2_ok

private theorem b5bh_04a_od4_g0_0 :
    b5bh_04a_odBoxOk 4
      ⟨3117, 3123, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od4_g0_1 :
    b5bh_04a_odBoxOk 4
      ⟨3123, 3129, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od4_g0_2 :
    b5bh_04a_odBoxOk 4
      ⟨3129, 3135, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od4_g0_3 :
    b5bh_04a_odBoxOk 4
      ⟨3135, 3141, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od4_g0_4 :
    b5bh_04a_odBoxOk 4
      ⟨3141, 3147, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od4_g0_5 :
    b5bh_04a_odBoxOk 4
      ⟨3147, 3153, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od4_g0_6 :
    b5bh_04a_odBoxOk 4
      ⟨3153, 3159, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od4_g0_7 :
    b5bh_04a_odBoxOk 4
      ⟨3159, 3165, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def b5bh_04a_od4_g0_boxes : List OddFastBox :=
  [⟨3117, 3123, 512, 42, 12, 1, false⟩, ⟨3123, 3129, 512, 42, 13, 1, false⟩,
   ⟨3129, 3135, 512, 42, 13, 1, false⟩, ⟨3135, 3141, 512, 42, 13, 1, false⟩,
   ⟨3141, 3147, 512, 42, 13, 1, false⟩, ⟨3147, 3153, 512, 42, 13, 1, false⟩,
   ⟨3153, 3159, 512, 42, 12, 1, false⟩, ⟨3159, 3165, 512, 42, 12, 1, false⟩]
private theorem b5bh_04a_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bh_04a_pPos b5bh_04a_pNeg b5bh_04a_pPosCol b5bh_04a_pNegCol
      41416 41444 111060 111125 80000 4 48 1 3165 512 3117 512 b5bh_04a_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od4_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem b5bh_04a_od4_g0 :
    OnRect 41416 41444 111060 111125 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5bh_04a_alpha 48 1 4
        3117 512 3165 512) :=
  b5bh_04a_gOddSeg 4 3117 512 (by decide) 3165 512 (by decide)
    b5bh_04a_od4_g0_boxes rfl b5bh_04a_od4_g0_ok

private theorem b5bh_04a_od5_g0_0 :
    b5bh_04a_odBoxOk 5
      ⟨6503, 6519, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od5_g0_1 :
    b5bh_04a_odBoxOk 5
      ⟨6519, 6535, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od5_g0_2 :
    b5bh_04a_odBoxOk 5
      ⟨6535, 6551, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od5_g0_3 :
    b5bh_04a_odBoxOk 5
      ⟨6551, 6567, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od5_g0_4 :
    b5bh_04a_odBoxOk 5
      ⟨6567, 6583, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od5_g0_5 :
    b5bh_04a_odBoxOk 5
      ⟨6583, 6599, 1024, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od5_g0_6 :
    b5bh_04a_odBoxOk 5
      ⟨6599, 6615, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od5_g0_7 :
    b5bh_04a_odBoxOk 5
      ⟨6615, 6631, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private def b5bh_04a_od5_g0_boxes : List OddFastBox :=
  [⟨6503, 6519, 1024, 42, 13, 1, true⟩, ⟨6519, 6535, 1024, 42, 14, 1, true⟩,
   ⟨6535, 6551, 1024, 42, 14, 1, true⟩, ⟨6551, 6567, 1024, 42, 14, 1, true⟩,
   ⟨6567, 6583, 1024, 42, 14, 1, true⟩, ⟨6583, 6599, 1024, 42, 14, 1, true⟩,
   ⟨6599, 6615, 1024, 42, 13, 1, true⟩, ⟨6615, 6631, 1024, 42, 13, 1, true⟩]
private theorem b5bh_04a_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bh_04a_pPos b5bh_04a_pNeg b5bh_04a_pPosCol b5bh_04a_pNegCol
      41416 41444 111060 111125 80000 5 48 1 6631 1024 6503 1024 b5bh_04a_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od5_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem b5bh_04a_od5_g0 :
    OnRect 41416 41444 111060 111125 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5bh_04a_alpha 48 1 5
        6503 1024 6631 1024) :=
  b5bh_04a_gOddSeg 5 6503 1024 (by decide) 6631 1024 (by decide)
    b5bh_04a_od5_g0_boxes rfl b5bh_04a_od5_g0_ok

private theorem b5bh_04a_od5_g1_0 :
    b5bh_04a_odBoxOk 5
      ⟨7025, 7037, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od5_g1_1 :
    b5bh_04a_odBoxOk 5
      ⟨7037, 7049, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od5_g1_2 :
    b5bh_04a_odBoxOk 5
      ⟨7049, 7061, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od5_g1_3 :
    b5bh_04a_odBoxOk 5
      ⟨7061, 7073, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od5_g1_4 :
    b5bh_04a_odBoxOk 5
      ⟨7073, 7085, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od5_g1_5 :
    b5bh_04a_odBoxOk 5
      ⟨7085, 7097, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od5_g1_6 :
    b5bh_04a_odBoxOk 5
      ⟨7097, 7109, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od5_g1_7 :
    b5bh_04a_odBoxOk 5
      ⟨7109, 7121, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od5_g1_8 :
    b5bh_04a_odBoxOk 5
      ⟨7121, 7133, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od5_g1_9 :
    b5bh_04a_odBoxOk 5
      ⟨7133, 7145, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od5_g1_10 :
    b5bh_04a_odBoxOk 5
      ⟨7145, 7157, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od5_g1_11 :
    b5bh_04a_odBoxOk 5
      ⟨7157, 7169, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od5_g1_12 :
    b5bh_04a_odBoxOk 5
      ⟨7169, 7181, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od5_g1_13 :
    b5bh_04a_odBoxOk 5
      ⟨7181, 7193, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od5_g1_14 :
    b5bh_04a_odBoxOk 5
      ⟨7193, 7205, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od5_g1_15 :
    b5bh_04a_odBoxOk 5
      ⟨7205, 7217, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private def b5bh_04a_od5_g1_boxes : List OddFastBox :=
  [⟨7025, 7037, 1024, 42, 12, 1, false⟩, ⟨7037, 7049, 1024, 42, 12, 1, false⟩,
   ⟨7049, 7061, 1024, 42, 12, 1, false⟩, ⟨7061, 7073, 1024, 42, 12, 1, false⟩,
   ⟨7073, 7085, 1024, 42, 12, 1, false⟩, ⟨7085, 7097, 1024, 42, 12, 1, false⟩,
   ⟨7097, 7109, 1024, 42, 12, 1, false⟩, ⟨7109, 7121, 1024, 42, 12, 1, false⟩,
   ⟨7121, 7133, 1024, 42, 12, 1, false⟩, ⟨7133, 7145, 1024, 42, 12, 1, false⟩,
   ⟨7145, 7157, 1024, 42, 12, 1, false⟩, ⟨7157, 7169, 1024, 42, 12, 1, false⟩,
   ⟨7169, 7181, 1024, 41, 12, 1, false⟩, ⟨7181, 7193, 1024, 41, 12, 1, false⟩,
   ⟨7193, 7205, 1024, 41, 12, 1, false⟩, ⟨7205, 7217, 1024, 41, 11, 1, false⟩]
private theorem b5bh_04a_od5_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bh_04a_pPos b5bh_04a_pNeg b5bh_04a_pPosCol b5bh_04a_pNegCol
      41416 41444 111060 111125 80000 5 48 1 7217 1024 7025 1024 b5bh_04a_od5_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od5_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od5_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od5_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od5_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od5_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od5_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od5_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od5_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od5_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od5_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od5_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od5_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od5_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od5_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od5_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od5_g1_15 <|
  checkOddSegFast_nil (by decide)

private theorem b5bh_04a_od5_g1 :
    OnRect 41416 41444 111060 111125 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5bh_04a_alpha 48 1 5
        7025 1024 7217 1024) :=
  b5bh_04a_gOddSeg 5 7025 1024 (by decide) 7217 1024 (by decide)
    b5bh_04a_od5_g1_boxes rfl b5bh_04a_od5_g1_ok

private theorem b5bh_04a_od6_g0_0 :
    b5bh_04a_odBoxOk 6
      ⟨3977, 3983, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od6_g0_1 :
    b5bh_04a_odBoxOk 6
      ⟨3983, 3989, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od6_g0_2 :
    b5bh_04a_odBoxOk 6
      ⟨3989, 3995, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04a_od6_g0_3 :
    b5bh_04a_odBoxOk 6
      ⟨3995, 4001, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private def b5bh_04a_od6_g0_boxes : List OddFastBox :=
  [⟨3977, 3983, 512, 41, 12, 1, false⟩, ⟨3983, 3989, 512, 41, 12, 1, false⟩,
   ⟨3989, 3995, 512, 41, 12, 1, false⟩, ⟨3995, 4001, 512, 41, 12, 1, false⟩]
private theorem b5bh_04a_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bh_04a_pPos b5bh_04a_pNeg b5bh_04a_pPosCol b5bh_04a_pNegCol
      41416 41444 111060 111125 80000 6 48 1 4001 512 3977 512 b5bh_04a_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od6_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b5bh_04a_od6_g0 :
    OnRect 41416 41444 111060 111125 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5bh_04a_alpha 48 1 6
        3977 512 4001 512) :=
  b5bh_04a_gOddSeg 6 3977 512 (by decide) 4001 512 (by decide)
    b5bh_04a_od6_g0_boxes rfl b5bh_04a_od6_g0_ok

private theorem b5bh_04a_od7_g0_0 :
    b5bh_04a_odBoxOk 7
      ⟨4529, 4537, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
private def b5bh_04a_od7_g0_boxes : List OddFastBox :=
  [⟨4529, 4537, 512, 40, 10, 1, false⟩]
private theorem b5bh_04a_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b5bh_04a_pPos b5bh_04a_pNeg b5bh_04a_pPosCol b5bh_04a_pNegCol
      41416 41444 111060 111125 80000 7 48 1 4537 512 4529 512 b5bh_04a_od7_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b5bh_04a_od7_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b5bh_04a_od7_g0 :
    OnRect 41416 41444 111060 111125 80000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b5bh_04a_alpha 48 1 7
        4529 512 4537 512) :=
  b5bh_04a_gOddSeg 7 4529 512 (by decide) 4537 512 (by decide)
    b5bh_04a_od7_g0_boxes rfl b5bh_04a_od7_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
