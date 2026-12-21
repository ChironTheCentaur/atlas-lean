/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410aaCore

/-!
# Tile-level gap boxes for `b4_10aa` (windows the parent `pcp060` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b4_10aa_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b4_10aa_m11 b4_10aa_m12 b4_10aa_m22
      b4_10aa_m11Col b4_10aa_m12Col b4_10aa_m22Col
      b4_10aa_hsI b4_10aa_hσI b4_10aa_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 5170 5177 13700 13725 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b4_10aa_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b4_10aa_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b4_10aa_m11 b4_10aa_m12 b4_10aa_m22
    b4_10aa_m11Col b4_10aa_m12Col b4_10aa_m22Col
    (by decide) (by decide) (by decide) b4_10aa_mat_ok
    b4_10aa_m11Col_ok b4_10aa_m12Col_ok b4_10aa_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b4_10aa_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b4_10aa_pPos b4_10aa_pNeg
      b4_10aa_pPosCol b4_10aa_pNegCol
      5170 5177 13700 13725 10000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 5170 5177 13700 13725 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b4_10aa_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b4_10aa_δ0I.Mem s35_scale
      (((13700 + 13725 - (5170 + 5177) : ℤ) : ℝ) / ((2 * 10000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b4_10aa_hδI.Mem s35_scale
      (((13725 - 13700 + (5177 - 5170) : ℤ) : ℝ) / ((2 * 10000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b4_10aa_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b4_10aa_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b4_10aa_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b4_10aa_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b4_10aa_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b4_10aa_psi_ok
    b4_10aa_pPosCol_ok b4_10aa_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b4_10aa_ev6_g0_0 :
    b4_10aa_evBoxOk 6
      ⟨896, 897, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_g0_1 :
    b4_10aa_evBoxOk 6
      ⟨897, 898, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private def b4_10aa_ev6_g0_boxes : List EvenFastBox :=
  [⟨896, 897, 128, 21, 6, 1⟩, ⟨897, 898, 128, 21, 6, 1⟩]
private theorem b4_10aa_ev6_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      b4_10aa_m11 b4_10aa_m12 b4_10aa_m22
      b4_10aa_m11Col b4_10aa_m12Col b4_10aa_m22Col
      b4_10aa_hsI b4_10aa_hσI b4_10aa_heI
      6 48 1 898 128 896 128 b4_10aa_ev6_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) b4_10aa_ev6_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) b4_10aa_ev6_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem b4_10aa_ev6_g0 :
    OnRect 5170 5177 13700 13725 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b4_10aa_alpha 48 1 6
        896 128 898 128) :=
  b4_10aa_gEvenSeg 6 896 128 (by decide) 898 128 (by decide)
    b4_10aa_ev6_g0_boxes rfl b4_10aa_ev6_g0_ok

private theorem b4_10aa_od0_g0_0 :
    b4_10aa_odBoxOk 0
      ⟨192, 193, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private def b4_10aa_od0_g0_boxes : List OddFastBox :=
  [⟨192, 193, 64, 45, 15, 1, false⟩]
private theorem b4_10aa_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b4_10aa_pPos b4_10aa_pNeg b4_10aa_pPosCol b4_10aa_pNegCol
      5170 5177 13700 13725 10000 0 48 1 193 64 192 64 b4_10aa_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b4_10aa_od0_g0 :
    OnRect 5170 5177 13700 13725 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b4_10aa_alpha 48 1 0
        192 64 193 64) :=
  b4_10aa_gOddSeg 0 192 64 (by decide) 193 64 (by decide)
    b4_10aa_od0_g0_boxes rfl b4_10aa_od0_g0_ok

private theorem b4_10aa_od1_g0_0 :
    b4_10aa_odBoxOk 1
      ⟨128, 129, 64, 46, 18, 4, true⟩ = true := by
  decide +kernel
private def b4_10aa_od1_g0_boxes : List OddFastBox :=
  [⟨128, 129, 64, 46, 18, 4, true⟩]
private theorem b4_10aa_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b4_10aa_pPos b4_10aa_pNeg b4_10aa_pPosCol b4_10aa_pNegCol
      5170 5177 13700 13725 10000 1 48 1 129 64 128 64 b4_10aa_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od1_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b4_10aa_od1_g0 :
    OnRect 5170 5177 13700 13725 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b4_10aa_alpha 48 1 1
        128 64 129 64) :=
  b4_10aa_gOddSeg 1 128 64 (by decide) 129 64 (by decide)
    b4_10aa_od1_g0_boxes rfl b4_10aa_od1_g0_ok

private theorem b4_10aa_od2_g0_0 :
    b4_10aa_odBoxOk 2
      ⟨3553, 3585, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_1 :
    b4_10aa_odBoxOk 2
      ⟨3585, 3601, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_2 :
    b4_10aa_odBoxOk 2
      ⟨3601, 3617, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_3 :
    b4_10aa_odBoxOk 2
      ⟨3617, 3633, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_4 :
    b4_10aa_odBoxOk 2
      ⟨3633, 3649, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_5 :
    b4_10aa_odBoxOk 2
      ⟨3649, 3665, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_6 :
    b4_10aa_odBoxOk 2
      ⟨3665, 3681, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_7 :
    b4_10aa_odBoxOk 2
      ⟨3681, 3697, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_8 :
    b4_10aa_odBoxOk 2
      ⟨3697, 3713, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_9 :
    b4_10aa_odBoxOk 2
      ⟨3713, 3729, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_10 :
    b4_10aa_odBoxOk 2
      ⟨3729, 3745, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_11 :
    b4_10aa_odBoxOk 2
      ⟨3745, 3761, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_12 :
    b4_10aa_odBoxOk 2
      ⟨3761, 3777, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_13 :
    b4_10aa_odBoxOk 2
      ⟨3777, 3793, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_14 :
    b4_10aa_odBoxOk 2
      ⟨3793, 3809, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_15 :
    b4_10aa_odBoxOk 2
      ⟨3809, 3825, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_16 :
    b4_10aa_odBoxOk 2
      ⟨3825, 3841, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_17 :
    b4_10aa_odBoxOk 2
      ⟨3841, 3857, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_18 :
    b4_10aa_odBoxOk 2
      ⟨3857, 3873, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_19 :
    b4_10aa_odBoxOk 2
      ⟨3873, 3889, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_20 :
    b4_10aa_odBoxOk 2
      ⟨3889, 3905, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_21 :
    b4_10aa_odBoxOk 2
      ⟨3905, 3921, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_22 :
    b4_10aa_odBoxOk 2
      ⟨3921, 3937, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_23 :
    b4_10aa_odBoxOk 2
      ⟨3937, 3953, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_24 :
    b4_10aa_odBoxOk 2
      ⟨3953, 3969, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_25 :
    b4_10aa_odBoxOk 2
      ⟨3969, 3985, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_26 :
    b4_10aa_odBoxOk 2
      ⟨3985, 4001, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_27 :
    b4_10aa_odBoxOk 2
      ⟨4001, 4017, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_28 :
    b4_10aa_odBoxOk 2
      ⟨4017, 4033, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_29 :
    b4_10aa_odBoxOk 2
      ⟨4033, 4049, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_30 :
    b4_10aa_odBoxOk 2
      ⟨4049, 4065, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_31 :
    b4_10aa_odBoxOk 2
      ⟨4065, 4081, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_32 :
    b4_10aa_odBoxOk 2
      ⟨4081, 4097, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_33 :
    b4_10aa_odBoxOk 2
      ⟨4097, 4113, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_34 :
    b4_10aa_odBoxOk 2
      ⟨4113, 4129, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_35 :
    b4_10aa_odBoxOk 2
      ⟨4129, 4145, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_36 :
    b4_10aa_odBoxOk 2
      ⟨4145, 4161, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_37 :
    b4_10aa_odBoxOk 2
      ⟨4161, 4177, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_38 :
    b4_10aa_odBoxOk 2
      ⟨4177, 4193, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_39 :
    b4_10aa_odBoxOk 2
      ⟨4193, 4209, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_40 :
    b4_10aa_odBoxOk 2
      ⟨4209, 4225, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_41 :
    b4_10aa_odBoxOk 2
      ⟨4225, 4241, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_42 :
    b4_10aa_odBoxOk 2
      ⟨4241, 4257, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_43 :
    b4_10aa_odBoxOk 2
      ⟨4257, 4273, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_44 :
    b4_10aa_odBoxOk 2
      ⟨4273, 4289, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_45 :
    b4_10aa_odBoxOk 2
      ⟨4289, 4305, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_46 :
    b4_10aa_odBoxOk 2
      ⟨4305, 4321, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_47 :
    b4_10aa_odBoxOk 2
      ⟨4321, 4337, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_48 :
    b4_10aa_odBoxOk 2
      ⟨4337, 4353, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_49 :
    b4_10aa_odBoxOk 2
      ⟨4353, 4369, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_50 :
    b4_10aa_odBoxOk 2
      ⟨4369, 4385, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_51 :
    b4_10aa_odBoxOk 2
      ⟨4385, 4401, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_52 :
    b4_10aa_odBoxOk 2
      ⟨4401, 4417, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_53 :
    b4_10aa_odBoxOk 2
      ⟨4417, 4433, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_54 :
    b4_10aa_odBoxOk 2
      ⟨4433, 4449, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_55 :
    b4_10aa_odBoxOk 2
      ⟨4449, 4465, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_56 :
    b4_10aa_odBoxOk 2
      ⟨4465, 4481, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_57 :
    b4_10aa_odBoxOk 2
      ⟨4481, 4497, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_58 :
    b4_10aa_odBoxOk 2
      ⟨4497, 4513, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_59 :
    b4_10aa_odBoxOk 2
      ⟨4513, 4529, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_60 :
    b4_10aa_odBoxOk 2
      ⟨4529, 4545, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_61 :
    b4_10aa_odBoxOk 2
      ⟨4545, 4561, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_62 :
    b4_10aa_odBoxOk 2
      ⟨4561, 4577, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_63 :
    b4_10aa_odBoxOk 2
      ⟨4577, 4593, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_64 :
    b4_10aa_odBoxOk 2
      ⟨4593, 4609, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_65 :
    b4_10aa_odBoxOk 2
      ⟨4609, 4625, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_66 :
    b4_10aa_odBoxOk 2
      ⟨4625, 4641, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_67 :
    b4_10aa_odBoxOk 2
      ⟨4641, 4657, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_68 :
    b4_10aa_odBoxOk 2
      ⟨4657, 4673, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_69 :
    b4_10aa_odBoxOk 2
      ⟨4673, 4689, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_70 :
    b4_10aa_odBoxOk 2
      ⟨4689, 4705, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_71 :
    b4_10aa_odBoxOk 2
      ⟨4705, 4721, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_72 :
    b4_10aa_odBoxOk 2
      ⟨4721, 4737, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_73 :
    b4_10aa_odBoxOk 2
      ⟨4737, 4753, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_74 :
    b4_10aa_odBoxOk 2
      ⟨4753, 4769, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_75 :
    b4_10aa_odBoxOk 2
      ⟨4769, 4785, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_76 :
    b4_10aa_odBoxOk 2
      ⟨4785, 4801, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_77 :
    b4_10aa_odBoxOk 2
      ⟨4801, 4817, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_78 :
    b4_10aa_odBoxOk 2
      ⟨4817, 4833, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_79 :
    b4_10aa_odBoxOk 2
      ⟨4833, 4865, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_80 :
    b4_10aa_odBoxOk 2
      ⟨4865, 4897, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_81 :
    b4_10aa_odBoxOk 2
      ⟨4897, 4929, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_82 :
    b4_10aa_odBoxOk 2
      ⟨4929, 4953, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od2_g0_83 :
    b4_10aa_odBoxOk 2
      ⟨4953, 4977, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def b4_10aa_od2_g0_boxes_c0 : List OddFastBox :=
  [⟨3553, 3585, 1024, 45, 13, 1, true⟩, ⟨3585, 3601, 1024, 45, 12, 1, false⟩,
   ⟨3601, 3617, 1024, 45, 13, 1, false⟩, ⟨3617, 3633, 1024, 45, 13, 1, false⟩,
   ⟨3633, 3649, 1024, 45, 13, 1, false⟩, ⟨3649, 3665, 1024, 45, 13, 1, false⟩,
   ⟨3665, 3681, 1024, 45, 13, 1, false⟩, ⟨3681, 3697, 1024, 45, 13, 1, false⟩,
   ⟨3697, 3713, 1024, 45, 14, 1, false⟩, ⟨3713, 3729, 1024, 45, 14, 1, false⟩,
   ⟨3729, 3745, 1024, 45, 14, 1, false⟩, ⟨3745, 3761, 1024, 45, 15, 1, false⟩,
   ⟨3761, 3777, 1024, 45, 15, 1, false⟩, ⟨3777, 3793, 1024, 45, 15, 1, false⟩,
   ⟨3793, 3809, 1024, 45, 15, 1, false⟩, ⟨3809, 3825, 1024, 45, 15, 1, false⟩,
   ⟨3825, 3841, 1024, 45, 15, 1, false⟩, ⟨3841, 3857, 1024, 45, 15, 1, false⟩,
   ⟨3857, 3873, 1024, 45, 15, 1, false⟩, ⟨3873, 3889, 1024, 45, 15, 1, false⟩,
   ⟨3889, 3905, 1024, 45, 15, 1, false⟩, ⟨3905, 3921, 1024, 45, 14, 1, false⟩,
   ⟨3921, 3937, 1024, 45, 14, 1, false⟩, ⟨3937, 3953, 1024, 45, 14, 1, false⟩,
   ⟨3953, 3969, 1024, 45, 14, 1, false⟩, ⟨3969, 3985, 1024, 45, 14, 1, false⟩,
   ⟨3985, 4001, 1024, 45, 14, 1, false⟩, ⟨4001, 4017, 1024, 45, 13, 1, false⟩,
   ⟨4017, 4033, 1024, 45, 13, 1, false⟩, ⟨4033, 4049, 1024, 45, 13, 1, false⟩,
   ⟨4049, 4065, 1024, 45, 13, 1, false⟩, ⟨4065, 4081, 1024, 45, 13, 1, false⟩,
   ⟨4081, 4097, 1024, 45, 13, 1, false⟩, ⟨4097, 4113, 1024, 44, 13, 1, false⟩,
   ⟨4113, 4129, 1024, 44, 13, 1, false⟩, ⟨4129, 4145, 1024, 44, 13, 1, false⟩,
   ⟨4145, 4161, 1024, 44, 13, 1, false⟩, ⟨4161, 4177, 1024, 44, 13, 1, false⟩,
   ⟨4177, 4193, 1024, 44, 13, 1, false⟩, ⟨4193, 4209, 1024, 44, 13, 1, false⟩,
   ⟨4209, 4225, 1024, 44, 13, 1, false⟩, ⟨4225, 4241, 1024, 44, 13, 1, false⟩,
   ⟨4241, 4257, 1024, 44, 13, 1, false⟩, ⟨4257, 4273, 1024, 44, 13, 1, false⟩,
   ⟨4273, 4289, 1024, 44, 13, 1, false⟩, ⟨4289, 4305, 1024, 44, 14, 1, false⟩,
   ⟨4305, 4321, 1024, 44, 14, 1, false⟩, ⟨4321, 4337, 1024, 44, 14, 1, false⟩,
   ⟨4337, 4353, 1024, 44, 14, 1, false⟩, ⟨4353, 4369, 1024, 44, 14, 1, false⟩,
   ⟨4369, 4385, 1024, 44, 14, 1, false⟩, ⟨4385, 4401, 1024, 44, 14, 1, false⟩,
   ⟨4401, 4417, 1024, 44, 15, 1, false⟩, ⟨4417, 4433, 1024, 44, 15, 1, false⟩,
   ⟨4433, 4449, 1024, 44, 15, 1, false⟩, ⟨4449, 4465, 1024, 44, 15, 1, false⟩,
   ⟨4465, 4481, 1024, 44, 15, 1, false⟩, ⟨4481, 4497, 1024, 44, 15, 1, false⟩,
   ⟨4497, 4513, 1024, 44, 15, 1, false⟩, ⟨4513, 4529, 1024, 44, 15, 1, false⟩]
private def b4_10aa_od2_g0_boxes_c1 : List OddFastBox :=
  [⟨4529, 4545, 1024, 44, 15, 1, false⟩, ⟨4545, 4561, 1024, 44, 15, 1, false⟩,
   ⟨4561, 4577, 1024, 44, 14, 1, false⟩, ⟨4577, 4593, 1024, 44, 14, 1, false⟩,
   ⟨4593, 4609, 1024, 44, 14, 1, false⟩, ⟨4609, 4625, 1024, 44, 14, 1, false⟩,
   ⟨4625, 4641, 1024, 44, 13, 1, false⟩, ⟨4641, 4657, 1024, 44, 13, 1, false⟩,
   ⟨4657, 4673, 1024, 44, 13, 1, false⟩, ⟨4673, 4689, 1024, 44, 13, 1, false⟩,
   ⟨4689, 4705, 1024, 44, 13, 1, false⟩, ⟨4705, 4721, 1024, 44, 13, 1, false⟩,
   ⟨4721, 4737, 1024, 44, 13, 1, false⟩, ⟨4737, 4753, 1024, 44, 12, 1, false⟩,
   ⟨4753, 4769, 1024, 44, 12, 1, false⟩, ⟨4769, 4785, 1024, 44, 12, 1, false⟩,
   ⟨4785, 4801, 1024, 44, 12, 1, false⟩, ⟨4801, 4817, 1024, 44, 12, 1, false⟩,
   ⟨4817, 4833, 1024, 44, 12, 1, false⟩, ⟨4833, 4865, 1024, 44, 15, 1, false⟩,
   ⟨4865, 4897, 1024, 44, 13, 1, false⟩, ⟨4897, 4929, 1024, 44, 13, 1, false⟩,
   ⟨4929, 4953, 1024, 44, 11, 1, false⟩, ⟨4953, 4977, 1024, 44, 11, 1, false⟩]
private def b4_10aa_od2_g0_boxes : List OddFastBox :=
  b4_10aa_od2_g0_boxes_c0 ++ b4_10aa_od2_g0_boxes_c1
private theorem b4_10aa_od2_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      b4_10aa_pPos b4_10aa_pNeg b4_10aa_pPosCol b4_10aa_pNegCol
      5170 5177 13700 13725 10000 2 48 1 4977 1024
      4529 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b4_10aa_pPos b4_10aa_pNeg b4_10aa_pPosCol b4_10aa_pNegCol
      5170 5177 13700 13725 10000 2 48 1 4977 1024
      3553 1024 (b4_10aa_od2_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_59 <|
  hr
private theorem b4_10aa_od2_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b4_10aa_pPos b4_10aa_pNeg b4_10aa_pPosCol b4_10aa_pNegCol
      5170 5177 13700 13725 10000 2 48 1 4977 1024
      4529 1024 b4_10aa_od2_g0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od2_g0_83 <|
  checkOddSegFast_nil (by decide)
private theorem b4_10aa_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b4_10aa_pPos b4_10aa_pNeg b4_10aa_pPosCol b4_10aa_pNegCol
      5170 5177 13700 13725 10000 2 48 1 4977 1024
      3553 1024 b4_10aa_od2_g0_boxes = true :=
  b4_10aa_od2_g0_ok_s0 <|
  b4_10aa_od2_g0_ok_last

private theorem b4_10aa_od2_g0 :
    OnRect 5170 5177 13700 13725 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b4_10aa_alpha 48 1 2
        3553 1024 4977 1024) :=
  b4_10aa_gOddSeg 2 3553 1024 (by decide) 4977 1024 (by decide)
    b4_10aa_od2_g0_boxes rfl b4_10aa_od2_g0_ok

private theorem b4_10aa_od3_g0_0 :
    b4_10aa_odBoxOk 3
      ⟨4331, 4363, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_1 :
    b4_10aa_odBoxOk 3
      ⟨4363, 4395, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_2 :
    b4_10aa_odBoxOk 3
      ⟨4395, 4427, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_3 :
    b4_10aa_odBoxOk 3
      ⟨4427, 4459, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_4 :
    b4_10aa_odBoxOk 3
      ⟨4459, 4491, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_5 :
    b4_10aa_odBoxOk 3
      ⟨4491, 4523, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_6 :
    b4_10aa_odBoxOk 3
      ⟨4523, 4555, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_7 :
    b4_10aa_odBoxOk 3
      ⟨4555, 4587, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_8 :
    b4_10aa_odBoxOk 3
      ⟨4587, 4619, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_9 :
    b4_10aa_odBoxOk 3
      ⟨4619, 4635, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_10 :
    b4_10aa_odBoxOk 3
      ⟨4635, 4651, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_11 :
    b4_10aa_odBoxOk 3
      ⟨4651, 4667, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_12 :
    b4_10aa_odBoxOk 3
      ⟨4667, 4683, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_13 :
    b4_10aa_odBoxOk 3
      ⟨4683, 4699, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_14 :
    b4_10aa_odBoxOk 3
      ⟨4699, 4715, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_15 :
    b4_10aa_odBoxOk 3
      ⟨4715, 4731, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_16 :
    b4_10aa_odBoxOk 3
      ⟨4731, 4763, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_17 :
    b4_10aa_odBoxOk 3
      ⟨4763, 4795, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_18 :
    b4_10aa_odBoxOk 3
      ⟨4795, 4827, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_19 :
    b4_10aa_odBoxOk 3
      ⟨4827, 4859, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_20 :
    b4_10aa_odBoxOk 3
      ⟨4859, 4891, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_21 :
    b4_10aa_odBoxOk 3
      ⟨4891, 4923, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_22 :
    b4_10aa_odBoxOk 3
      ⟨4923, 4955, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_23 :
    b4_10aa_odBoxOk 3
      ⟨4955, 4987, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_24 :
    b4_10aa_odBoxOk 3
      ⟨4987, 5019, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_25 :
    b4_10aa_odBoxOk 3
      ⟨5019, 5035, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_26 :
    b4_10aa_odBoxOk 3
      ⟨5035, 5051, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_27 :
    b4_10aa_odBoxOk 3
      ⟨5051, 5067, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_28 :
    b4_10aa_odBoxOk 3
      ⟨5067, 5083, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_29 :
    b4_10aa_odBoxOk 3
      ⟨5083, 5099, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_30 :
    b4_10aa_odBoxOk 3
      ⟨5099, 5115, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_31 :
    b4_10aa_odBoxOk 3
      ⟨5115, 5131, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_32 :
    b4_10aa_odBoxOk 3
      ⟨5131, 5147, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_33 :
    b4_10aa_odBoxOk 3
      ⟨5147, 5163, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_34 :
    b4_10aa_odBoxOk 3
      ⟨5163, 5179, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_35 :
    b4_10aa_odBoxOk 3
      ⟨5179, 5195, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_36 :
    b4_10aa_odBoxOk 3
      ⟨5195, 5211, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_37 :
    b4_10aa_odBoxOk 3
      ⟨5211, 5227, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_38 :
    b4_10aa_odBoxOk 3
      ⟨5227, 5243, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_39 :
    b4_10aa_odBoxOk 3
      ⟨5243, 5259, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_40 :
    b4_10aa_odBoxOk 3
      ⟨5259, 5275, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_41 :
    b4_10aa_odBoxOk 3
      ⟨5275, 5291, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_42 :
    b4_10aa_odBoxOk 3
      ⟨5291, 5307, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_43 :
    b4_10aa_odBoxOk 3
      ⟨5307, 5323, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_44 :
    b4_10aa_odBoxOk 3
      ⟨5323, 5339, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_45 :
    b4_10aa_odBoxOk 3
      ⟨5339, 5355, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_46 :
    b4_10aa_odBoxOk 3
      ⟨5355, 5371, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_47 :
    b4_10aa_odBoxOk 3
      ⟨5371, 5387, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_48 :
    b4_10aa_odBoxOk 3
      ⟨5387, 5419, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_49 :
    b4_10aa_odBoxOk 3
      ⟨5419, 5451, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_50 :
    b4_10aa_odBoxOk 3
      ⟨5451, 5483, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_51 :
    b4_10aa_odBoxOk 3
      ⟨5483, 5515, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od3_g0_52 :
    b4_10aa_odBoxOk 3
      ⟨5515, 5547, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private def b4_10aa_od3_g0_boxes : List OddFastBox :=
  [⟨4331, 4363, 1024, 44, 13, 1, true⟩, ⟨4363, 4395, 1024, 44, 13, 1, true⟩,
   ⟨4395, 4427, 1024, 44, 13, 1, true⟩, ⟨4427, 4459, 1024, 44, 13, 1, true⟩,
   ⟨4459, 4491, 1024, 44, 13, 1, true⟩, ⟨4491, 4523, 1024, 44, 13, 1, true⟩,
   ⟨4523, 4555, 1024, 44, 13, 1, true⟩, ⟨4555, 4587, 1024, 44, 13, 1, true⟩,
   ⟨4587, 4619, 1024, 44, 13, 1, true⟩, ⟨4619, 4635, 1024, 44, 12, 1, false⟩,
   ⟨4635, 4651, 1024, 44, 12, 1, false⟩, ⟨4651, 4667, 1024, 44, 12, 1, false⟩,
   ⟨4667, 4683, 1024, 44, 12, 1, false⟩, ⟨4683, 4699, 1024, 44, 12, 1, false⟩,
   ⟨4699, 4715, 1024, 44, 12, 1, false⟩, ⟨4715, 4731, 1024, 44, 12, 1, false⟩,
   ⟨4731, 4763, 1024, 44, 15, 1, false⟩, ⟨4763, 4795, 1024, 44, 14, 1, false⟩,
   ⟨4795, 4827, 1024, 44, 14, 1, false⟩, ⟨4827, 4859, 1024, 44, 14, 1, false⟩,
   ⟨4859, 4891, 1024, 44, 14, 1, false⟩, ⟨4891, 4923, 1024, 44, 14, 1, false⟩,
   ⟨4923, 4955, 1024, 44, 14, 1, false⟩, ⟨4955, 4987, 1024, 44, 14, 1, false⟩,
   ⟨4987, 5019, 1024, 44, 15, 1, false⟩, ⟨5019, 5035, 1024, 44, 12, 1, false⟩,
   ⟨5035, 5051, 1024, 44, 12, 1, false⟩, ⟨5051, 5067, 1024, 44, 12, 1, false⟩,
   ⟨5067, 5083, 1024, 44, 12, 1, false⟩, ⟨5083, 5099, 1024, 44, 12, 1, false⟩,
   ⟨5099, 5115, 1024, 44, 12, 1, false⟩, ⟨5115, 5131, 1024, 44, 12, 1, false⟩,
   ⟨5131, 5147, 1024, 43, 12, 1, false⟩, ⟨5147, 5163, 1024, 43, 12, 1, false⟩,
   ⟨5163, 5179, 1024, 43, 12, 1, false⟩, ⟨5179, 5195, 1024, 43, 12, 1, false⟩,
   ⟨5195, 5211, 1024, 43, 12, 1, false⟩, ⟨5211, 5227, 1024, 43, 12, 1, false⟩,
   ⟨5227, 5243, 1024, 43, 12, 1, false⟩, ⟨5243, 5259, 1024, 43, 12, 1, false⟩,
   ⟨5259, 5275, 1024, 43, 12, 1, false⟩, ⟨5275, 5291, 1024, 43, 12, 1, false⟩,
   ⟨5291, 5307, 1024, 43, 12, 1, false⟩, ⟨5307, 5323, 1024, 43, 12, 1, false⟩,
   ⟨5323, 5339, 1024, 43, 12, 1, false⟩, ⟨5339, 5355, 1024, 43, 12, 1, false⟩,
   ⟨5355, 5371, 1024, 43, 12, 1, false⟩, ⟨5371, 5387, 1024, 43, 12, 1, false⟩,
   ⟨5387, 5419, 1024, 43, 15, 1, false⟩, ⟨5419, 5451, 1024, 43, 13, 1, false⟩,
   ⟨5451, 5483, 1024, 43, 13, 1, false⟩, ⟨5483, 5515, 1024, 43, 12, 1, false⟩,
   ⟨5515, 5547, 1024, 43, 12, 1, false⟩]
private theorem b4_10aa_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b4_10aa_pPos b4_10aa_pNeg b4_10aa_pPosCol b4_10aa_pNegCol
      5170 5177 13700 13725 10000 3 48 1 5547 1024 4331 1024 b4_10aa_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od3_g0_52 <|
  checkOddSegFast_nil (by decide)

private theorem b4_10aa_od3_g0 :
    OnRect 5170 5177 13700 13725 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b4_10aa_alpha 48 1 3
        4331 1024 5547 1024) :=
  b4_10aa_gOddSeg 3 4331 1024 (by decide) 5547 1024 (by decide)
    b4_10aa_od3_g0_boxes rfl b4_10aa_od3_g0_ok

private theorem b4_10aa_od4_g0_0 :
    b4_10aa_odBoxOk 4
      ⟨3095, 3102, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od4_g0_1 :
    b4_10aa_odBoxOk 4
      ⟨3102, 3109, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od4_g0_2 :
    b4_10aa_odBoxOk 4
      ⟨3109, 3116, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od4_g0_3 :
    b4_10aa_odBoxOk 4
      ⟨3116, 3123, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od4_g0_4 :
    b4_10aa_odBoxOk 4
      ⟨6246, 6253, 1024, 48, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od4_g0_5 :
    b4_10aa_odBoxOk 4
      ⟨6253, 6260, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od4_g0_6 :
    b4_10aa_odBoxOk 4
      ⟨6260, 6267, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od4_g0_7 :
    b4_10aa_odBoxOk 4
      ⟨6267, 6274, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od4_g0_8 :
    b4_10aa_odBoxOk 4
      ⟨6274, 6281, 1024, 48, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od4_g0_9 :
    b4_10aa_odBoxOk 4
      ⟨12562, 12569, 2048, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od4_g0_10 :
    b4_10aa_odBoxOk 4
      ⟨12569, 12576, 2048, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od4_g0_11 :
    b4_10aa_odBoxOk 4
      ⟨25152, 25159, 4096, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od4_g0_12 :
    b4_10aa_odBoxOk 4
      ⟨25159, 25166, 4096, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od4_g0_13 :
    b4_10aa_odBoxOk 4
      ⟨25166, 25173, 4096, 48, 17, 2, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od4_g0_14 :
    b4_10aa_odBoxOk 4
      ⟨25173, 25180, 4096, 48, 18, 2, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od4_g0_15 :
    b4_10aa_odBoxOk 4
      ⟨25180, 25187, 4096, 48, 17, 2, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od4_g0_16 :
    b4_10aa_odBoxOk 4
      ⟨25187, 25194, 4096, 48, 17, 2, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od4_g0_17 :
    b4_10aa_odBoxOk 4
      ⟨25194, 25201, 4096, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od4_g0_18 :
    b4_10aa_odBoxOk 4
      ⟨25201, 25215, 4096, 48, 16, 2, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od4_g0_19 :
    b4_10aa_odBoxOk 4
      ⟨25215, 25229, 4096, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od4_g0_20 :
    b4_10aa_odBoxOk 4
      ⟨25229, 25243, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od4_g0_21 :
    b4_10aa_odBoxOk 4
      ⟨25243, 25271, 4096, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od4_g0_22 :
    b4_10aa_odBoxOk 4
      ⟨25271, 25299, 4096, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od4_g0_23 :
    b4_10aa_odBoxOk 4
      ⟨25299, 25327, 4096, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od4_g0_24 :
    b4_10aa_odBoxOk 4
      ⟨25327, 25355, 4096, 48, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od4_g0_25 :
    b4_10aa_odBoxOk 4
      ⟨25355, 25411, 4096, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od4_g0_26 :
    b4_10aa_odBoxOk 4
      ⟨25411, 25467, 4096, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od4_g0_27 :
    b4_10aa_odBoxOk 4
      ⟨25467, 25523, 4096, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od4_g0_28 :
    b4_10aa_odBoxOk 4
      ⟨25523, 25579, 4096, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od4_g0_29 :
    b4_10aa_odBoxOk 4
      ⟨25579, 25656, 4096, 42, 11, 1, false⟩ = true := by
  decide +kernel
private def b4_10aa_od4_g0_boxes : List OddFastBox :=
  [⟨3095, 3102, 512, 42, 11, 1, false⟩, ⟨3102, 3109, 512, 42, 12, 1, false⟩,
   ⟨3109, 3116, 512, 42, 12, 1, false⟩, ⟨3116, 3123, 512, 42, 13, 1, false⟩,
   ⟨6246, 6253, 1024, 48, 12, 1, false⟩, ⟨6253, 6260, 1024, 48, 13, 1, false⟩,
   ⟨6260, 6267, 1024, 48, 13, 1, false⟩, ⟨6267, 6274, 1024, 48, 14, 1, false⟩,
   ⟨6274, 6281, 1024, 48, 20, 1, false⟩, ⟨12562, 12569, 2048, 48, 15, 1, false⟩,
   ⟨12569, 12576, 2048, 48, 16, 1, false⟩, ⟨25152, 25159, 4096, 48, 16, 1, false⟩,
   ⟨25159, 25166, 4096, 48, 17, 1, false⟩, ⟨25166, 25173, 4096, 48, 17, 2, false⟩,
   ⟨25173, 25180, 4096, 48, 18, 2, false⟩, ⟨25180, 25187, 4096, 48, 17, 2, false⟩,
   ⟨25187, 25194, 4096, 48, 17, 2, false⟩, ⟨25194, 25201, 4096, 48, 17, 1, false⟩,
   ⟨25201, 25215, 4096, 48, 16, 2, false⟩, ⟨25215, 25229, 4096, 48, 15, 1, false⟩,
   ⟨25229, 25243, 4096, 48, 14, 1, false⟩, ⟨25243, 25271, 4096, 48, 15, 1, false⟩,
   ⟨25271, 25299, 4096, 48, 14, 1, false⟩, ⟨25299, 25327, 4096, 48, 13, 1, false⟩,
   ⟨25327, 25355, 4096, 48, 12, 1, false⟩, ⟨25355, 25411, 4096, 42, 14, 1, false⟩,
   ⟨25411, 25467, 4096, 42, 12, 1, false⟩, ⟨25467, 25523, 4096, 42, 12, 1, false⟩,
   ⟨25523, 25579, 4096, 42, 11, 1, false⟩, ⟨25579, 25656, 4096, 42, 11, 1, false⟩]
private theorem b4_10aa_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b4_10aa_pPos b4_10aa_pNeg b4_10aa_pPosCol b4_10aa_pNegCol
      5170 5177 13700 13725 10000 4 48 1 25656 4096 3095 512 b4_10aa_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od4_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od4_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od4_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od4_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od4_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od4_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od4_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od4_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od4_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od4_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od4_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od4_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od4_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od4_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od4_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od4_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od4_g0_29 <|
  checkOddSegFast_nil (by decide)

private theorem b4_10aa_od4_g0 :
    OnRect 5170 5177 13700 13725 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b4_10aa_alpha 48 1 4
        3095 512 25656 4096) :=
  b4_10aa_gOddSeg 4 3095 512 (by decide) 25656 4096 (by decide)
    b4_10aa_od4_g0_boxes rfl b4_10aa_od4_g0_ok

private theorem b4_10aa_od6_g0_0 :
    b4_10aa_odBoxOk 6
      ⟨3845, 3854, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od6_g0_1 :
    b4_10aa_odBoxOk 6
      ⟨3854, 3863, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od6_g0_2 :
    b4_10aa_odBoxOk 6
      ⟨3863, 3872, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od6_g0_3 :
    b4_10aa_odBoxOk 6
      ⟨3872, 3881, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od6_g0_4 :
    b4_10aa_odBoxOk 6
      ⟨3881, 3890, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od6_g0_5 :
    b4_10aa_odBoxOk 6
      ⟨3890, 3899, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od6_g0_6 :
    b4_10aa_odBoxOk 6
      ⟨3899, 3908, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10aa_od6_g0_7 :
    b4_10aa_odBoxOk 6
      ⟨3908, 3917, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private def b4_10aa_od6_g0_boxes : List OddFastBox :=
  [⟨3845, 3854, 512, 41, 12, 1, false⟩, ⟨3854, 3863, 512, 41, 12, 1, false⟩,
   ⟨3863, 3872, 512, 41, 13, 1, false⟩, ⟨3872, 3881, 512, 41, 13, 1, false⟩,
   ⟨3881, 3890, 512, 41, 13, 1, false⟩, ⟨3890, 3899, 512, 41, 13, 1, false⟩,
   ⟨3899, 3908, 512, 41, 12, 1, false⟩, ⟨3908, 3917, 512, 41, 12, 1, false⟩]
private theorem b4_10aa_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b4_10aa_pPos b4_10aa_pNeg b4_10aa_pPosCol b4_10aa_pNegCol
      5170 5177 13700 13725 10000 6 48 1 3917 512 3845 512 b4_10aa_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od6_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b4_10aa_od6_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem b4_10aa_od6_g0 :
    OnRect 5170 5177 13700 13725 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b4_10aa_alpha 48 1 6
        3845 512 3917 512) :=
  b4_10aa_gOddSeg 6 3845 512 (by decide) 3917 512 (by decide)
    b4_10aa_od6_g0_boxes rfl b4_10aa_od6_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
