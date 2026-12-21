/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A12bCore

/-!
# Tile-level gap boxes for `m7a_12b` (windows the parent `pcp084` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7a_12b_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7a_12b_m11 m7a_12b_m12 m7a_12b_m22
      m7a_12b_m11Col m7a_12b_m12Col m7a_12b_m22Col
      m7a_12b_hsI m7a_12b_hσI m7a_12b_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1024 1027 2525 2530 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7a_12b_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_12b_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7a_12b_m11 m7a_12b_m12 m7a_12b_m22
    m7a_12b_m11Col m7a_12b_m12Col m7a_12b_m22Col
    (by decide) (by decide) (by decide) m7a_12b_mat_ok
    m7a_12b_m11Col_ok m7a_12b_m12Col_ok m7a_12b_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7a_12b_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7a_12b_pPos m7a_12b_pNeg
      m7a_12b_pPosCol m7a_12b_pNegCol
      1024 1027 2525 2530 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1024 1027 2525 2530 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_12b_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7a_12b_δ0I.Mem s35_scale
      (((2525 + 2530 - (1024 + 1027) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7a_12b_hδI.Mem s35_scale
      (((2530 - 2525 + (1027 - 1024) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_12b_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_12b_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7a_12b_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7a_12b_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_12b_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7a_12b_psi_ok
    m7a_12b_pPosCol_ok m7a_12b_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7a_12b_od0_g0_0 :
    m7a_12b_odBoxOk 0
      ⟨96, 97, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private def m7a_12b_od0_g0_boxes : List OddFastBox :=
  [⟨96, 97, 32, 45, 11, 1, false⟩]
private theorem m7a_12b_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_12b_pPos m7a_12b_pNeg m7a_12b_pPosCol m7a_12b_pNegCol
      1024 1027 2525 2530 2000 0 48 1 97 32 96 32 m7a_12b_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_12b_od0_g0 :
    OnRect 1024 1027 2525 2530 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_12b_alpha 48 1 0
        96 32 97 32) :=
  m7a_12b_gOddSeg 0 96 32 (by decide) 97 32 (by decide)
    m7a_12b_od0_g0_boxes rfl m7a_12b_od0_g0_ok

private theorem m7a_12b_od1_g0_0 :
    m7a_12b_odBoxOk 1
      ⟨64, 65, 32, 46, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_12b_od1_g0_1 :
    m7a_12b_odBoxOk 1
      ⟨65, 66, 32, 46, 13, 1, true⟩ = true := by
  decide +kernel
private def m7a_12b_od1_g0_boxes : List OddFastBox :=
  [⟨64, 65, 32, 46, 14, 4, true⟩, ⟨65, 66, 32, 46, 13, 1, true⟩]
private theorem m7a_12b_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_12b_pPos m7a_12b_pNeg m7a_12b_pPosCol m7a_12b_pNegCol
      1024 1027 2525 2530 2000 1 48 1 66 32 64 32 m7a_12b_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od1_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_12b_od1_g0 :
    OnRect 1024 1027 2525 2530 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_12b_alpha 48 1 1
        64 32 66 32) :=
  m7a_12b_gOddSeg 1 64 32 (by decide) 66 32 (by decide)
    m7a_12b_od1_g0_boxes rfl m7a_12b_od1_g0_ok

private theorem m7a_12b_od2_g0_0 :
    m7a_12b_odBoxOk 2
      ⟨3335, 3367, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_1 :
    m7a_12b_odBoxOk 2
      ⟨3367, 3399, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_2 :
    m7a_12b_odBoxOk 2
      ⟨3399, 3431, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_3 :
    m7a_12b_odBoxOk 2
      ⟨3431, 3463, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_4 :
    m7a_12b_odBoxOk 2
      ⟨3463, 3479, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_5 :
    m7a_12b_odBoxOk 2
      ⟨3479, 3495, 1024, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_6 :
    m7a_12b_odBoxOk 2
      ⟨3495, 3511, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_7 :
    m7a_12b_odBoxOk 2
      ⟨3511, 3527, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_8 :
    m7a_12b_odBoxOk 2
      ⟨3527, 3543, 1024, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_9 :
    m7a_12b_odBoxOk 2
      ⟨3543, 3559, 1024, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_10 :
    m7a_12b_odBoxOk 2
      ⟨3559, 3575, 1024, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_11 :
    m7a_12b_odBoxOk 2
      ⟨3575, 3591, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_12 :
    m7a_12b_odBoxOk 2
      ⟨3591, 3599, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_13 :
    m7a_12b_odBoxOk 2
      ⟨3599, 3607, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_14 :
    m7a_12b_odBoxOk 2
      ⟨3607, 3623, 1024, 45, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_15 :
    m7a_12b_odBoxOk 2
      ⟨3623, 3639, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_16 :
    m7a_12b_odBoxOk 2
      ⟨3639, 3655, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_17 :
    m7a_12b_odBoxOk 2
      ⟨3655, 3671, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_18 :
    m7a_12b_odBoxOk 2
      ⟨3671, 3687, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_19 :
    m7a_12b_odBoxOk 2
      ⟨3687, 3703, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_20 :
    m7a_12b_odBoxOk 2
      ⟨3703, 3719, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_21 :
    m7a_12b_odBoxOk 2
      ⟨3719, 3735, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_22 :
    m7a_12b_odBoxOk 2
      ⟨3735, 3751, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_23 :
    m7a_12b_odBoxOk 2
      ⟨3751, 3783, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_24 :
    m7a_12b_odBoxOk 2
      ⟨3783, 3815, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_25 :
    m7a_12b_odBoxOk 2
      ⟨3815, 3847, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_26 :
    m7a_12b_odBoxOk 2
      ⟨3847, 3879, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_27 :
    m7a_12b_odBoxOk 2
      ⟨3879, 3911, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_28 :
    m7a_12b_odBoxOk 2
      ⟨3911, 3943, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_29 :
    m7a_12b_odBoxOk 2
      ⟨3943, 3975, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_30 :
    m7a_12b_odBoxOk 2
      ⟨3975, 4007, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_31 :
    m7a_12b_odBoxOk 2
      ⟨4007, 4039, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_32 :
    m7a_12b_odBoxOk 2
      ⟨4039, 4071, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_33 :
    m7a_12b_odBoxOk 2
      ⟨4071, 4103, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_34 :
    m7a_12b_odBoxOk 2
      ⟨4103, 4135, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_35 :
    m7a_12b_odBoxOk 2
      ⟨4135, 4167, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_36 :
    m7a_12b_odBoxOk 2
      ⟨4167, 4199, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_37 :
    m7a_12b_odBoxOk 2
      ⟨4199, 4231, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_38 :
    m7a_12b_odBoxOk 2
      ⟨4231, 4263, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_39 :
    m7a_12b_odBoxOk 2
      ⟨4263, 4295, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_40 :
    m7a_12b_odBoxOk 2
      ⟨4295, 4327, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_41 :
    m7a_12b_odBoxOk 2
      ⟨4327, 4359, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_42 :
    m7a_12b_odBoxOk 2
      ⟨4359, 4391, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_43 :
    m7a_12b_odBoxOk 2
      ⟨4391, 4423, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_44 :
    m7a_12b_odBoxOk 2
      ⟨4423, 4455, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_45 :
    m7a_12b_odBoxOk 2
      ⟨4455, 4487, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_46 :
    m7a_12b_odBoxOk 2
      ⟨4487, 4519, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_47 :
    m7a_12b_odBoxOk 2
      ⟨4519, 4551, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_48 :
    m7a_12b_odBoxOk 2
      ⟨4551, 4583, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_49 :
    m7a_12b_odBoxOk 2
      ⟨4583, 4615, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_50 :
    m7a_12b_odBoxOk 2
      ⟨4615, 4647, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_51 :
    m7a_12b_odBoxOk 2
      ⟨4647, 4679, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_52 :
    m7a_12b_odBoxOk 2
      ⟨4679, 4711, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_53 :
    m7a_12b_odBoxOk 2
      ⟨4711, 4743, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_54 :
    m7a_12b_odBoxOk 2
      ⟨4743, 4775, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_55 :
    m7a_12b_odBoxOk 2
      ⟨4775, 4807, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_56 :
    m7a_12b_odBoxOk 2
      ⟨4807, 4839, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_57 :
    m7a_12b_odBoxOk 2
      ⟨4839, 4871, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_58 :
    m7a_12b_odBoxOk 2
      ⟨4871, 4903, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od2_g0_59 :
    m7a_12b_odBoxOk 2
      ⟨4903, 4935, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def m7a_12b_od2_g0_boxes : List OddFastBox :=
  [⟨3335, 3367, 1024, 45, 12, 1, true⟩, ⟨3367, 3399, 1024, 45, 13, 1, true⟩,
   ⟨3399, 3431, 1024, 45, 13, 1, true⟩, ⟨3431, 3463, 1024, 45, 15, 1, true⟩,
   ⟨3463, 3479, 1024, 45, 13, 1, true⟩, ⟨3479, 3495, 1024, 45, 14, 1, true⟩,
   ⟨3495, 3511, 1024, 45, 15, 1, true⟩, ⟨3511, 3527, 1024, 45, 15, 1, true⟩,
   ⟨3527, 3543, 1024, 45, 16, 1, true⟩, ⟨3543, 3559, 1024, 45, 17, 1, true⟩,
   ⟨3559, 3575, 1024, 45, 16, 1, true⟩, ⟨3575, 3591, 1024, 45, 15, 1, true⟩,
   ⟨3591, 3599, 1024, 45, 14, 1, false⟩, ⟨3599, 3607, 1024, 45, 13, 1, false⟩,
   ⟨3607, 3623, 1024, 45, 17, 1, false⟩, ⟨3623, 3639, 1024, 45, 14, 1, false⟩,
   ⟨3639, 3655, 1024, 45, 13, 1, false⟩, ⟨3655, 3671, 1024, 45, 13, 1, false⟩,
   ⟨3671, 3687, 1024, 45, 13, 1, false⟩, ⟨3687, 3703, 1024, 45, 13, 1, false⟩,
   ⟨3703, 3719, 1024, 45, 12, 1, false⟩, ⟨3719, 3735, 1024, 45, 12, 1, false⟩,
   ⟨3735, 3751, 1024, 45, 12, 1, false⟩, ⟨3751, 3783, 1024, 45, 14, 1, false⟩,
   ⟨3783, 3815, 1024, 45, 13, 1, false⟩, ⟨3815, 3847, 1024, 45, 12, 1, false⟩,
   ⟨3847, 3879, 1024, 45, 12, 1, false⟩, ⟨3879, 3911, 1024, 45, 12, 1, false⟩,
   ⟨3911, 3943, 1024, 45, 12, 1, false⟩, ⟨3943, 3975, 1024, 45, 11, 1, false⟩,
   ⟨3975, 4007, 1024, 45, 11, 1, false⟩, ⟨4007, 4039, 1024, 45, 11, 1, false⟩,
   ⟨4039, 4071, 1024, 45, 11, 1, false⟩, ⟨4071, 4103, 1024, 45, 11, 1, false⟩,
   ⟨4103, 4135, 1024, 44, 11, 1, false⟩, ⟨4135, 4167, 1024, 44, 11, 1, false⟩,
   ⟨4167, 4199, 1024, 44, 11, 1, false⟩, ⟨4199, 4231, 1024, 44, 11, 1, false⟩,
   ⟨4231, 4263, 1024, 44, 11, 1, false⟩, ⟨4263, 4295, 1024, 44, 11, 1, false⟩,
   ⟨4295, 4327, 1024, 44, 11, 1, false⟩, ⟨4327, 4359, 1024, 44, 11, 1, false⟩,
   ⟨4359, 4391, 1024, 44, 11, 1, false⟩, ⟨4391, 4423, 1024, 44, 12, 1, false⟩,
   ⟨4423, 4455, 1024, 44, 12, 1, false⟩, ⟨4455, 4487, 1024, 44, 12, 1, false⟩,
   ⟨4487, 4519, 1024, 44, 12, 1, false⟩, ⟨4519, 4551, 1024, 44, 12, 1, false⟩,
   ⟨4551, 4583, 1024, 44, 12, 1, false⟩, ⟨4583, 4615, 1024, 44, 12, 1, false⟩,
   ⟨4615, 4647, 1024, 44, 12, 1, false⟩, ⟨4647, 4679, 1024, 44, 12, 1, false⟩,
   ⟨4679, 4711, 1024, 44, 12, 1, false⟩, ⟨4711, 4743, 1024, 44, 12, 1, false⟩,
   ⟨4743, 4775, 1024, 44, 11, 1, false⟩, ⟨4775, 4807, 1024, 44, 11, 1, false⟩,
   ⟨4807, 4839, 1024, 44, 11, 1, false⟩, ⟨4839, 4871, 1024, 44, 11, 1, false⟩,
   ⟨4871, 4903, 1024, 44, 11, 1, false⟩, ⟨4903, 4935, 1024, 44, 11, 1, false⟩]
private theorem m7a_12b_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_12b_pPos m7a_12b_pNeg m7a_12b_pPosCol m7a_12b_pNegCol
      1024 1027 2525 2530 2000 2 48 1 4935 1024 3335 1024 m7a_12b_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od2_g0_59 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_12b_od2_g0 :
    OnRect 1024 1027 2525 2530 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_12b_alpha 48 1 2
        3335 1024 4935 1024) :=
  m7a_12b_gOddSeg 2 3335 1024 (by decide) 4935 1024 (by decide)
    m7a_12b_od2_g0_boxes rfl m7a_12b_od2_g0_ok

private theorem m7a_12b_od3_g0_0 :
    m7a_12b_odBoxOk 3
      ⟨4281, 4313, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_12b_od3_g0_1 :
    m7a_12b_odBoxOk 3
      ⟨4313, 4345, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_12b_od3_g0_2 :
    m7a_12b_odBoxOk 3
      ⟨4345, 4377, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_12b_od3_g0_3 :
    m7a_12b_odBoxOk 3
      ⟨4377, 4409, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_12b_od3_g0_4 :
    m7a_12b_odBoxOk 3
      ⟨4409, 4441, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_12b_od3_g0_5 :
    m7a_12b_odBoxOk 3
      ⟨4441, 4473, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_12b_od3_g0_6 :
    m7a_12b_odBoxOk 3
      ⟨4473, 4505, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_12b_od3_g0_7 :
    m7a_12b_odBoxOk 3
      ⟨4505, 4537, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_12b_od3_g0_8 :
    m7a_12b_odBoxOk 3
      ⟨4537, 4569, 1024, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_12b_od3_g0_9 :
    m7a_12b_odBoxOk 3
      ⟨4569, 4601, 1024, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_12b_od3_g0_10 :
    m7a_12b_odBoxOk 3
      ⟨4601, 4633, 1024, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_12b_od3_g0_11 :
    m7a_12b_odBoxOk 3
      ⟨4633, 4649, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od3_g0_12 :
    m7a_12b_odBoxOk 3
      ⟨4649, 4665, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od3_g0_13 :
    m7a_12b_odBoxOk 3
      ⟨4665, 4681, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od3_g0_14 :
    m7a_12b_odBoxOk 3
      ⟨4681, 4697, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od3_g0_15 :
    m7a_12b_odBoxOk 3
      ⟨4697, 4713, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od3_g0_16 :
    m7a_12b_odBoxOk 3
      ⟨4713, 4729, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od3_g0_17 :
    m7a_12b_odBoxOk 3
      ⟨4729, 4745, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od3_g0_18 :
    m7a_12b_odBoxOk 3
      ⟨4745, 4761, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od3_g0_19 :
    m7a_12b_odBoxOk 3
      ⟨4761, 4777, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od3_g0_20 :
    m7a_12b_odBoxOk 3
      ⟨4777, 4793, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od3_g0_21 :
    m7a_12b_odBoxOk 3
      ⟨4793, 4825, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od3_g0_22 :
    m7a_12b_odBoxOk 3
      ⟨4825, 4857, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od3_g0_23 :
    m7a_12b_odBoxOk 3
      ⟨4857, 4889, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od3_g0_24 :
    m7a_12b_odBoxOk 3
      ⟨4889, 4921, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od3_g0_25 :
    m7a_12b_odBoxOk 3
      ⟨4921, 4953, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od3_g0_26 :
    m7a_12b_odBoxOk 3
      ⟨4953, 4985, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od3_g0_27 :
    m7a_12b_odBoxOk 3
      ⟨4985, 5017, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_12b_od3_g0_28 :
    m7a_12b_odBoxOk 3
      ⟨5017, 5049, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def m7a_12b_od3_g0_boxes : List OddFastBox :=
  [⟨4281, 4313, 1024, 44, 12, 1, true⟩, ⟨4313, 4345, 1024, 44, 12, 1, true⟩,
   ⟨4345, 4377, 1024, 44, 12, 1, true⟩, ⟨4377, 4409, 1024, 44, 12, 1, true⟩,
   ⟨4409, 4441, 1024, 44, 13, 1, true⟩, ⟨4441, 4473, 1024, 44, 13, 1, true⟩,
   ⟨4473, 4505, 1024, 44, 14, 1, true⟩, ⟨4505, 4537, 1024, 44, 14, 1, true⟩,
   ⟨4537, 4569, 1024, 44, 16, 1, true⟩, ⟨4569, 4601, 1024, 44, 14, 4, true⟩,
   ⟨4601, 4633, 1024, 44, 16, 4, true⟩, ⟨4633, 4649, 1024, 44, 14, 1, false⟩,
   ⟨4649, 4665, 1024, 44, 13, 1, false⟩, ⟨4665, 4681, 1024, 44, 13, 1, false⟩,
   ⟨4681, 4697, 1024, 44, 13, 1, false⟩, ⟨4697, 4713, 1024, 44, 13, 1, false⟩,
   ⟨4713, 4729, 1024, 44, 12, 1, false⟩, ⟨4729, 4745, 1024, 44, 12, 1, false⟩,
   ⟨4745, 4761, 1024, 44, 12, 1, false⟩, ⟨4761, 4777, 1024, 44, 12, 1, false⟩,
   ⟨4777, 4793, 1024, 44, 12, 1, false⟩, ⟨4793, 4825, 1024, 44, 14, 1, false⟩,
   ⟨4825, 4857, 1024, 44, 13, 1, false⟩, ⟨4857, 4889, 1024, 44, 12, 1, false⟩,
   ⟨4889, 4921, 1024, 44, 12, 1, false⟩, ⟨4921, 4953, 1024, 44, 12, 1, false⟩,
   ⟨4953, 4985, 1024, 44, 11, 1, false⟩, ⟨4985, 5017, 1024, 44, 11, 1, false⟩,
   ⟨5017, 5049, 1024, 44, 11, 1, false⟩]
private theorem m7a_12b_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_12b_pPos m7a_12b_pNeg m7a_12b_pPosCol m7a_12b_pNegCol
      1024 1027 2525 2530 2000 3 48 1 5049 1024 4281 1024 m7a_12b_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_12b_od3_g0_28 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_12b_od3_g0 :
    OnRect 1024 1027 2525 2530 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_12b_alpha 48 1 3
        4281 1024 5049 1024) :=
  m7a_12b_gOddSeg 3 4281 1024 (by decide) 5049 1024 (by decide)
    m7a_12b_od3_g0_boxes rfl m7a_12b_od3_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
