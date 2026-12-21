/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B18aaCore

/-!
# Tile-level gap boxes for `m8b_18aa` (windows the parent `pcp014` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m8b_18aa_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m8b_18aa_m11 m8b_18aa_m12 m8b_18aa_m22
      m8b_18aa_m11Col m8b_18aa_m12Col m8b_18aa_m22Col
      m8b_18aa_hsI m8b_18aa_hσI m8b_18aa_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2064 2068 5160 5165 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8b_18aa_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m8b_18aa_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m8b_18aa_m11 m8b_18aa_m12 m8b_18aa_m22
    m8b_18aa_m11Col m8b_18aa_m12Col m8b_18aa_m22Col
    (by decide) (by decide) (by decide) m8b_18aa_mat_ok
    m8b_18aa_m11Col_ok m8b_18aa_m12Col_ok m8b_18aa_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m8b_18aa_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m8b_18aa_pPos m8b_18aa_pNeg
      m8b_18aa_pPosCol m8b_18aa_pNegCol
      2064 2068 5160 5165 4000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2064 2068 5160 5165 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_18aa_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m8b_18aa_δ0I.Mem s35_scale
      (((5160 + 5165 - (2064 + 2068) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m8b_18aa_hδI.Mem s35_scale
      (((5165 - 5160 + (2068 - 2064) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m8b_18aa_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m8b_18aa_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m8b_18aa_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m8b_18aa_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m8b_18aa_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m8b_18aa_psi_ok
    m8b_18aa_pPosCol_ok m8b_18aa_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m8b_18aa_od0_g0_0 :
    m8b_18aa_odBoxOk 0
      ⟨96, 97, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private def m8b_18aa_od0_g0_boxes : List OddFastBox :=
  [⟨96, 97, 32, 45, 9, 1, false⟩]
private theorem m8b_18aa_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_18aa_pPos m8b_18aa_pNeg m8b_18aa_pPosCol m8b_18aa_pNegCol
      2064 2068 5160 5165 4000 0 48 1 97 32 96 32 m8b_18aa_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_18aa_od0_g0 :
    OnRect 2064 2068 5160 5165 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_18aa_alpha 48 1 0
        96 32 97 32) :=
  m8b_18aa_gOddSeg 0 96 32 (by decide) 97 32 (by decide)
    m8b_18aa_od0_g0_boxes rfl m8b_18aa_od0_g0_ok

private theorem m8b_18aa_od1_g0_0 :
    m8b_18aa_odBoxOk 1
      ⟨128, 129, 64, 46, 10, 1, true⟩ = true := by
  decide +kernel
private def m8b_18aa_od1_g0_boxes : List OddFastBox :=
  [⟨128, 129, 64, 46, 10, 1, true⟩]
private theorem m8b_18aa_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_18aa_pPos m8b_18aa_pNeg m8b_18aa_pPosCol m8b_18aa_pNegCol
      2064 2068 5160 5165 4000 1 48 1 129 64 128 64 m8b_18aa_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od1_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_18aa_od1_g0 :
    OnRect 2064 2068 5160 5165 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_18aa_alpha 48 1 1
        128 64 129 64) :=
  m8b_18aa_gOddSeg 1 128 64 (by decide) 129 64 (by decide)
    m8b_18aa_od1_g0_boxes rfl m8b_18aa_od1_g0_ok

private theorem m8b_18aa_od2_g0_0 :
    m8b_18aa_odBoxOk 2
      ⟨3303, 3367, 1024, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_1 :
    m8b_18aa_odBoxOk 2
      ⟨3367, 3431, 1024, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_2 :
    m8b_18aa_odBoxOk 2
      ⟨3431, 3495, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_3 :
    m8b_18aa_odBoxOk 2
      ⟨3495, 3559, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_4 :
    m8b_18aa_odBoxOk 2
      ⟨3559, 3623, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_5 :
    m8b_18aa_odBoxOk 2
      ⟨3623, 3655, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_6 :
    m8b_18aa_odBoxOk 2
      ⟨3655, 3687, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_7 :
    m8b_18aa_odBoxOk 2
      ⟨3687, 3719, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_8 :
    m8b_18aa_odBoxOk 2
      ⟨3719, 3751, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_9 :
    m8b_18aa_odBoxOk 2
      ⟨3751, 3783, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_10 :
    m8b_18aa_odBoxOk 2
      ⟨3783, 3815, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_11 :
    m8b_18aa_odBoxOk 2
      ⟨3815, 3847, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_12 :
    m8b_18aa_odBoxOk 2
      ⟨3847, 3879, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_13 :
    m8b_18aa_odBoxOk 2
      ⟨3879, 3911, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_14 :
    m8b_18aa_odBoxOk 2
      ⟨3911, 3943, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_15 :
    m8b_18aa_odBoxOk 2
      ⟨3943, 3975, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_16 :
    m8b_18aa_odBoxOk 2
      ⟨3975, 4007, 1024, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_17 :
    m8b_18aa_odBoxOk 2
      ⟨4007, 4071, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_18 :
    m8b_18aa_odBoxOk 2
      ⟨4071, 4135, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_19 :
    m8b_18aa_odBoxOk 2
      ⟨4135, 4199, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_20 :
    m8b_18aa_odBoxOk 2
      ⟨4199, 4263, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_21 :
    m8b_18aa_odBoxOk 2
      ⟨4263, 4327, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_22 :
    m8b_18aa_odBoxOk 2
      ⟨4327, 4391, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_23 :
    m8b_18aa_odBoxOk 2
      ⟨4391, 4455, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_24 :
    m8b_18aa_odBoxOk 2
      ⟨4455, 4519, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_25 :
    m8b_18aa_odBoxOk 2
      ⟨4519, 4551, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_26 :
    m8b_18aa_odBoxOk 2
      ⟨4551, 4583, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_27 :
    m8b_18aa_odBoxOk 2
      ⟨4583, 4615, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_28 :
    m8b_18aa_odBoxOk 2
      ⟨4615, 4647, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_29 :
    m8b_18aa_odBoxOk 2
      ⟨4647, 4679, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_30 :
    m8b_18aa_odBoxOk 2
      ⟨4679, 4711, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_31 :
    m8b_18aa_odBoxOk 2
      ⟨4711, 4743, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_32 :
    m8b_18aa_odBoxOk 2
      ⟨4743, 4775, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_33 :
    m8b_18aa_odBoxOk 2
      ⟨4775, 4807, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_34 :
    m8b_18aa_odBoxOk 2
      ⟨4807, 4839, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_35 :
    m8b_18aa_odBoxOk 2
      ⟨4839, 4871, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_36 :
    m8b_18aa_odBoxOk 2
      ⟨4871, 4903, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_37 :
    m8b_18aa_odBoxOk 2
      ⟨4903, 4935, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_38 :
    m8b_18aa_odBoxOk 2
      ⟨4935, 4967, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_39 :
    m8b_18aa_odBoxOk 2
      ⟨4967, 4999, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_40 :
    m8b_18aa_odBoxOk 2
      ⟨4999, 5031, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_41 :
    m8b_18aa_odBoxOk 2
      ⟨5031, 5063, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_42 :
    m8b_18aa_odBoxOk 2
      ⟨5063, 5095, 1024, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_43 :
    m8b_18aa_odBoxOk 2
      ⟨5095, 5127, 1024, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_44 :
    m8b_18aa_odBoxOk 2
      ⟨5127, 5159, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_45 :
    m8b_18aa_odBoxOk 2
      ⟨5159, 5191, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_46 :
    m8b_18aa_odBoxOk 2
      ⟨5191, 5255, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_47 :
    m8b_18aa_odBoxOk 2
      ⟨5255, 5319, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_48 :
    m8b_18aa_odBoxOk 2
      ⟨5319, 5383, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_49 :
    m8b_18aa_odBoxOk 2
      ⟨5383, 5447, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_50 :
    m8b_18aa_odBoxOk 2
      ⟨5447, 5511, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od2_g0_51 :
    m8b_18aa_odBoxOk 2
      ⟨5511, 5575, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private def m8b_18aa_od2_g0_boxes : List OddFastBox :=
  [⟨3303, 3367, 1024, 45, 11, 1, true⟩, ⟨3367, 3431, 1024, 45, 11, 1, true⟩,
   ⟨3431, 3495, 1024, 45, 12, 1, true⟩, ⟨3495, 3559, 1024, 45, 12, 1, true⟩,
   ⟨3559, 3623, 1024, 45, 12, 1, true⟩, ⟨3623, 3655, 1024, 45, 11, 1, false⟩,
   ⟨3655, 3687, 1024, 45, 11, 1, false⟩, ⟨3687, 3719, 1024, 45, 11, 1, false⟩,
   ⟨3719, 3751, 1024, 45, 11, 1, false⟩, ⟨3751, 3783, 1024, 45, 11, 1, false⟩,
   ⟨3783, 3815, 1024, 45, 11, 1, false⟩, ⟨3815, 3847, 1024, 45, 11, 1, false⟩,
   ⟨3847, 3879, 1024, 45, 11, 1, false⟩, ⟨3879, 3911, 1024, 45, 11, 1, false⟩,
   ⟨3911, 3943, 1024, 45, 11, 1, false⟩, ⟨3943, 3975, 1024, 45, 11, 1, false⟩,
   ⟨3975, 4007, 1024, 45, 10, 1, false⟩, ⟨4007, 4071, 1024, 45, 13, 1, false⟩,
   ⟨4071, 4135, 1024, 45, 13, 1, false⟩, ⟨4135, 4199, 1024, 44, 13, 1, false⟩,
   ⟨4199, 4263, 1024, 44, 13, 1, false⟩, ⟨4263, 4327, 1024, 44, 13, 1, false⟩,
   ⟨4327, 4391, 1024, 44, 13, 1, false⟩, ⟨4391, 4455, 1024, 44, 13, 1, false⟩,
   ⟨4455, 4519, 1024, 44, 13, 1, false⟩, ⟨4519, 4551, 1024, 44, 10, 1, false⟩,
   ⟨4551, 4583, 1024, 44, 10, 1, false⟩, ⟨4583, 4615, 1024, 44, 10, 1, false⟩,
   ⟨4615, 4647, 1024, 44, 10, 1, false⟩, ⟨4647, 4679, 1024, 44, 10, 1, false⟩,
   ⟨4679, 4711, 1024, 44, 10, 1, false⟩, ⟨4711, 4743, 1024, 44, 10, 1, false⟩,
   ⟨4743, 4775, 1024, 44, 10, 1, false⟩, ⟨4775, 4807, 1024, 44, 10, 1, false⟩,
   ⟨4807, 4839, 1024, 44, 10, 1, false⟩, ⟨4839, 4871, 1024, 44, 10, 1, false⟩,
   ⟨4871, 4903, 1024, 44, 10, 1, false⟩, ⟨4903, 4935, 1024, 44, 10, 1, false⟩,
   ⟨4935, 4967, 1024, 44, 10, 1, false⟩, ⟨4967, 4999, 1024, 44, 10, 1, false⟩,
   ⟨4999, 5031, 1024, 44, 10, 1, false⟩, ⟨5031, 5063, 1024, 44, 10, 1, false⟩,
   ⟨5063, 5095, 1024, 44, 9, 1, false⟩, ⟨5095, 5127, 1024, 44, 9, 1, false⟩,
   ⟨5127, 5159, 1024, 43, 9, 1, false⟩, ⟨5159, 5191, 1024, 43, 9, 1, false⟩,
   ⟨5191, 5255, 1024, 43, 13, 1, false⟩, ⟨5255, 5319, 1024, 43, 12, 1, false⟩,
   ⟨5319, 5383, 1024, 43, 11, 1, false⟩, ⟨5383, 5447, 1024, 43, 11, 1, false⟩,
   ⟨5447, 5511, 1024, 43, 11, 1, false⟩, ⟨5511, 5575, 1024, 43, 11, 1, false⟩]
private theorem m8b_18aa_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_18aa_pPos m8b_18aa_pNeg m8b_18aa_pPosCol m8b_18aa_pNegCol
      2064 2068 5160 5165 4000 2 48 1 5575 1024 3303 1024 m8b_18aa_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od2_g0_51 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_18aa_od2_g0 :
    OnRect 2064 2068 5160 5165 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_18aa_alpha 48 1 2
        3303 1024 5575 1024) :=
  m8b_18aa_gOddSeg 2 3303 1024 (by decide) 5575 1024 (by decide)
    m8b_18aa_od2_g0_boxes rfl m8b_18aa_od2_g0_ok

private theorem m8b_18aa_od3_g0_0 :
    m8b_18aa_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_1 :
    m8b_18aa_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_2 :
    m8b_18aa_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_3 :
    m8b_18aa_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_4 :
    m8b_18aa_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_5 :
    m8b_18aa_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_6 :
    m8b_18aa_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_7 :
    m8b_18aa_odBoxOk 3
      ⟨135, 136, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_8 :
    m8b_18aa_odBoxOk 3
      ⟨136, 137, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_9 :
    m8b_18aa_odBoxOk 3
      ⟨274, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_10 :
    m8b_18aa_odBoxOk 3
      ⟨275, 276, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_11 :
    m8b_18aa_odBoxOk 3
      ⟨276, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_12 :
    m8b_18aa_odBoxOk 3
      ⟨277, 278, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_13 :
    m8b_18aa_odBoxOk 3
      ⟨278, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_14 :
    m8b_18aa_odBoxOk 3
      ⟨279, 280, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_15 :
    m8b_18aa_odBoxOk 3
      ⟨280, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_16 :
    m8b_18aa_odBoxOk 3
      ⟨281, 282, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_17 :
    m8b_18aa_odBoxOk 3
      ⟨282, 283, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_18 :
    m8b_18aa_odBoxOk 3
      ⟨283, 284, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_19 :
    m8b_18aa_odBoxOk 3
      ⟨284, 285, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_20 :
    m8b_18aa_odBoxOk 3
      ⟨285, 286, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_21 :
    m8b_18aa_odBoxOk 3
      ⟨286, 287, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_22 :
    m8b_18aa_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_23 :
    m8b_18aa_odBoxOk 3
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_24 :
    m8b_18aa_odBoxOk 3
      ⟨577, 578, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_25 :
    m8b_18aa_odBoxOk 3
      ⟨578, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_26 :
    m8b_18aa_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_27 :
    m8b_18aa_odBoxOk 3
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_28 :
    m8b_18aa_odBoxOk 3
      ⟨581, 583, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_29 :
    m8b_18aa_odBoxOk 3
      ⟨583, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_30 :
    m8b_18aa_odBoxOk 3
      ⟨585, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_31 :
    m8b_18aa_odBoxOk 3
      ⟨587, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_32 :
    m8b_18aa_odBoxOk 3
      ⟨589, 591, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_33 :
    m8b_18aa_odBoxOk 3
      ⟨591, 593, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_34 :
    m8b_18aa_odBoxOk 3
      ⟨593, 595, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_35 :
    m8b_18aa_odBoxOk 3
      ⟨595, 597, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_36 :
    m8b_18aa_odBoxOk 3
      ⟨597, 599, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_37 :
    m8b_18aa_odBoxOk 3
      ⟨599, 601, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_38 :
    m8b_18aa_odBoxOk 3
      ⟨601, 603, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_39 :
    m8b_18aa_odBoxOk 3
      ⟨603, 605, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_40 :
    m8b_18aa_odBoxOk 3
      ⟨605, 607, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_41 :
    m8b_18aa_odBoxOk 3
      ⟨607, 609, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_42 :
    m8b_18aa_odBoxOk 3
      ⟨609, 611, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_43 :
    m8b_18aa_odBoxOk 3
      ⟨611, 615, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_44 :
    m8b_18aa_odBoxOk 3
      ⟨615, 619, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_45 :
    m8b_18aa_odBoxOk 3
      ⟨619, 623, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_46 :
    m8b_18aa_odBoxOk 3
      ⟨623, 627, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_47 :
    m8b_18aa_odBoxOk 3
      ⟨627, 631, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_48 :
    m8b_18aa_odBoxOk 3
      ⟨631, 635, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_49 :
    m8b_18aa_odBoxOk 3
      ⟨635, 639, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_50 :
    m8b_18aa_odBoxOk 3
      ⟨639, 643, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_51 :
    m8b_18aa_odBoxOk 3
      ⟨643, 647, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_52 :
    m8b_18aa_odBoxOk 3
      ⟨647, 651, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_53 :
    m8b_18aa_odBoxOk 3
      ⟨651, 655, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_54 :
    m8b_18aa_odBoxOk 3
      ⟨655, 659, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_55 :
    m8b_18aa_odBoxOk 3
      ⟨659, 663, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_56 :
    m8b_18aa_odBoxOk 3
      ⟨663, 667, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_57 :
    m8b_18aa_odBoxOk 3
      ⟨667, 671, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_58 :
    m8b_18aa_odBoxOk 3
      ⟨671, 675, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_59 :
    m8b_18aa_odBoxOk 3
      ⟨675, 679, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_60 :
    m8b_18aa_odBoxOk 3
      ⟨679, 683, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_61 :
    m8b_18aa_odBoxOk 3
      ⟨683, 691, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_62 :
    m8b_18aa_odBoxOk 3
      ⟨691, 699, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_63 :
    m8b_18aa_odBoxOk 3
      ⟨699, 707, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_64 :
    m8b_18aa_odBoxOk 3
      ⟨707, 715, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_65 :
    m8b_18aa_odBoxOk 3
      ⟨715, 723, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_66 :
    m8b_18aa_odBoxOk 3
      ⟨1446, 1459, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od3_g0_67 :
    m8b_18aa_odBoxOk 3
      ⟨1459, 1472, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private def m8b_18aa_od3_g0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 12, 1, true⟩, ⟨129, 130, 32, 44, 12, 1, true⟩,
   ⟨130, 131, 32, 44, 12, 1, true⟩, ⟨131, 132, 32, 44, 12, 1, true⟩,
   ⟨132, 133, 32, 44, 12, 1, true⟩, ⟨133, 134, 32, 44, 13, 1, true⟩,
   ⟨134, 135, 32, 44, 13, 1, true⟩, ⟨135, 136, 32, 44, 14, 1, true⟩,
   ⟨136, 137, 32, 44, 15, 1, true⟩, ⟨274, 275, 64, 44, 13, 1, true⟩,
   ⟨275, 276, 64, 44, 13, 1, true⟩, ⟨276, 277, 64, 44, 13, 1, true⟩,
   ⟨277, 278, 64, 44, 13, 1, true⟩, ⟨278, 279, 64, 44, 14, 1, true⟩,
   ⟨279, 280, 64, 44, 14, 1, true⟩, ⟨280, 281, 64, 44, 14, 1, true⟩,
   ⟨281, 282, 64, 44, 14, 1, true⟩, ⟨282, 283, 64, 44, 14, 1, true⟩,
   ⟨283, 284, 64, 44, 15, 1, true⟩, ⟨284, 285, 64, 44, 15, 1, true⟩,
   ⟨285, 286, 64, 44, 15, 1, true⟩, ⟨286, 287, 64, 44, 15, 1, true⟩,
   ⟨287, 288, 64, 44, 14, 1, true⟩, ⟨576, 577, 128, 44, 14, 1, false⟩,
   ⟨577, 578, 128, 44, 13, 1, false⟩, ⟨578, 579, 128, 44, 13, 1, false⟩,
   ⟨579, 580, 128, 44, 13, 1, false⟩, ⟨580, 581, 128, 44, 13, 1, false⟩,
   ⟨581, 583, 128, 44, 16, 1, false⟩, ⟨583, 585, 128, 44, 14, 1, false⟩,
   ⟨585, 587, 128, 44, 14, 1, false⟩, ⟨587, 589, 128, 44, 14, 1, false⟩,
   ⟨589, 591, 128, 44, 13, 1, false⟩, ⟨591, 593, 128, 44, 13, 1, false⟩,
   ⟨593, 595, 128, 44, 13, 1, false⟩, ⟨595, 597, 128, 44, 12, 1, false⟩,
   ⟨597, 599, 128, 44, 12, 1, false⟩, ⟨599, 601, 128, 44, 12, 1, false⟩,
   ⟨601, 603, 128, 44, 12, 1, false⟩, ⟨603, 605, 128, 44, 12, 1, false⟩,
   ⟨605, 607, 128, 44, 12, 1, false⟩, ⟨607, 609, 128, 44, 12, 1, false⟩,
   ⟨609, 611, 128, 44, 12, 1, false⟩, ⟨611, 615, 128, 44, 14, 1, false⟩,
   ⟨615, 619, 128, 44, 13, 1, false⟩, ⟨619, 623, 128, 44, 12, 1, false⟩,
   ⟨623, 627, 128, 44, 12, 1, false⟩, ⟨627, 631, 128, 44, 12, 1, false⟩,
   ⟨631, 635, 128, 44, 12, 1, false⟩, ⟨635, 639, 128, 44, 12, 1, false⟩,
   ⟨639, 643, 128, 44, 12, 1, false⟩, ⟨643, 647, 128, 43, 11, 1, false⟩,
   ⟨647, 651, 128, 43, 11, 1, false⟩, ⟨651, 655, 128, 43, 11, 1, false⟩,
   ⟨655, 659, 128, 43, 11, 1, false⟩, ⟨659, 663, 128, 43, 11, 1, false⟩,
   ⟨663, 667, 128, 43, 10, 1, false⟩, ⟨667, 671, 128, 43, 10, 1, false⟩,
   ⟨671, 675, 128, 43, 10, 1, false⟩, ⟨675, 679, 128, 43, 10, 1, false⟩,
   ⟨679, 683, 128, 43, 10, 1, false⟩, ⟨683, 691, 128, 43, 13, 1, false⟩,
   ⟨691, 699, 128, 43, 12, 1, false⟩, ⟨699, 707, 128, 43, 11, 1, false⟩,
   ⟨707, 715, 128, 43, 11, 1, false⟩, ⟨715, 723, 128, 43, 10, 1, false⟩,
   ⟨1446, 1459, 256, 43, 10, 1, false⟩, ⟨1459, 1472, 256, 43, 10, 1, false⟩]
private theorem m8b_18aa_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_18aa_pPos m8b_18aa_pNeg m8b_18aa_pPosCol m8b_18aa_pNegCol
      2064 2068 5160 5165 4000 3 48 1 1472 256 128 32 m8b_18aa_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od3_g0_67 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_18aa_od3_g0 :
    OnRect 2064 2068 5160 5165 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_18aa_alpha 48 1 3
        128 32 1472 256) :=
  m8b_18aa_gOddSeg 3 128 32 (by decide) 1472 256 (by decide)
    m8b_18aa_od3_g0_boxes rfl m8b_18aa_od3_g0_ok

private theorem m8b_18aa_od4_g0_0 :
    m8b_18aa_odBoxOk 4
      ⟨5873, 5914, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od4_g0_1 :
    m8b_18aa_odBoxOk 4
      ⟨5914, 5955, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od4_g0_2 :
    m8b_18aa_odBoxOk 4
      ⟨5955, 5996, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od4_g0_3 :
    m8b_18aa_odBoxOk 4
      ⟨5996, 6037, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od4_g0_4 :
    m8b_18aa_odBoxOk 4
      ⟨12074, 12115, 2048, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od4_g0_5 :
    m8b_18aa_odBoxOk 4
      ⟨12115, 12156, 2048, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od4_g0_6 :
    m8b_18aa_odBoxOk 4
      ⟨12156, 12197, 2048, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od4_g0_7 :
    m8b_18aa_odBoxOk 4
      ⟨12197, 12238, 2048, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od4_g0_8 :
    m8b_18aa_odBoxOk 4
      ⟨12238, 12279, 2048, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od4_g0_9 :
    m8b_18aa_odBoxOk 4
      ⟨12279, 12320, 2048, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od4_g0_10 :
    m8b_18aa_odBoxOk 4
      ⟨12320, 12361, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od4_g0_11 :
    m8b_18aa_odBoxOk 4
      ⟨12361, 12402, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od4_g0_12 :
    m8b_18aa_odBoxOk 4
      ⟨12402, 12443, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od4_g0_13 :
    m8b_18aa_odBoxOk 4
      ⟨12443, 12484, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od4_g0_14 :
    m8b_18aa_odBoxOk 4
      ⟨12484, 12525, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od4_g0_15 :
    m8b_18aa_odBoxOk 4
      ⟨12525, 12566, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od4_g0_16 :
    m8b_18aa_odBoxOk 4
      ⟨12566, 12607, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od4_g0_17 :
    m8b_18aa_odBoxOk 4
      ⟨12607, 12648, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od4_g0_18 :
    m8b_18aa_odBoxOk 4
      ⟨12648, 12689, 2048, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od4_g0_19 :
    m8b_18aa_odBoxOk 4
      ⟨12689, 12730, 2048, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od4_g0_20 :
    m8b_18aa_odBoxOk 4
      ⟨12730, 12771, 2048, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od4_g0_21 :
    m8b_18aa_odBoxOk 4
      ⟨12771, 12812, 2048, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od4_g0_22 :
    m8b_18aa_odBoxOk 4
      ⟨6406, 6447, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od4_g0_23 :
    m8b_18aa_odBoxOk 4
      ⟨6447, 6488, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od4_g0_24 :
    m8b_18aa_odBoxOk 4
      ⟨6488, 6529, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private def m8b_18aa_od4_g0_boxes : List OddFastBox :=
  [⟨5873, 5914, 1024, 43, 10, 1, false⟩, ⟨5914, 5955, 1024, 43, 11, 1, false⟩,
   ⟨5955, 5996, 1024, 43, 11, 1, false⟩, ⟨5996, 6037, 1024, 43, 13, 1, false⟩,
   ⟨12074, 12115, 2048, 43, 10, 1, false⟩, ⟨12115, 12156, 2048, 43, 10, 1, false⟩,
   ⟨12156, 12197, 2048, 43, 11, 1, false⟩, ⟨12197, 12238, 2048, 43, 11, 1, false⟩,
   ⟨12238, 12279, 2048, 43, 11, 1, false⟩, ⟨12279, 12320, 2048, 43, 11, 1, false⟩,
   ⟨12320, 12361, 2048, 42, 11, 1, false⟩, ⟨12361, 12402, 2048, 42, 11, 1, false⟩,
   ⟨12402, 12443, 2048, 42, 11, 1, false⟩, ⟨12443, 12484, 2048, 42, 11, 1, false⟩,
   ⟨12484, 12525, 2048, 42, 11, 1, false⟩, ⟨12525, 12566, 2048, 42, 11, 1, false⟩,
   ⟨12566, 12607, 2048, 42, 11, 1, false⟩, ⟨12607, 12648, 2048, 42, 11, 1, false⟩,
   ⟨12648, 12689, 2048, 42, 10, 1, false⟩, ⟨12689, 12730, 2048, 42, 10, 1, false⟩,
   ⟨12730, 12771, 2048, 42, 10, 1, false⟩, ⟨12771, 12812, 2048, 42, 9, 1, false⟩,
   ⟨6406, 6447, 1024, 42, 11, 1, false⟩, ⟨6447, 6488, 1024, 42, 11, 1, false⟩,
   ⟨6488, 6529, 1024, 42, 10, 1, false⟩]
private theorem m8b_18aa_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_18aa_pPos m8b_18aa_pNeg m8b_18aa_pPosCol m8b_18aa_pNegCol
      2064 2068 5160 5165 4000 4 48 1 6529 1024 5873 1024 m8b_18aa_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od4_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od4_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od4_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od4_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od4_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od4_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od4_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od4_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od4_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od4_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od4_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od4_g0_24 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_18aa_od4_g0 :
    OnRect 2064 2068 5160 5165 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_18aa_alpha 48 1 4
        5873 1024 6529 1024) :=
  m8b_18aa_gOddSeg 4 5873 1024 (by decide) 6529 1024 (by decide)
    m8b_18aa_od4_g0_boxes rfl m8b_18aa_od4_g0_ok

private theorem m8b_18aa_od5_g0_0 :
    m8b_18aa_odBoxOk 5
      ⟨6397, 6429, 1024, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_1 :
    m8b_18aa_odBoxOk 5
      ⟨6429, 6461, 1024, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_2 :
    m8b_18aa_odBoxOk 5
      ⟨6461, 6493, 1024, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_3 :
    m8b_18aa_odBoxOk 5
      ⟨6493, 6525, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_4 :
    m8b_18aa_odBoxOk 5
      ⟨6525, 6557, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_5 :
    m8b_18aa_odBoxOk 5
      ⟨6557, 6589, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_6 :
    m8b_18aa_odBoxOk 5
      ⟨6589, 6621, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_7 :
    m8b_18aa_odBoxOk 5
      ⟨6621, 6653, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_8 :
    m8b_18aa_odBoxOk 5
      ⟨6653, 6685, 1024, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_9 :
    m8b_18aa_odBoxOk 5
      ⟨6685, 6701, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_10 :
    m8b_18aa_odBoxOk 5
      ⟨6701, 6717, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_11 :
    m8b_18aa_odBoxOk 5
      ⟨6717, 6733, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_12 :
    m8b_18aa_odBoxOk 5
      ⟨6733, 6749, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_13 :
    m8b_18aa_odBoxOk 5
      ⟨6749, 6765, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_14 :
    m8b_18aa_odBoxOk 5
      ⟨6765, 6781, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_15 :
    m8b_18aa_odBoxOk 5
      ⟨6781, 6797, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_16 :
    m8b_18aa_odBoxOk 5
      ⟨6797, 6813, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_17 :
    m8b_18aa_odBoxOk 5
      ⟨6813, 6829, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_18 :
    m8b_18aa_odBoxOk 5
      ⟨6829, 6845, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_19 :
    m8b_18aa_odBoxOk 5
      ⟨6845, 6861, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_20 :
    m8b_18aa_odBoxOk 5
      ⟨6861, 6877, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_21 :
    m8b_18aa_odBoxOk 5
      ⟨6877, 6893, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_22 :
    m8b_18aa_odBoxOk 5
      ⟨6893, 6909, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_23 :
    m8b_18aa_odBoxOk 5
      ⟨6909, 6925, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_24 :
    m8b_18aa_odBoxOk 5
      ⟨6925, 6941, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_25 :
    m8b_18aa_odBoxOk 5
      ⟨6941, 6973, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_26 :
    m8b_18aa_odBoxOk 5
      ⟨6973, 7005, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_27 :
    m8b_18aa_odBoxOk 5
      ⟨7005, 7037, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_28 :
    m8b_18aa_odBoxOk 5
      ⟨7037, 7069, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_29 :
    m8b_18aa_odBoxOk 5
      ⟨7069, 7101, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_30 :
    m8b_18aa_odBoxOk 5
      ⟨7101, 7133, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_31 :
    m8b_18aa_odBoxOk 5
      ⟨7133, 7165, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_32 :
    m8b_18aa_odBoxOk 5
      ⟨7165, 7197, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_33 :
    m8b_18aa_odBoxOk 5
      ⟨7197, 7229, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_34 :
    m8b_18aa_odBoxOk 5
      ⟨7229, 7261, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_35 :
    m8b_18aa_odBoxOk 5
      ⟨7261, 7293, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_36 :
    m8b_18aa_odBoxOk 5
      ⟨7293, 7325, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_37 :
    m8b_18aa_odBoxOk 5
      ⟨7325, 7357, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_38 :
    m8b_18aa_odBoxOk 5
      ⟨7357, 7389, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_39 :
    m8b_18aa_odBoxOk 5
      ⟨7389, 7421, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_40 :
    m8b_18aa_odBoxOk 5
      ⟨7421, 7453, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_41 :
    m8b_18aa_odBoxOk 5
      ⟨7453, 7485, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_42 :
    m8b_18aa_odBoxOk 5
      ⟨7485, 7517, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_43 :
    m8b_18aa_odBoxOk 5
      ⟨7517, 7549, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od5_g0_44 :
    m8b_18aa_odBoxOk 5
      ⟨7549, 7597, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private def m8b_18aa_od5_g0_boxes : List OddFastBox :=
  [⟨6397, 6429, 1024, 42, 10, 1, true⟩, ⟨6429, 6461, 1024, 42, 10, 1, true⟩,
   ⟨6461, 6493, 1024, 42, 10, 1, true⟩, ⟨6493, 6525, 1024, 42, 11, 1, true⟩,
   ⟨6525, 6557, 1024, 42, 11, 1, true⟩, ⟨6557, 6589, 1024, 42, 11, 1, true⟩,
   ⟨6589, 6621, 1024, 42, 12, 1, true⟩, ⟨6621, 6653, 1024, 42, 12, 1, true⟩,
   ⟨6653, 6685, 1024, 42, 13, 1, true⟩, ⟨6685, 6701, 1024, 42, 11, 1, false⟩,
   ⟨6701, 6717, 1024, 42, 11, 1, false⟩, ⟨6717, 6733, 1024, 42, 11, 1, false⟩,
   ⟨6733, 6749, 1024, 42, 11, 1, false⟩, ⟨6749, 6765, 1024, 42, 11, 1, false⟩,
   ⟨6765, 6781, 1024, 42, 11, 1, false⟩, ⟨6781, 6797, 1024, 42, 11, 1, false⟩,
   ⟨6797, 6813, 1024, 42, 11, 1, false⟩, ⟨6813, 6829, 1024, 42, 11, 1, false⟩,
   ⟨6829, 6845, 1024, 42, 11, 1, false⟩, ⟨6845, 6861, 1024, 42, 11, 1, false⟩,
   ⟨6861, 6877, 1024, 42, 11, 1, false⟩, ⟨6877, 6893, 1024, 42, 11, 1, false⟩,
   ⟨6893, 6909, 1024, 42, 11, 1, false⟩, ⟨6909, 6925, 1024, 42, 11, 1, false⟩,
   ⟨6925, 6941, 1024, 42, 11, 1, false⟩, ⟨6941, 6973, 1024, 42, 14, 1, false⟩,
   ⟨6973, 7005, 1024, 42, 13, 1, false⟩, ⟨7005, 7037, 1024, 42, 12, 1, false⟩,
   ⟨7037, 7069, 1024, 42, 12, 1, false⟩, ⟨7069, 7101, 1024, 42, 11, 1, false⟩,
   ⟨7101, 7133, 1024, 42, 11, 1, false⟩, ⟨7133, 7165, 1024, 42, 11, 1, false⟩,
   ⟨7165, 7197, 1024, 42, 11, 1, false⟩, ⟨7197, 7229, 1024, 41, 10, 1, false⟩,
   ⟨7229, 7261, 1024, 41, 10, 1, false⟩, ⟨7261, 7293, 1024, 41, 10, 1, false⟩,
   ⟨7293, 7325, 1024, 41, 10, 1, false⟩, ⟨7325, 7357, 1024, 41, 10, 1, false⟩,
   ⟨7357, 7389, 1024, 41, 10, 1, false⟩, ⟨7389, 7421, 1024, 41, 10, 1, false⟩,
   ⟨7421, 7453, 1024, 41, 10, 1, false⟩, ⟨7453, 7485, 1024, 41, 10, 1, false⟩,
   ⟨7485, 7517, 1024, 41, 9, 1, false⟩, ⟨7517, 7549, 1024, 41, 9, 1, false⟩,
   ⟨7549, 7597, 1024, 41, 10, 1, false⟩]
private theorem m8b_18aa_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_18aa_pPos m8b_18aa_pNeg m8b_18aa_pPosCol m8b_18aa_pNegCol
      2064 2068 5160 5165 4000 5 48 1 7597 1024 6397 1024 m8b_18aa_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od5_g0_44 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_18aa_od5_g0 :
    OnRect 2064 2068 5160 5165 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_18aa_alpha 48 1 5
        6397 1024 7597 1024) :=
  m8b_18aa_gOddSeg 5 6397 1024 (by decide) 7597 1024 (by decide)
    m8b_18aa_od5_g0_boxes rfl m8b_18aa_od5_g0_ok

private theorem m8b_18aa_od7_g0_0 :
    m8b_18aa_odBoxOk 7
      ⟨8609, 8643, 1024, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od7_g0_1 :
    m8b_18aa_odBoxOk 7
      ⟨8643, 8677, 1024, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od7_g0_2 :
    m8b_18aa_odBoxOk 7
      ⟨8677, 8694, 1024, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od7_g0_3 :
    m8b_18aa_odBoxOk 7
      ⟨8694, 8711, 1024, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od7_g0_4 :
    m8b_18aa_odBoxOk 7
      ⟨8711, 8728, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od7_g0_5 :
    m8b_18aa_odBoxOk 7
      ⟨8728, 8745, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od7_g0_6 :
    m8b_18aa_odBoxOk 7
      ⟨8745, 8762, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od7_g0_7 :
    m8b_18aa_odBoxOk 7
      ⟨8762, 8779, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od7_g0_8 :
    m8b_18aa_odBoxOk 7
      ⟨8779, 8796, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od7_g0_9 :
    m8b_18aa_odBoxOk 7
      ⟨4398, 4415, 512, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od7_g0_10 :
    m8b_18aa_odBoxOk 7
      ⟨17660, 17711, 2048, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_18aa_od7_g0_11 :
    m8b_18aa_odBoxOk 7
      ⟨17711, 17762, 2048, 40, 10, 1, false⟩ = true := by
  decide +kernel
private def m8b_18aa_od7_g0_boxes : List OddFastBox :=
  [⟨8609, 8643, 1024, 40, 11, 1, true⟩, ⟨8643, 8677, 1024, 40, 12, 1, true⟩,
   ⟨8677, 8694, 1024, 40, 10, 1, true⟩, ⟨8694, 8711, 1024, 40, 10, 1, true⟩,
   ⟨8711, 8728, 1024, 40, 10, 1, false⟩, ⟨8728, 8745, 1024, 40, 10, 1, false⟩,
   ⟨8745, 8762, 1024, 40, 10, 1, false⟩, ⟨8762, 8779, 1024, 40, 10, 1, false⟩,
   ⟨8779, 8796, 1024, 40, 10, 1, false⟩, ⟨4398, 4415, 512, 40, 13, 1, false⟩,
   ⟨17660, 17711, 2048, 40, 10, 1, false⟩, ⟨17711, 17762, 2048, 40, 10, 1, false⟩]
private theorem m8b_18aa_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_18aa_pPos m8b_18aa_pNeg m8b_18aa_pPosCol m8b_18aa_pNegCol
      2064 2068 5160 5165 4000 7 48 1 17762 2048 8609 1024 m8b_18aa_od7_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od7_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od7_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od7_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od7_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od7_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od7_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od7_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od7_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od7_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od7_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od7_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_18aa_od7_g0_11 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_18aa_od7_g0 :
    OnRect 2064 2068 5160 5165 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_18aa_alpha 48 1 7
        8609 1024 17762 2048) :=
  m8b_18aa_gOddSeg 7 8609 1024 (by decide) 17762 2048 (by decide)
    m8b_18aa_od7_g0_boxes rfl m8b_18aa_od7_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
