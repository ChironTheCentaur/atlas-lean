/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A13bCore

/-!
# Tile-level gap boxes for `m8a_13b` (windows the parent `pcp064` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m8a_13b_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m8a_13b_m11 m8a_13b_m12 m8a_13b_m22
      m8a_13b_m11Col m8a_13b_m12Col m8a_13b_m22Col
      m8a_13b_hsI m8a_13b_hσI m8a_13b_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1030 1032 2535 2540 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8a_13b_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m8a_13b_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m8a_13b_m11 m8a_13b_m12 m8a_13b_m22
    m8a_13b_m11Col m8a_13b_m12Col m8a_13b_m22Col
    (by decide) (by decide) (by decide) m8a_13b_mat_ok
    m8a_13b_m11Col_ok m8a_13b_m12Col_ok m8a_13b_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m8a_13b_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m8a_13b_pPos m8a_13b_pNeg
      m8a_13b_pPosCol m8a_13b_pNegCol
      1030 1032 2535 2540 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1030 1032 2535 2540 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_13b_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m8a_13b_δ0I.Mem s35_scale
      (((2535 + 2540 - (1030 + 1032) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m8a_13b_hδI.Mem s35_scale
      (((2540 - 2535 + (1032 - 1030) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m8a_13b_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m8a_13b_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m8a_13b_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m8a_13b_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m8a_13b_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m8a_13b_psi_ok
    m8a_13b_pPosCol_ok m8a_13b_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m8a_13b_od0_g0_0 :
    m8a_13b_odBoxOk 0
      ⟨96, 97, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od0_g0_1 :
    m8a_13b_odBoxOk 0
      ⟨97, 98, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private def m8a_13b_od0_g0_boxes : List OddFastBox :=
  [⟨96, 97, 32, 45, 13, 1, false⟩, ⟨97, 98, 32, 45, 10, 1, false⟩]
private theorem m8a_13b_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_13b_pPos m8a_13b_pNeg m8a_13b_pPosCol m8a_13b_pNegCol
      1030 1032 2535 2540 2000 0 48 1 98 32 96 32 m8a_13b_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od0_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_13b_od0_g0 :
    OnRect 1030 1032 2535 2540 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_13b_alpha 48 1 0
        96 32 98 32) :=
  m8a_13b_gOddSeg 0 96 32 (by decide) 98 32 (by decide)
    m8a_13b_od0_g0_boxes rfl m8a_13b_od0_g0_ok

private theorem m8a_13b_od1_g0_0 :
    m8a_13b_odBoxOk 1
      ⟨256, 259, 128, 46, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_g0_1 :
    m8a_13b_odBoxOk 1
      ⟨259, 262, 128, 46, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_g0_2 :
    m8a_13b_odBoxOk 1
      ⟨262, 265, 128, 46, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_g0_3 :
    m8a_13b_odBoxOk 1
      ⟨265, 268, 128, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_g0_4 :
    m8a_13b_odBoxOk 1
      ⟨134, 137, 64, 46, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_g0_5 :
    m8a_13b_odBoxOk 1
      ⟨137, 140, 64, 46, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_g0_6 :
    m8a_13b_odBoxOk 1
      ⟨140, 143, 64, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_g0_7 :
    m8a_13b_odBoxOk 1
      ⟨143, 146, 64, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_g0_8 :
    m8a_13b_odBoxOk 1
      ⟨146, 149, 64, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_g0_9 :
    m8a_13b_odBoxOk 1
      ⟨149, 152, 64, 46, 11, 1, true⟩ = true := by
  decide +kernel
private def m8a_13b_od1_g0_boxes : List OddFastBox :=
  [⟨256, 259, 128, 46, 14, 4, true⟩, ⟨259, 262, 128, 46, 15, 1, true⟩,
   ⟨262, 265, 128, 46, 14, 1, true⟩, ⟨265, 268, 128, 46, 13, 1, true⟩,
   ⟨134, 137, 64, 46, 14, 4, true⟩, ⟨137, 140, 64, 46, 17, 1, true⟩,
   ⟨140, 143, 64, 46, 13, 1, true⟩, ⟨143, 146, 64, 46, 12, 1, true⟩,
   ⟨146, 149, 64, 46, 12, 1, true⟩, ⟨149, 152, 64, 46, 11, 1, true⟩]
private theorem m8a_13b_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_13b_pPos m8a_13b_pNeg m8a_13b_pPosCol m8a_13b_pNegCol
      1030 1032 2535 2540 2000 1 48 1 152 64 256 128 m8a_13b_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od1_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od1_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od1_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od1_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od1_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od1_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od1_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od1_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od1_g0_9 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_13b_od1_g0 :
    OnRect 1030 1032 2535 2540 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_13b_alpha 48 1 1
        256 128 152 64) :=
  m8a_13b_gOddSeg 1 256 128 (by decide) 152 64 (by decide)
    m8a_13b_od1_g0_boxes rfl m8a_13b_od1_g0_ok

private theorem m8a_13b_od2_g0_0 :
    m8a_13b_odBoxOk 2
      ⟨3255, 3319, 1024, 45, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_1 :
    m8a_13b_odBoxOk 2
      ⟨3319, 3351, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_2 :
    m8a_13b_odBoxOk 2
      ⟨3351, 3383, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_3 :
    m8a_13b_odBoxOk 2
      ⟨3383, 3415, 1024, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_4 :
    m8a_13b_odBoxOk 2
      ⟨3415, 3447, 1024, 45, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_5 :
    m8a_13b_odBoxOk 2
      ⟨3447, 3479, 1024, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_6 :
    m8a_13b_odBoxOk 2
      ⟨3479, 3511, 1024, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_7 :
    m8a_13b_odBoxOk 2
      ⟨3511, 3543, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_8 :
    m8a_13b_odBoxOk 2
      ⟨3543, 3575, 1024, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_9 :
    m8a_13b_odBoxOk 2
      ⟨3575, 3607, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_10 :
    m8a_13b_odBoxOk 2
      ⟨3607, 3623, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_11 :
    m8a_13b_odBoxOk 2
      ⟨3623, 3655, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_12 :
    m8a_13b_odBoxOk 2
      ⟨3655, 3687, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_13 :
    m8a_13b_odBoxOk 2
      ⟨3687, 3719, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_14 :
    m8a_13b_odBoxOk 2
      ⟨3719, 3751, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_15 :
    m8a_13b_odBoxOk 2
      ⟨3751, 3783, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_16 :
    m8a_13b_odBoxOk 2
      ⟨3783, 3815, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_17 :
    m8a_13b_odBoxOk 2
      ⟨3815, 3847, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_18 :
    m8a_13b_odBoxOk 2
      ⟨3847, 3879, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_19 :
    m8a_13b_odBoxOk 2
      ⟨3879, 3911, 1024, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_20 :
    m8a_13b_odBoxOk 2
      ⟨3911, 3943, 1024, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_21 :
    m8a_13b_odBoxOk 2
      ⟨3943, 4007, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_22 :
    m8a_13b_odBoxOk 2
      ⟨4007, 4071, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_23 :
    m8a_13b_odBoxOk 2
      ⟨4071, 4135, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_24 :
    m8a_13b_odBoxOk 2
      ⟨4135, 4199, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_25 :
    m8a_13b_odBoxOk 2
      ⟨4199, 4263, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_26 :
    m8a_13b_odBoxOk 2
      ⟨4263, 4327, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_27 :
    m8a_13b_odBoxOk 2
      ⟨4327, 4391, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_28 :
    m8a_13b_odBoxOk 2
      ⟨4391, 4455, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_29 :
    m8a_13b_odBoxOk 2
      ⟨4455, 4519, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_30 :
    m8a_13b_odBoxOk 2
      ⟨4519, 4583, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_31 :
    m8a_13b_odBoxOk 2
      ⟨4583, 4647, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_32 :
    m8a_13b_odBoxOk 2
      ⟨4647, 4679, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_33 :
    m8a_13b_odBoxOk 2
      ⟨4679, 4711, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_34 :
    m8a_13b_odBoxOk 2
      ⟨4711, 4743, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_35 :
    m8a_13b_odBoxOk 2
      ⟨4743, 4775, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_36 :
    m8a_13b_odBoxOk 2
      ⟨4775, 4807, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_37 :
    m8a_13b_odBoxOk 2
      ⟨4807, 4839, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_38 :
    m8a_13b_odBoxOk 2
      ⟨4839, 4871, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_39 :
    m8a_13b_odBoxOk 2
      ⟨4871, 4903, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_40 :
    m8a_13b_odBoxOk 2
      ⟨4903, 4935, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_41 :
    m8a_13b_odBoxOk 2
      ⟨4935, 4967, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_42 :
    m8a_13b_odBoxOk 2
      ⟨4967, 4999, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_43 :
    m8a_13b_odBoxOk 2
      ⟨4999, 5031, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_44 :
    m8a_13b_odBoxOk 2
      ⟨5031, 5063, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_45 :
    m8a_13b_odBoxOk 2
      ⟨5063, 5095, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_46 :
    m8a_13b_odBoxOk 2
      ⟨5095, 5127, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_47 :
    m8a_13b_odBoxOk 2
      ⟨5127, 5159, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_48 :
    m8a_13b_odBoxOk 2
      ⟨5159, 5191, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_49 :
    m8a_13b_odBoxOk 2
      ⟨5191, 5223, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_50 :
    m8a_13b_odBoxOk 2
      ⟨5223, 5287, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od2_g0_51 :
    m8a_13b_odBoxOk 2
      ⟨5287, 5335, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private def m8a_13b_od2_g0_boxes : List OddFastBox :=
  [⟨3255, 3319, 1024, 45, 14, 4, true⟩, ⟨3319, 3351, 1024, 45, 12, 1, true⟩,
   ⟨3351, 3383, 1024, 45, 13, 1, true⟩, ⟨3383, 3415, 1024, 45, 14, 1, true⟩,
   ⟨3415, 3447, 1024, 45, 14, 4, true⟩, ⟨3447, 3479, 1024, 45, 15, 4, true⟩,
   ⟨3479, 3511, 1024, 45, 15, 4, true⟩, ⟨3511, 3543, 1024, 45, 15, 1, true⟩,
   ⟨3543, 3575, 1024, 45, 14, 1, true⟩, ⟨3575, 3607, 1024, 45, 13, 1, true⟩,
   ⟨3607, 3623, 1024, 45, 12, 1, false⟩, ⟨3623, 3655, 1024, 45, 14, 1, false⟩,
   ⟨3655, 3687, 1024, 45, 13, 1, false⟩, ⟨3687, 3719, 1024, 45, 12, 1, false⟩,
   ⟨3719, 3751, 1024, 45, 11, 1, false⟩, ⟨3751, 3783, 1024, 45, 11, 1, false⟩,
   ⟨3783, 3815, 1024, 45, 11, 1, false⟩, ⟨3815, 3847, 1024, 45, 11, 1, false⟩,
   ⟨3847, 3879, 1024, 45, 11, 1, false⟩, ⟨3879, 3911, 1024, 45, 10, 1, false⟩,
   ⟨3911, 3943, 1024, 45, 10, 1, false⟩, ⟨3943, 4007, 1024, 45, 12, 1, false⟩,
   ⟨4007, 4071, 1024, 45, 12, 1, false⟩, ⟨4071, 4135, 1024, 45, 11, 1, false⟩,
   ⟨4135, 4199, 1024, 44, 11, 1, false⟩, ⟨4199, 4263, 1024, 44, 11, 1, false⟩,
   ⟨4263, 4327, 1024, 44, 11, 1, false⟩, ⟨4327, 4391, 1024, 44, 11, 1, false⟩,
   ⟨4391, 4455, 1024, 44, 11, 1, false⟩, ⟨4455, 4519, 1024, 44, 11, 1, false⟩,
   ⟨4519, 4583, 1024, 44, 12, 1, false⟩, ⟨4583, 4647, 1024, 44, 13, 1, false⟩,
   ⟨4647, 4679, 1024, 44, 11, 1, false⟩, ⟨4679, 4711, 1024, 44, 11, 1, false⟩,
   ⟨4711, 4743, 1024, 44, 11, 1, false⟩, ⟨4743, 4775, 1024, 44, 11, 1, false⟩,
   ⟨4775, 4807, 1024, 44, 11, 1, false⟩, ⟨4807, 4839, 1024, 44, 11, 1, false⟩,
   ⟨4839, 4871, 1024, 44, 12, 1, false⟩, ⟨4871, 4903, 1024, 44, 12, 1, false⟩,
   ⟨4903, 4935, 1024, 44, 12, 1, false⟩, ⟨4935, 4967, 1024, 44, 12, 1, false⟩,
   ⟨4967, 4999, 1024, 44, 12, 1, false⟩, ⟨4999, 5031, 1024, 44, 12, 1, false⟩,
   ⟨5031, 5063, 1024, 44, 12, 1, false⟩, ⟨5063, 5095, 1024, 44, 12, 1, false⟩,
   ⟨5095, 5127, 1024, 44, 11, 1, false⟩, ⟨5127, 5159, 1024, 43, 11, 1, false⟩,
   ⟨5159, 5191, 1024, 43, 11, 1, false⟩, ⟨5191, 5223, 1024, 43, 11, 1, false⟩,
   ⟨5223, 5287, 1024, 43, 13, 1, false⟩, ⟨5287, 5335, 1024, 43, 11, 1, false⟩]
private theorem m8a_13b_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_13b_pPos m8a_13b_pNeg m8a_13b_pPosCol m8a_13b_pNegCol
      1030 1032 2535 2540 2000 2 48 1 5335 1024 3255 1024 m8a_13b_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od2_g0_51 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_13b_od2_g0 :
    OnRect 1030 1032 2535 2540 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_13b_alpha 48 1 2
        3255 1024 5335 1024) :=
  m8a_13b_gOddSeg 2 3255 1024 (by decide) 5335 1024 (by decide)
    m8a_13b_od2_g0_boxes rfl m8a_13b_od2_g0_ok

private theorem m8a_13b_od3_g0_0 :
    m8a_13b_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od3_g0_1 :
    m8a_13b_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od3_g0_2 :
    m8a_13b_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od3_g0_3 :
    m8a_13b_odBoxOk 3
      ⟨131, 133, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od3_g0_4 :
    m8a_13b_odBoxOk 3
      ⟨133, 135, 32, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od3_g0_5 :
    m8a_13b_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od3_g0_6 :
    m8a_13b_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od3_g0_7 :
    m8a_13b_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od3_g0_8 :
    m8a_13b_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od3_g0_9 :
    m8a_13b_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od3_g0_10 :
    m8a_13b_odBoxOk 3
      ⟨140, 141, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od3_g0_11 :
    m8a_13b_odBoxOk 3
      ⟨141, 142, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od3_g0_12 :
    m8a_13b_odBoxOk 3
      ⟨142, 143, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od3_g0_13 :
    m8a_13b_odBoxOk 3
      ⟨143, 144, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od3_g0_14 :
    m8a_13b_odBoxOk 3
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od3_g0_15 :
    m8a_13b_odBoxOk 3
      ⟨289, 290, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od3_g0_16 :
    m8a_13b_odBoxOk 3
      ⟨290, 291, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od3_g0_17 :
    m8a_13b_odBoxOk 3
      ⟨291, 292, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od3_g0_18 :
    m8a_13b_odBoxOk 3
      ⟨292, 293, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od3_g0_19 :
    m8a_13b_odBoxOk 3
      ⟨293, 294, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od3_g0_20 :
    m8a_13b_odBoxOk 3
      ⟨294, 295, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od3_g0_21 :
    m8a_13b_odBoxOk 3
      ⟨295, 296, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od3_g0_22 :
    m8a_13b_odBoxOk 3
      ⟨296, 297, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od3_g0_23 :
    m8a_13b_odBoxOk 3
      ⟨297, 298, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od3_g0_24 :
    m8a_13b_odBoxOk 3
      ⟨298, 299, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od3_g0_25 :
    m8a_13b_odBoxOk 3
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od3_g0_26 :
    m8a_13b_odBoxOk 3
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od3_g0_27 :
    m8a_13b_odBoxOk 3
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od3_g0_28 :
    m8a_13b_odBoxOk 3
      ⟨151, 152, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od3_g0_29 :
    m8a_13b_odBoxOk 3
      ⟨152, 153, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od3_g0_30 :
    m8a_13b_odBoxOk 3
      ⟨153, 154, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od3_g0_31 :
    m8a_13b_odBoxOk 3
      ⟨154, 155, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od3_g0_32 :
    m8a_13b_odBoxOk 3
      ⟨155, 156, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od3_g0_33 :
    m8a_13b_odBoxOk 3
      ⟨156, 157, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od3_g0_34 :
    m8a_13b_odBoxOk 3
      ⟨157, 158, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od3_g0_35 :
    m8a_13b_odBoxOk 3
      ⟨316, 319, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def m8a_13b_od3_g0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 14, 1, true⟩, ⟨129, 130, 32, 44, 12, 1, true⟩,
   ⟨130, 131, 32, 44, 12, 1, true⟩, ⟨131, 133, 32, 44, 14, 4, true⟩,
   ⟨133, 135, 32, 44, 13, 4, true⟩, ⟨135, 136, 32, 44, 12, 1, true⟩,
   ⟨136, 137, 32, 44, 12, 1, true⟩, ⟨137, 138, 32, 44, 12, 1, true⟩,
   ⟨138, 139, 32, 44, 12, 1, true⟩, ⟨139, 140, 32, 44, 12, 1, true⟩,
   ⟨140, 141, 32, 44, 12, 1, true⟩, ⟨141, 142, 32, 44, 13, 1, true⟩,
   ⟨142, 143, 32, 44, 13, 1, true⟩, ⟨143, 144, 32, 44, 14, 1, true⟩,
   ⟨288, 289, 64, 44, 13, 1, false⟩, ⟨289, 290, 64, 44, 13, 1, false⟩,
   ⟨290, 291, 64, 44, 14, 1, false⟩, ⟨291, 292, 64, 44, 14, 1, false⟩,
   ⟨292, 293, 64, 44, 14, 1, false⟩, ⟨293, 294, 64, 44, 14, 1, false⟩,
   ⟨294, 295, 64, 44, 14, 1, false⟩, ⟨295, 296, 64, 44, 14, 1, false⟩,
   ⟨296, 297, 64, 44, 13, 1, false⟩, ⟨297, 298, 64, 44, 13, 1, false⟩,
   ⟨298, 299, 64, 44, 13, 1, false⟩, ⟨299, 300, 64, 44, 12, 1, false⟩,
   ⟨300, 301, 64, 44, 12, 1, false⟩, ⟨301, 302, 64, 44, 12, 1, false⟩,
   ⟨151, 152, 32, 44, 14, 1, false⟩, ⟨152, 153, 32, 44, 12, 1, false⟩,
   ⟨153, 154, 32, 44, 12, 1, false⟩, ⟨154, 155, 32, 44, 11, 1, false⟩,
   ⟨155, 156, 32, 44, 11, 1, false⟩, ⟨156, 157, 32, 44, 11, 1, false⟩,
   ⟨157, 158, 32, 44, 10, 1, false⟩, ⟨316, 319, 64, 44, 11, 1, false⟩]
private theorem m8a_13b_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_13b_pPos m8a_13b_pNeg m8a_13b_pPosCol m8a_13b_pNegCol
      1030 1032 2535 2540 2000 3 48 1 319 64 128 32 m8a_13b_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od3_g0_35 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_13b_od3_g0 :
    OnRect 1030 1032 2535 2540 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_13b_alpha 48 1 3
        128 32 319 64) :=
  m8a_13b_gOddSeg 3 128 32 (by decide) 319 64 (by decide)
    m8a_13b_od3_g0_boxes rfl m8a_13b_od3_g0_ok

private theorem m8a_13b_od4_g0_0 :
    m8a_13b_odBoxOk 4
      ⟨5823, 5875, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od4_g0_1 :
    m8a_13b_odBoxOk 4
      ⟨5875, 5901, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od4_g0_2 :
    m8a_13b_odBoxOk 4
      ⟨5901, 5927, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od4_g0_3 :
    m8a_13b_odBoxOk 4
      ⟨5927, 5953, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od4_g0_4 :
    m8a_13b_odBoxOk 4
      ⟨5953, 5979, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od4_g0_5 :
    m8a_13b_odBoxOk 4
      ⟨5979, 6005, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od4_g0_6 :
    m8a_13b_odBoxOk 4
      ⟨6005, 6031, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od4_g0_7 :
    m8a_13b_odBoxOk 4
      ⟨6031, 6057, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od4_g0_8 :
    m8a_13b_odBoxOk 4
      ⟨6057, 6083, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od4_g0_9 :
    m8a_13b_odBoxOk 4
      ⟨6083, 6109, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od4_g0_10 :
    m8a_13b_odBoxOk 4
      ⟨6109, 6135, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od4_g0_11 :
    m8a_13b_odBoxOk 4
      ⟨6135, 6161, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od4_g0_12 :
    m8a_13b_odBoxOk 4
      ⟨6161, 6213, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od4_g0_13 :
    m8a_13b_odBoxOk 4
      ⟨6213, 6239, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private def m8a_13b_od4_g0_boxes : List OddFastBox :=
  [⟨5823, 5875, 1024, 43, 13, 1, false⟩, ⟨5875, 5901, 1024, 43, 11, 1, false⟩,
   ⟨5901, 5927, 1024, 43, 11, 1, false⟩, ⟨5927, 5953, 1024, 43, 11, 1, false⟩,
   ⟨5953, 5979, 1024, 43, 11, 1, false⟩, ⟨5979, 6005, 1024, 43, 11, 1, false⟩,
   ⟨6005, 6031, 1024, 43, 11, 1, false⟩, ⟨6031, 6057, 1024, 43, 11, 1, false⟩,
   ⟨6057, 6083, 1024, 43, 11, 1, false⟩, ⟨6083, 6109, 1024, 43, 11, 1, false⟩,
   ⟨6109, 6135, 1024, 43, 11, 1, false⟩, ⟨6135, 6161, 1024, 43, 11, 1, false⟩,
   ⟨6161, 6213, 1024, 42, 12, 1, false⟩, ⟨6213, 6239, 1024, 42, 10, 1, false⟩]
private theorem m8a_13b_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_13b_pPos m8a_13b_pNeg m8a_13b_pPosCol m8a_13b_pNegCol
      1030 1032 2535 2540 2000 4 48 1 6239 1024 5823 1024 m8a_13b_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od4_g0_13 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_13b_od4_g0 :
    OnRect 1030 1032 2535 2540 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_13b_alpha 48 1 4
        5823 1024 6239 1024) :=
  m8a_13b_gOddSeg 4 5823 1024 (by decide) 6239 1024 (by decide)
    m8a_13b_od4_g0_boxes rfl m8a_13b_od4_g0_ok

private theorem m8a_13b_od5_g0_0 :
    m8a_13b_odBoxOk 5
      ⟨6477, 6509, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od5_g0_1 :
    m8a_13b_odBoxOk 5
      ⟨6509, 6541, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od5_g0_2 :
    m8a_13b_odBoxOk 5
      ⟨6541, 6573, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od5_g0_3 :
    m8a_13b_odBoxOk 5
      ⟨6573, 6605, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od5_g0_4 :
    m8a_13b_odBoxOk 5
      ⟨6605, 6637, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od5_g0_5 :
    m8a_13b_odBoxOk 5
      ⟨6637, 6669, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od5_g0_6 :
    m8a_13b_odBoxOk 5
      ⟨6669, 6701, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od5_g0_7 :
    m8a_13b_odBoxOk 5
      ⟨6701, 6733, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private def m8a_13b_od5_g0_boxes : List OddFastBox :=
  [⟨6477, 6509, 1024, 42, 11, 1, true⟩, ⟨6509, 6541, 1024, 42, 12, 1, true⟩,
   ⟨6541, 6573, 1024, 42, 12, 1, true⟩, ⟨6573, 6605, 1024, 42, 12, 1, true⟩,
   ⟨6605, 6637, 1024, 42, 12, 1, true⟩, ⟨6637, 6669, 1024, 42, 11, 1, true⟩,
   ⟨6669, 6701, 1024, 42, 12, 1, false⟩, ⟨6701, 6733, 1024, 42, 11, 1, false⟩]
private theorem m8a_13b_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_13b_pPos m8a_13b_pNeg m8a_13b_pPosCol m8a_13b_pNegCol
      1030 1032 2535 2540 2000 5 48 1 6733 1024 6477 1024 m8a_13b_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od5_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_13b_od5_g0 :
    OnRect 1030 1032 2535 2540 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_13b_alpha 48 1 5
        6477 1024 6733 1024) :=
  m8a_13b_gOddSeg 5 6477 1024 (by decide) 6733 1024 (by decide)
    m8a_13b_od5_g0_boxes rfl m8a_13b_od5_g0_ok

private theorem m8a_13b_od6_g0_0 :
    m8a_13b_odBoxOk 6
      ⟨3721, 3740, 512, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od6_g0_1 :
    m8a_13b_odBoxOk 6
      ⟨3740, 3759, 512, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od6_g0_2 :
    m8a_13b_odBoxOk 6
      ⟨3759, 3778, 512, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od6_g0_3 :
    m8a_13b_odBoxOk 6
      ⟨3778, 3797, 512, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od6_g0_4 :
    m8a_13b_odBoxOk 6
      ⟨3797, 3816, 512, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od6_g0_5 :
    m8a_13b_odBoxOk 6
      ⟨3816, 3835, 512, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od6_g0_6 :
    m8a_13b_odBoxOk 6
      ⟨3835, 3854, 512, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od6_g0_7 :
    m8a_13b_odBoxOk 6
      ⟨3854, 3873, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private def m8a_13b_od6_g0_boxes : List OddFastBox :=
  [⟨3721, 3740, 512, 41, 11, 1, true⟩, ⟨3740, 3759, 512, 41, 12, 1, true⟩,
   ⟨3759, 3778, 512, 41, 13, 1, true⟩, ⟨3778, 3797, 512, 41, 13, 1, true⟩,
   ⟨3797, 3816, 512, 41, 13, 1, true⟩, ⟨3816, 3835, 512, 41, 13, 1, true⟩,
   ⟨3835, 3854, 512, 41, 11, 1, true⟩, ⟨3854, 3873, 512, 41, 12, 1, false⟩]
private theorem m8a_13b_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_13b_pPos m8a_13b_pNeg m8a_13b_pPosCol m8a_13b_pNegCol
      1030 1032 2535 2540 2000 6 48 1 3873 512 3721 512 m8a_13b_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od6_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_13b_od6_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_13b_od6_g0 :
    OnRect 1030 1032 2535 2540 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_13b_alpha 48 1 6
        3721 512 3873 512) :=
  m8a_13b_gOddSeg 6 3721 512 (by decide) 3873 512 (by decide)
    m8a_13b_od6_g0_boxes rfl m8a_13b_od6_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
