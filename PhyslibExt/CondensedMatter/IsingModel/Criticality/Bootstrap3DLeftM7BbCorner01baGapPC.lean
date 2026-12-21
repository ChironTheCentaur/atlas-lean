/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner01baCore

/-!
# Tile-level gap boxes for `m7bbco_01ba` (windows the parent `pcp102` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7bbco_01ba_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7bbco_01ba_m11 m7bbco_01ba_m12 m7bbco_01ba_m22
      m7bbco_01ba_m11Col m7bbco_01ba_m12Col m7bbco_01ba_m22Col
      m7bbco_01ba_hsI m7bbco_01ba_hσI m7bbco_01ba_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4108 4114 10875 10890 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7bbco_01ba_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7bbco_01ba_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7bbco_01ba_m11 m7bbco_01ba_m12 m7bbco_01ba_m22
    m7bbco_01ba_m11Col m7bbco_01ba_m12Col m7bbco_01ba_m22Col
    (by decide) (by decide) (by decide) m7bbco_01ba_mat_ok
    m7bbco_01ba_m11Col_ok m7bbco_01ba_m12Col_ok m7bbco_01ba_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7bbco_01ba_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7bbco_01ba_pPos m7bbco_01ba_pNeg
      m7bbco_01ba_pPosCol m7bbco_01ba_pNegCol
      4108 4114 10875 10890 8000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4108 4114 10875 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bbco_01ba_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7bbco_01ba_δ0I.Mem s35_scale
      (((10875 + 10890 - (4108 + 4114) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7bbco_01ba_hδI.Mem s35_scale
      (((10890 - 10875 + (4114 - 4108) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7bbco_01ba_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7bbco_01ba_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7bbco_01ba_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7bbco_01ba_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7bbco_01ba_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7bbco_01ba_psi_ok
    m7bbco_01ba_pPosCol_ok m7bbco_01ba_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7bbco_01ba_ev2_g0_0 :
    m7bbco_01ba_evBoxOk 2
      ⟨384, 385, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_ev2_g0_1 :
    m7bbco_01ba_evBoxOk 2
      ⟨385, 386, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private def m7bbco_01ba_ev2_g0_boxes : List EvenFastBox :=
  [⟨384, 385, 128, 23, 7, 1⟩, ⟨385, 386, 128, 23, 7, 1⟩]
private theorem m7bbco_01ba_ev2_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m7bbco_01ba_m11 m7bbco_01ba_m12 m7bbco_01ba_m22
      m7bbco_01ba_m11Col m7bbco_01ba_m12Col m7bbco_01ba_m22Col
      m7bbco_01ba_hsI m7bbco_01ba_hσI m7bbco_01ba_heI
      2 48 1 386 128 384 128 m7bbco_01ba_ev2_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m7bbco_01ba_ev2_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m7bbco_01ba_ev2_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem m7bbco_01ba_ev2_g0 :
    OnRect 4108 4114 10875 10890 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7bbco_01ba_alpha 48 1 2
        384 128 386 128) :=
  m7bbco_01ba_gEvenSeg 2 384 128 (by decide) 386 128 (by decide)
    m7bbco_01ba_ev2_g0_boxes rfl m7bbco_01ba_ev2_g0_ok

private theorem m7bbco_01ba_ev6_g0_0 :
    m7bbco_01ba_evBoxOk 6
      ⟨896, 897, 128, 21, 7, 2⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_ev6_g0_1 :
    m7bbco_01ba_evBoxOk 6
      ⟨897, 898, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private def m7bbco_01ba_ev6_g0_boxes : List EvenFastBox :=
  [⟨896, 897, 128, 21, 7, 2⟩, ⟨897, 898, 128, 21, 6, 1⟩]
private theorem m7bbco_01ba_ev6_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m7bbco_01ba_m11 m7bbco_01ba_m12 m7bbco_01ba_m22
      m7bbco_01ba_m11Col m7bbco_01ba_m12Col m7bbco_01ba_m22Col
      m7bbco_01ba_hsI m7bbco_01ba_hσI m7bbco_01ba_heI
      6 48 1 898 128 896 128 m7bbco_01ba_ev6_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m7bbco_01ba_ev6_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m7bbco_01ba_ev6_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem m7bbco_01ba_ev6_g0 :
    OnRect 4108 4114 10875 10890 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7bbco_01ba_alpha 48 1 6
        896 128 898 128) :=
  m7bbco_01ba_gEvenSeg 6 896 128 (by decide) 898 128 (by decide)
    m7bbco_01ba_ev6_g0_boxes rfl m7bbco_01ba_ev6_g0_ok

private theorem m7bbco_01ba_od2_g0_0 :
    m7bbco_01ba_odBoxOk 2
      ⟨3585, 3601, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_1 :
    m7bbco_01ba_odBoxOk 2
      ⟨3601, 3617, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_2 :
    m7bbco_01ba_odBoxOk 2
      ⟨3617, 3633, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_3 :
    m7bbco_01ba_odBoxOk 2
      ⟨3633, 3649, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_4 :
    m7bbco_01ba_odBoxOk 2
      ⟨3649, 3665, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_5 :
    m7bbco_01ba_odBoxOk 2
      ⟨3665, 3681, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_6 :
    m7bbco_01ba_odBoxOk 2
      ⟨3681, 3697, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_7 :
    m7bbco_01ba_odBoxOk 2
      ⟨3697, 3713, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_8 :
    m7bbco_01ba_odBoxOk 2
      ⟨3713, 3729, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_9 :
    m7bbco_01ba_odBoxOk 2
      ⟨3729, 3745, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_10 :
    m7bbco_01ba_odBoxOk 2
      ⟨3745, 3761, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_11 :
    m7bbco_01ba_odBoxOk 2
      ⟨3761, 3777, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_12 :
    m7bbco_01ba_odBoxOk 2
      ⟨3777, 3793, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_13 :
    m7bbco_01ba_odBoxOk 2
      ⟨3793, 3809, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_14 :
    m7bbco_01ba_odBoxOk 2
      ⟨3809, 3825, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_15 :
    m7bbco_01ba_odBoxOk 2
      ⟨3825, 3841, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_16 :
    m7bbco_01ba_odBoxOk 2
      ⟨3841, 3857, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_17 :
    m7bbco_01ba_odBoxOk 2
      ⟨3857, 3873, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_18 :
    m7bbco_01ba_odBoxOk 2
      ⟨3873, 3889, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_19 :
    m7bbco_01ba_odBoxOk 2
      ⟨3889, 3905, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_20 :
    m7bbco_01ba_odBoxOk 2
      ⟨3905, 3921, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_21 :
    m7bbco_01ba_odBoxOk 2
      ⟨3921, 3937, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_22 :
    m7bbco_01ba_odBoxOk 2
      ⟨3937, 3953, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_23 :
    m7bbco_01ba_odBoxOk 2
      ⟨3953, 3969, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_24 :
    m7bbco_01ba_odBoxOk 2
      ⟨3969, 3985, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_25 :
    m7bbco_01ba_odBoxOk 2
      ⟨3985, 4001, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_26 :
    m7bbco_01ba_odBoxOk 2
      ⟨4001, 4017, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_27 :
    m7bbco_01ba_odBoxOk 2
      ⟨4017, 4033, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_28 :
    m7bbco_01ba_odBoxOk 2
      ⟨4033, 4049, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_29 :
    m7bbco_01ba_odBoxOk 2
      ⟨4049, 4065, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_30 :
    m7bbco_01ba_odBoxOk 2
      ⟨4065, 4081, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_31 :
    m7bbco_01ba_odBoxOk 2
      ⟨4081, 4097, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_32 :
    m7bbco_01ba_odBoxOk 2
      ⟨4097, 4113, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_33 :
    m7bbco_01ba_odBoxOk 2
      ⟨4113, 4129, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_34 :
    m7bbco_01ba_odBoxOk 2
      ⟨4129, 4145, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_35 :
    m7bbco_01ba_odBoxOk 2
      ⟨4145, 4161, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_36 :
    m7bbco_01ba_odBoxOk 2
      ⟨4161, 4177, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_37 :
    m7bbco_01ba_odBoxOk 2
      ⟨4177, 4193, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_38 :
    m7bbco_01ba_odBoxOk 2
      ⟨4193, 4209, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_39 :
    m7bbco_01ba_odBoxOk 2
      ⟨4209, 4225, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_40 :
    m7bbco_01ba_odBoxOk 2
      ⟨4225, 4241, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_41 :
    m7bbco_01ba_odBoxOk 2
      ⟨4241, 4257, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_42 :
    m7bbco_01ba_odBoxOk 2
      ⟨4257, 4273, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_43 :
    m7bbco_01ba_odBoxOk 2
      ⟨4273, 4289, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_44 :
    m7bbco_01ba_odBoxOk 2
      ⟨4289, 4305, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_45 :
    m7bbco_01ba_odBoxOk 2
      ⟨4305, 4321, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_46 :
    m7bbco_01ba_odBoxOk 2
      ⟨4321, 4337, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_47 :
    m7bbco_01ba_odBoxOk 2
      ⟨4337, 4353, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_48 :
    m7bbco_01ba_odBoxOk 2
      ⟨4353, 4369, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_49 :
    m7bbco_01ba_odBoxOk 2
      ⟨4369, 4385, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_50 :
    m7bbco_01ba_odBoxOk 2
      ⟨4385, 4401, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_51 :
    m7bbco_01ba_odBoxOk 2
      ⟨4401, 4417, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_52 :
    m7bbco_01ba_odBoxOk 2
      ⟨4417, 4433, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_53 :
    m7bbco_01ba_odBoxOk 2
      ⟨4433, 4449, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_54 :
    m7bbco_01ba_odBoxOk 2
      ⟨4449, 4465, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_55 :
    m7bbco_01ba_odBoxOk 2
      ⟨4465, 4481, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_56 :
    m7bbco_01ba_odBoxOk 2
      ⟨4481, 4497, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_57 :
    m7bbco_01ba_odBoxOk 2
      ⟨4497, 4513, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_58 :
    m7bbco_01ba_odBoxOk 2
      ⟨4513, 4529, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_59 :
    m7bbco_01ba_odBoxOk 2
      ⟨4529, 4545, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_60 :
    m7bbco_01ba_odBoxOk 2
      ⟨4545, 4561, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_61 :
    m7bbco_01ba_odBoxOk 2
      ⟨4561, 4577, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_62 :
    m7bbco_01ba_odBoxOk 2
      ⟨4577, 4593, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_63 :
    m7bbco_01ba_odBoxOk 2
      ⟨4593, 4609, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_64 :
    m7bbco_01ba_odBoxOk 2
      ⟨4609, 4625, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_65 :
    m7bbco_01ba_odBoxOk 2
      ⟨4625, 4641, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_66 :
    m7bbco_01ba_odBoxOk 2
      ⟨4641, 4657, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_67 :
    m7bbco_01ba_odBoxOk 2
      ⟨4657, 4673, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_68 :
    m7bbco_01ba_odBoxOk 2
      ⟨4673, 4689, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_69 :
    m7bbco_01ba_odBoxOk 2
      ⟨4689, 4721, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_70 :
    m7bbco_01ba_odBoxOk 2
      ⟨4721, 4753, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_71 :
    m7bbco_01ba_odBoxOk 2
      ⟨4753, 4785, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od2_g0_72 :
    m7bbco_01ba_odBoxOk 2
      ⟨4785, 4817, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private def m7bbco_01ba_od2_g0_boxes : List OddFastBox :=
  [⟨3585, 3601, 1024, 45, 13, 1, false⟩, ⟨3601, 3617, 1024, 45, 13, 1, false⟩,
   ⟨3617, 3633, 1024, 45, 13, 1, false⟩, ⟨3633, 3649, 1024, 45, 13, 1, false⟩,
   ⟨3649, 3665, 1024, 45, 13, 1, false⟩, ⟨3665, 3681, 1024, 45, 13, 1, false⟩,
   ⟨3681, 3697, 1024, 45, 14, 1, false⟩, ⟨3697, 3713, 1024, 45, 14, 1, false⟩,
   ⟨3713, 3729, 1024, 45, 14, 1, false⟩, ⟨3729, 3745, 1024, 45, 15, 1, false⟩,
   ⟨3745, 3761, 1024, 45, 15, 1, false⟩, ⟨3761, 3777, 1024, 45, 15, 1, false⟩,
   ⟨3777, 3793, 1024, 45, 15, 1, false⟩, ⟨3793, 3809, 1024, 45, 15, 1, false⟩,
   ⟨3809, 3825, 1024, 45, 15, 1, false⟩, ⟨3825, 3841, 1024, 45, 15, 1, false⟩,
   ⟨3841, 3857, 1024, 45, 15, 1, false⟩, ⟨3857, 3873, 1024, 45, 15, 1, false⟩,
   ⟨3873, 3889, 1024, 45, 15, 1, false⟩, ⟨3889, 3905, 1024, 45, 15, 1, false⟩,
   ⟨3905, 3921, 1024, 45, 15, 1, false⟩, ⟨3921, 3937, 1024, 45, 15, 1, false⟩,
   ⟨3937, 3953, 1024, 45, 14, 1, false⟩, ⟨3953, 3969, 1024, 45, 14, 1, false⟩,
   ⟨3969, 3985, 1024, 45, 14, 1, false⟩, ⟨3985, 4001, 1024, 45, 14, 1, false⟩,
   ⟨4001, 4017, 1024, 45, 14, 1, false⟩, ⟨4017, 4033, 1024, 45, 14, 1, false⟩,
   ⟨4033, 4049, 1024, 45, 14, 1, false⟩, ⟨4049, 4065, 1024, 45, 14, 1, false⟩,
   ⟨4065, 4081, 1024, 45, 14, 1, false⟩, ⟨4081, 4097, 1024, 45, 14, 1, false⟩,
   ⟨4097, 4113, 1024, 44, 14, 1, false⟩, ⟨4113, 4129, 1024, 44, 14, 1, false⟩,
   ⟨4129, 4145, 1024, 44, 14, 1, false⟩, ⟨4145, 4161, 1024, 44, 14, 1, false⟩,
   ⟨4161, 4177, 1024, 44, 14, 1, false⟩, ⟨4177, 4193, 1024, 44, 14, 1, false⟩,
   ⟨4193, 4209, 1024, 44, 14, 1, false⟩, ⟨4209, 4225, 1024, 44, 14, 1, false⟩,
   ⟨4225, 4241, 1024, 44, 14, 1, false⟩, ⟨4241, 4257, 1024, 44, 14, 1, false⟩,
   ⟨4257, 4273, 1024, 44, 14, 1, false⟩, ⟨4273, 4289, 1024, 44, 14, 1, false⟩,
   ⟨4289, 4305, 1024, 44, 14, 1, false⟩, ⟨4305, 4321, 1024, 44, 14, 1, false⟩,
   ⟨4321, 4337, 1024, 44, 14, 1, false⟩, ⟨4337, 4353, 1024, 44, 14, 1, false⟩,
   ⟨4353, 4369, 1024, 44, 14, 1, false⟩, ⟨4369, 4385, 1024, 44, 14, 1, false⟩,
   ⟨4385, 4401, 1024, 44, 14, 1, false⟩, ⟨4401, 4417, 1024, 44, 14, 1, false⟩,
   ⟨4417, 4433, 1024, 44, 14, 1, false⟩, ⟨4433, 4449, 1024, 44, 13, 1, false⟩,
   ⟨4449, 4465, 1024, 44, 13, 1, false⟩, ⟨4465, 4481, 1024, 44, 13, 1, false⟩,
   ⟨4481, 4497, 1024, 44, 13, 1, false⟩, ⟨4497, 4513, 1024, 44, 13, 1, false⟩,
   ⟨4513, 4529, 1024, 44, 13, 1, false⟩, ⟨4529, 4545, 1024, 44, 13, 1, false⟩,
   ⟨4545, 4561, 1024, 44, 13, 1, false⟩, ⟨4561, 4577, 1024, 44, 13, 1, false⟩,
   ⟨4577, 4593, 1024, 44, 13, 1, false⟩, ⟨4593, 4609, 1024, 44, 13, 1, false⟩,
   ⟨4609, 4625, 1024, 44, 12, 1, false⟩, ⟨4625, 4641, 1024, 44, 12, 1, false⟩,
   ⟨4641, 4657, 1024, 44, 12, 1, false⟩, ⟨4657, 4673, 1024, 44, 12, 1, false⟩,
   ⟨4673, 4689, 1024, 44, 12, 1, false⟩, ⟨4689, 4721, 1024, 44, 15, 1, false⟩,
   ⟨4721, 4753, 1024, 44, 13, 1, false⟩, ⟨4753, 4785, 1024, 44, 13, 1, false⟩,
   ⟨4785, 4817, 1024, 44, 13, 1, false⟩]
private theorem m7bbco_01ba_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bbco_01ba_pPos m7bbco_01ba_pNeg m7bbco_01ba_pPosCol m7bbco_01ba_pNegCol
      4108 4114 10875 10890 8000 2 48 1 4817 1024 3585 1024 m7bbco_01ba_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od2_g0_72 <|
  checkOddSegFast_nil (by decide)

private theorem m7bbco_01ba_od2_g0 :
    OnRect 4108 4114 10875 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bbco_01ba_alpha 48 1 2
        3585 1024 4817 1024) :=
  m7bbco_01ba_gOddSeg 2 3585 1024 (by decide) 4817 1024 (by decide)
    m7bbco_01ba_od2_g0_boxes rfl m7bbco_01ba_od2_g0_ok

private theorem m7bbco_01ba_od3_g0_0 :
    m7bbco_01ba_odBoxOk 3
      ⟨2183, 2199, 512, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_1 :
    m7bbco_01ba_odBoxOk 3
      ⟨2199, 2215, 512, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_2 :
    m7bbco_01ba_odBoxOk 3
      ⟨2215, 2231, 512, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_3 :
    m7bbco_01ba_odBoxOk 3
      ⟨2231, 2247, 512, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_4 :
    m7bbco_01ba_odBoxOk 3
      ⟨2247, 2255, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_5 :
    m7bbco_01ba_odBoxOk 3
      ⟨2255, 2263, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_6 :
    m7bbco_01ba_odBoxOk 3
      ⟨2263, 2271, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_7 :
    m7bbco_01ba_odBoxOk 3
      ⟨2271, 2279, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_8 :
    m7bbco_01ba_odBoxOk 3
      ⟨2279, 2287, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_9 :
    m7bbco_01ba_odBoxOk 3
      ⟨2287, 2295, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_10 :
    m7bbco_01ba_odBoxOk 3
      ⟨2295, 2303, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_11 :
    m7bbco_01ba_odBoxOk 3
      ⟨2303, 2311, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_12 :
    m7bbco_01ba_odBoxOk 3
      ⟨2311, 2319, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_13 :
    m7bbco_01ba_odBoxOk 3
      ⟨2319, 2327, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_14 :
    m7bbco_01ba_odBoxOk 3
      ⟨2327, 2335, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_15 :
    m7bbco_01ba_odBoxOk 3
      ⟨2335, 2343, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_16 :
    m7bbco_01ba_odBoxOk 3
      ⟨2343, 2351, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_17 :
    m7bbco_01ba_odBoxOk 3
      ⟨2351, 2359, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_18 :
    m7bbco_01ba_odBoxOk 3
      ⟨2359, 2367, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_19 :
    m7bbco_01ba_odBoxOk 3
      ⟨2367, 2375, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_20 :
    m7bbco_01ba_odBoxOk 3
      ⟨2375, 2383, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_21 :
    m7bbco_01ba_odBoxOk 3
      ⟨2383, 2391, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_22 :
    m7bbco_01ba_odBoxOk 3
      ⟨2391, 2399, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_23 :
    m7bbco_01ba_odBoxOk 3
      ⟨2399, 2407, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_24 :
    m7bbco_01ba_odBoxOk 3
      ⟨2407, 2415, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_25 :
    m7bbco_01ba_odBoxOk 3
      ⟨2415, 2423, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_26 :
    m7bbco_01ba_odBoxOk 3
      ⟨2423, 2431, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_27 :
    m7bbco_01ba_odBoxOk 3
      ⟨2431, 2439, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_28 :
    m7bbco_01ba_odBoxOk 3
      ⟨2439, 2447, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_29 :
    m7bbco_01ba_odBoxOk 3
      ⟨2447, 2455, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_30 :
    m7bbco_01ba_odBoxOk 3
      ⟨2455, 2463, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_31 :
    m7bbco_01ba_odBoxOk 3
      ⟨2463, 2471, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_32 :
    m7bbco_01ba_odBoxOk 3
      ⟨2471, 2479, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_33 :
    m7bbco_01ba_odBoxOk 3
      ⟨2479, 2487, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_34 :
    m7bbco_01ba_odBoxOk 3
      ⟨2487, 2495, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_35 :
    m7bbco_01ba_odBoxOk 3
      ⟨2495, 2503, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_36 :
    m7bbco_01ba_odBoxOk 3
      ⟨2503, 2511, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_37 :
    m7bbco_01ba_odBoxOk 3
      ⟨2511, 2519, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_38 :
    m7bbco_01ba_odBoxOk 3
      ⟨2519, 2527, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_39 :
    m7bbco_01ba_odBoxOk 3
      ⟨2527, 2535, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_40 :
    m7bbco_01ba_odBoxOk 3
      ⟨2535, 2543, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_41 :
    m7bbco_01ba_odBoxOk 3
      ⟨2543, 2551, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_42 :
    m7bbco_01ba_odBoxOk 3
      ⟨2551, 2559, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_43 :
    m7bbco_01ba_odBoxOk 3
      ⟨2559, 2567, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_44 :
    m7bbco_01ba_odBoxOk 3
      ⟨2567, 2575, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_45 :
    m7bbco_01ba_odBoxOk 3
      ⟨2575, 2583, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_46 :
    m7bbco_01ba_odBoxOk 3
      ⟨2583, 2591, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_47 :
    m7bbco_01ba_odBoxOk 3
      ⟨2591, 2599, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_48 :
    m7bbco_01ba_odBoxOk 3
      ⟨2599, 2607, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_49 :
    m7bbco_01ba_odBoxOk 3
      ⟨2607, 2623, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od3_g0_50 :
    m7bbco_01ba_odBoxOk 3
      ⟨2623, 2631, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private def m7bbco_01ba_od3_g0_boxes : List OddFastBox :=
  [⟨2183, 2199, 512, 44, 14, 1, true⟩, ⟨2199, 2215, 512, 44, 14, 1, true⟩,
   ⟨2215, 2231, 512, 44, 15, 1, true⟩, ⟨2231, 2247, 512, 44, 14, 4, true⟩,
   ⟨2247, 2255, 512, 44, 13, 1, true⟩, ⟨2255, 2263, 512, 44, 13, 1, true⟩,
   ⟨2263, 2271, 512, 44, 13, 1, true⟩, ⟨2271, 2279, 512, 44, 13, 1, true⟩,
   ⟨2279, 2287, 512, 44, 13, 1, true⟩, ⟨2287, 2295, 512, 44, 13, 1, true⟩,
   ⟨2295, 2303, 512, 44, 13, 1, true⟩, ⟨2303, 2311, 512, 44, 13, 1, true⟩,
   ⟨2311, 2319, 512, 44, 14, 1, false⟩, ⟨2319, 2327, 512, 44, 14, 1, false⟩,
   ⟨2327, 2335, 512, 44, 14, 1, false⟩, ⟨2335, 2343, 512, 44, 14, 1, false⟩,
   ⟨2343, 2351, 512, 44, 13, 1, false⟩, ⟨2351, 2359, 512, 44, 13, 1, false⟩,
   ⟨2359, 2367, 512, 44, 13, 1, false⟩, ⟨2367, 2375, 512, 44, 13, 1, false⟩,
   ⟨2375, 2383, 512, 44, 13, 1, false⟩, ⟨2383, 2391, 512, 44, 13, 1, false⟩,
   ⟨2391, 2399, 512, 44, 13, 1, false⟩, ⟨2399, 2407, 512, 44, 13, 1, false⟩,
   ⟨2407, 2415, 512, 44, 13, 1, false⟩, ⟨2415, 2423, 512, 44, 13, 1, false⟩,
   ⟨2423, 2431, 512, 44, 12, 1, false⟩, ⟨2431, 2439, 512, 44, 12, 1, false⟩,
   ⟨2439, 2447, 512, 44, 12, 1, false⟩, ⟨2447, 2455, 512, 44, 12, 1, false⟩,
   ⟨2455, 2463, 512, 44, 12, 1, false⟩, ⟨2463, 2471, 512, 44, 12, 1, false⟩,
   ⟨2471, 2479, 512, 44, 12, 1, false⟩, ⟨2479, 2487, 512, 44, 12, 1, false⟩,
   ⟨2487, 2495, 512, 44, 12, 1, false⟩, ⟨2495, 2503, 512, 44, 12, 1, false⟩,
   ⟨2503, 2511, 512, 44, 12, 1, false⟩, ⟨2511, 2519, 512, 44, 12, 1, false⟩,
   ⟨2519, 2527, 512, 44, 12, 1, false⟩, ⟨2527, 2535, 512, 44, 12, 1, false⟩,
   ⟨2535, 2543, 512, 44, 12, 1, false⟩, ⟨2543, 2551, 512, 44, 12, 1, false⟩,
   ⟨2551, 2559, 512, 44, 12, 1, false⟩, ⟨2559, 2567, 512, 44, 12, 1, false⟩,
   ⟨2567, 2575, 512, 43, 12, 1, false⟩, ⟨2575, 2583, 512, 43, 12, 1, false⟩,
   ⟨2583, 2591, 512, 43, 12, 1, false⟩, ⟨2591, 2599, 512, 43, 12, 1, false⟩,
   ⟨2599, 2607, 512, 43, 12, 1, false⟩, ⟨2607, 2623, 512, 43, 14, 1, false⟩,
   ⟨2623, 2631, 512, 43, 12, 1, false⟩]
private theorem m7bbco_01ba_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bbco_01ba_pPos m7bbco_01ba_pNeg m7bbco_01ba_pPosCol m7bbco_01ba_pNegCol
      4108 4114 10875 10890 8000 3 48 1 2631 512 2183 512 m7bbco_01ba_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od3_g0_50 <|
  checkOddSegFast_nil (by decide)

private theorem m7bbco_01ba_od3_g0 :
    OnRect 4108 4114 10875 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bbco_01ba_alpha 48 1 3
        2183 512 2631 512) :=
  m7bbco_01ba_gOddSeg 3 2183 512 (by decide) 2631 512 (by decide)
    m7bbco_01ba_od3_g0_boxes rfl m7bbco_01ba_od3_g0_ok

private theorem m7bbco_01ba_od4_g0_0 :
    m7bbco_01ba_odBoxOk 4
      ⟨1545, 1549, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od4_g0_1 :
    m7bbco_01ba_odBoxOk 4
      ⟨1549, 1553, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od4_g0_2 :
    m7bbco_01ba_odBoxOk 4
      ⟨1553, 1557, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od4_g0_3 :
    m7bbco_01ba_odBoxOk 4
      ⟨1557, 1561, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od4_g0_4 :
    m7bbco_01ba_odBoxOk 4
      ⟨1561, 1565, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od4_g0_5 :
    m7bbco_01ba_odBoxOk 4
      ⟨1565, 1569, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od4_g0_6 :
    m7bbco_01ba_odBoxOk 4
      ⟨1569, 1577, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private def m7bbco_01ba_od4_g0_boxes : List OddFastBox :=
  [⟨1545, 1549, 256, 42, 11, 1, false⟩, ⟨1549, 1553, 256, 42, 11, 1, false⟩,
   ⟨1553, 1557, 256, 42, 11, 1, false⟩, ⟨1557, 1561, 256, 42, 11, 1, false⟩,
   ⟨1561, 1565, 256, 42, 11, 1, false⟩, ⟨1565, 1569, 256, 42, 11, 1, false⟩,
   ⟨1569, 1577, 256, 42, 13, 1, false⟩]
private theorem m7bbco_01ba_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bbco_01ba_pPos m7bbco_01ba_pNeg m7bbco_01ba_pPosCol m7bbco_01ba_pNegCol
      4108 4114 10875 10890 8000 4 48 1 1577 256 1545 256 m7bbco_01ba_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od4_g0_6 <|
  checkOddSegFast_nil (by decide)

private theorem m7bbco_01ba_od4_g0 :
    OnRect 4108 4114 10875 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bbco_01ba_alpha 48 1 4
        1545 256 1577 256) :=
  m7bbco_01ba_gOddSeg 4 1545 256 (by decide) 1577 256 (by decide)
    m7bbco_01ba_od4_g0_boxes rfl m7bbco_01ba_od4_g0_ok

private theorem m7bbco_01ba_od5_g0_0 :
    m7bbco_01ba_odBoxOk 5
      ⟨6495, 6519, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od5_g0_1 :
    m7bbco_01ba_odBoxOk 5
      ⟨6519, 6543, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private def m7bbco_01ba_od5_g0_boxes : List OddFastBox :=
  [⟨6495, 6519, 1024, 42, 12, 1, true⟩, ⟨6519, 6543, 1024, 42, 12, 1, true⟩]
private theorem m7bbco_01ba_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bbco_01ba_pPos m7bbco_01ba_pNeg m7bbco_01ba_pPosCol m7bbco_01ba_pNegCol
      4108 4114 10875 10890 8000 5 48 1 6543 1024 6495 1024 m7bbco_01ba_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od5_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m7bbco_01ba_od5_g0 :
    OnRect 4108 4114 10875 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bbco_01ba_alpha 48 1 5
        6495 1024 6543 1024) :=
  m7bbco_01ba_gOddSeg 5 6495 1024 (by decide) 6543 1024 (by decide)
    m7bbco_01ba_od5_g0_boxes rfl m7bbco_01ba_od5_g0_ok

private theorem m7bbco_01ba_od5_g1_0 :
    m7bbco_01ba_odBoxOk 5
      ⟨3543, 3553, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od5_g1_1 :
    m7bbco_01ba_odBoxOk 5
      ⟨3553, 3563, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od5_g1_2 :
    m7bbco_01ba_odBoxOk 5
      ⟨3563, 3573, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od5_g1_3 :
    m7bbco_01ba_odBoxOk 5
      ⟨3573, 3583, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od5_g1_4 :
    m7bbco_01ba_odBoxOk 5
      ⟨3583, 3593, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od5_g1_5 :
    m7bbco_01ba_odBoxOk 5
      ⟨3593, 3603, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od5_g1_6 :
    m7bbco_01ba_odBoxOk 5
      ⟨3603, 3613, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od5_g1_7 :
    m7bbco_01ba_odBoxOk 5
      ⟨3613, 3623, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private def m7bbco_01ba_od5_g1_boxes : List OddFastBox :=
  [⟨3543, 3553, 512, 42, 11, 1, false⟩, ⟨3553, 3563, 512, 42, 11, 1, false⟩,
   ⟨3563, 3573, 512, 42, 11, 1, false⟩, ⟨3573, 3583, 512, 42, 11, 1, false⟩,
   ⟨3583, 3593, 512, 42, 11, 1, false⟩, ⟨3593, 3603, 512, 41, 11, 1, false⟩,
   ⟨3603, 3613, 512, 41, 11, 1, false⟩, ⟨3613, 3623, 512, 41, 11, 1, false⟩]
private theorem m7bbco_01ba_od5_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bbco_01ba_pPos m7bbco_01ba_pNeg m7bbco_01ba_pPosCol m7bbco_01ba_pNegCol
      4108 4114 10875 10890 8000 5 48 1 3623 512 3543 512 m7bbco_01ba_od5_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od5_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od5_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od5_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od5_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od5_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od5_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od5_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od5_g1_7 <|
  checkOddSegFast_nil (by decide)

private theorem m7bbco_01ba_od5_g1 :
    OnRect 4108 4114 10875 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bbco_01ba_alpha 48 1 5
        3543 512 3623 512) :=
  m7bbco_01ba_gOddSeg 5 3543 512 (by decide) 3623 512 (by decide)
    m7bbco_01ba_od5_g1_boxes rfl m7bbco_01ba_od5_g1_ok

private theorem m7bbco_01ba_od6_g0_0 :
    m7bbco_01ba_odBoxOk 6
      ⟨3909, 3919, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od6_g0_1 :
    m7bbco_01ba_odBoxOk 6
      ⟨3919, 3929, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od6_g0_2 :
    m7bbco_01ba_odBoxOk 6
      ⟨3929, 3939, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ba_od6_g0_3 :
    m7bbco_01ba_odBoxOk 6
      ⟨3939, 3949, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private def m7bbco_01ba_od6_g0_boxes : List OddFastBox :=
  [⟨3909, 3919, 512, 41, 11, 1, false⟩, ⟨3919, 3929, 512, 41, 11, 1, false⟩,
   ⟨3929, 3939, 512, 41, 11, 1, false⟩, ⟨3939, 3949, 512, 41, 11, 1, false⟩]
private theorem m7bbco_01ba_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bbco_01ba_pPos m7bbco_01ba_pNeg m7bbco_01ba_pPosCol m7bbco_01ba_pNegCol
      4108 4114 10875 10890 8000 6 48 1 3949 512 3909 512 m7bbco_01ba_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbco_01ba_od6_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m7bbco_01ba_od6_g0 :
    OnRect 4108 4114 10875 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bbco_01ba_alpha 48 1 6
        3909 512 3949 512) :=
  m7bbco_01ba_gOddSeg 6 3909 512 (by decide) 3949 512 (by decide)
    m7bbco_01ba_od6_g0_boxes rfl m7bbco_01ba_od6_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
