/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba07bCore

/-!
# Tile-level gap boxes for `m7ba_07b` (windows the parent `pcp101` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7ba_07b_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7ba_07b_m11 m7ba_07b_m12 m7ba_07b_m22
      m7ba_07b_m11Col m7ba_07b_m12Col m7ba_07b_m22Col
      m7ba_07b_hsI m7ba_07b_hσI m7ba_07b_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1024 1027 2655 2660 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7ba_07b_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7ba_07b_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7ba_07b_m11 m7ba_07b_m12 m7ba_07b_m22
    m7ba_07b_m11Col m7ba_07b_m12Col m7ba_07b_m22Col
    (by decide) (by decide) (by decide) m7ba_07b_mat_ok
    m7ba_07b_m11Col_ok m7ba_07b_m12Col_ok m7ba_07b_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7ba_07b_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7ba_07b_pPos m7ba_07b_pNeg
      m7ba_07b_pPosCol m7ba_07b_pNegCol
      1024 1027 2655 2660 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1024 1027 2655 2660 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7ba_07b_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7ba_07b_δ0I.Mem s35_scale
      (((2655 + 2660 - (1024 + 1027) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7ba_07b_hδI.Mem s35_scale
      (((2660 - 2655 + (1027 - 1024) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7ba_07b_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7ba_07b_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7ba_07b_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7ba_07b_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7ba_07b_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7ba_07b_psi_ok
    m7ba_07b_pPosCol_ok m7ba_07b_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7ba_07b_od2_g0_0 :
    m7ba_07b_odBoxOk 2
      ⟨3321, 3385, 1024, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_1 :
    m7ba_07b_odBoxOk 2
      ⟨3385, 3449, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_2 :
    m7ba_07b_odBoxOk 2
      ⟨3449, 3481, 1024, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_3 :
    m7ba_07b_odBoxOk 2
      ⟨3481, 3513, 1024, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_4 :
    m7ba_07b_odBoxOk 2
      ⟨3513, 3545, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_5 :
    m7ba_07b_odBoxOk 2
      ⟨3545, 3577, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_6 :
    m7ba_07b_odBoxOk 2
      ⟨3577, 3609, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_7 :
    m7ba_07b_odBoxOk 2
      ⟨3609, 3625, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_8 :
    m7ba_07b_odBoxOk 2
      ⟨3625, 3641, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_9 :
    m7ba_07b_odBoxOk 2
      ⟨3641, 3657, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_10 :
    m7ba_07b_odBoxOk 2
      ⟨3657, 3689, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_11 :
    m7ba_07b_odBoxOk 2
      ⟨3689, 3721, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_12 :
    m7ba_07b_odBoxOk 2
      ⟨3721, 3753, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_13 :
    m7ba_07b_odBoxOk 2
      ⟨3753, 3785, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_14 :
    m7ba_07b_odBoxOk 2
      ⟨3785, 3817, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_15 :
    m7ba_07b_odBoxOk 2
      ⟨3817, 3849, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_16 :
    m7ba_07b_odBoxOk 2
      ⟨3849, 3881, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_17 :
    m7ba_07b_odBoxOk 2
      ⟨3881, 3913, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_18 :
    m7ba_07b_odBoxOk 2
      ⟨3913, 3945, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_19 :
    m7ba_07b_odBoxOk 2
      ⟨3945, 3977, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_20 :
    m7ba_07b_odBoxOk 2
      ⟨3977, 4009, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_21 :
    m7ba_07b_odBoxOk 2
      ⟨4009, 4041, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_22 :
    m7ba_07b_odBoxOk 2
      ⟨4041, 4073, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_23 :
    m7ba_07b_odBoxOk 2
      ⟨4073, 4105, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_24 :
    m7ba_07b_odBoxOk 2
      ⟨4105, 4137, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_25 :
    m7ba_07b_odBoxOk 2
      ⟨4137, 4169, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_26 :
    m7ba_07b_odBoxOk 2
      ⟨4169, 4201, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_27 :
    m7ba_07b_odBoxOk 2
      ⟨4201, 4233, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_28 :
    m7ba_07b_odBoxOk 2
      ⟨4233, 4265, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_29 :
    m7ba_07b_odBoxOk 2
      ⟨4265, 4281, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_30 :
    m7ba_07b_odBoxOk 2
      ⟨4281, 4297, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_31 :
    m7ba_07b_odBoxOk 2
      ⟨4297, 4313, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_32 :
    m7ba_07b_odBoxOk 2
      ⟨4313, 4329, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_33 :
    m7ba_07b_odBoxOk 2
      ⟨4329, 4345, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_34 :
    m7ba_07b_odBoxOk 2
      ⟨4345, 4361, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_35 :
    m7ba_07b_odBoxOk 2
      ⟨4361, 4377, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_36 :
    m7ba_07b_odBoxOk 2
      ⟨4377, 4393, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_37 :
    m7ba_07b_odBoxOk 2
      ⟨4393, 4409, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_38 :
    m7ba_07b_odBoxOk 2
      ⟨4409, 4425, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_39 :
    m7ba_07b_odBoxOk 2
      ⟨4425, 4441, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_40 :
    m7ba_07b_odBoxOk 2
      ⟨4441, 4457, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_41 :
    m7ba_07b_odBoxOk 2
      ⟨4457, 4473, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_42 :
    m7ba_07b_odBoxOk 2
      ⟨4473, 4489, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_43 :
    m7ba_07b_odBoxOk 2
      ⟨4489, 4505, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_44 :
    m7ba_07b_odBoxOk 2
      ⟨4505, 4521, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_45 :
    m7ba_07b_odBoxOk 2
      ⟨4521, 4537, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_46 :
    m7ba_07b_odBoxOk 2
      ⟨4537, 4553, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_47 :
    m7ba_07b_odBoxOk 2
      ⟨4553, 4585, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_48 :
    m7ba_07b_odBoxOk 2
      ⟨4585, 4617, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_49 :
    m7ba_07b_odBoxOk 2
      ⟨4617, 4649, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_50 :
    m7ba_07b_odBoxOk 2
      ⟨4649, 4681, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_51 :
    m7ba_07b_odBoxOk 2
      ⟨4681, 4713, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_52 :
    m7ba_07b_odBoxOk 2
      ⟨4713, 4745, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_53 :
    m7ba_07b_odBoxOk 2
      ⟨4745, 4777, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_54 :
    m7ba_07b_odBoxOk 2
      ⟨4777, 4809, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_55 :
    m7ba_07b_odBoxOk 2
      ⟨4809, 4841, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_56 :
    m7ba_07b_odBoxOk 2
      ⟨4841, 4873, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_57 :
    m7ba_07b_odBoxOk 2
      ⟨4873, 4905, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_58 :
    m7ba_07b_odBoxOk 2
      ⟨4905, 4937, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_59 :
    m7ba_07b_odBoxOk 2
      ⟨4937, 4969, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_60 :
    m7ba_07b_odBoxOk 2
      ⟨4969, 5001, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_61 :
    m7ba_07b_odBoxOk 2
      ⟨5001, 5033, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_62 :
    m7ba_07b_odBoxOk 2
      ⟨5033, 5097, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_63 :
    m7ba_07b_odBoxOk 2
      ⟨5097, 5137, 1024, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od2_g0_64 :
    m7ba_07b_odBoxOk 2
      ⟨5137, 5177, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private def m7ba_07b_od2_g0_boxes : List OddFastBox :=
  [⟨3321, 3385, 1024, 45, 11, 1, true⟩, ⟨3385, 3449, 1024, 45, 13, 1, true⟩,
   ⟨3449, 3481, 1024, 45, 11, 1, true⟩, ⟨3481, 3513, 1024, 45, 11, 1, true⟩,
   ⟨3513, 3545, 1024, 45, 12, 1, true⟩, ⟨3545, 3577, 1024, 45, 12, 1, true⟩,
   ⟨3577, 3609, 1024, 45, 12, 1, true⟩, ⟨3609, 3625, 1024, 45, 12, 1, false⟩,
   ⟨3625, 3641, 1024, 45, 12, 1, false⟩, ⟨3641, 3657, 1024, 45, 12, 1, false⟩,
   ⟨3657, 3689, 1024, 45, 15, 1, false⟩, ⟨3689, 3721, 1024, 45, 14, 1, false⟩,
   ⟨3721, 3753, 1024, 45, 13, 1, false⟩, ⟨3753, 3785, 1024, 45, 13, 1, false⟩,
   ⟨3785, 3817, 1024, 45, 13, 1, false⟩, ⟨3817, 3849, 1024, 45, 12, 1, false⟩,
   ⟨3849, 3881, 1024, 45, 12, 1, false⟩, ⟨3881, 3913, 1024, 45, 12, 1, false⟩,
   ⟨3913, 3945, 1024, 45, 12, 1, false⟩, ⟨3945, 3977, 1024, 45, 12, 1, false⟩,
   ⟨3977, 4009, 1024, 45, 12, 1, false⟩, ⟨4009, 4041, 1024, 45, 12, 1, false⟩,
   ⟨4041, 4073, 1024, 45, 12, 1, false⟩, ⟨4073, 4105, 1024, 45, 12, 1, false⟩,
   ⟨4105, 4137, 1024, 44, 13, 1, false⟩, ⟨4137, 4169, 1024, 44, 13, 1, false⟩,
   ⟨4169, 4201, 1024, 44, 13, 1, false⟩, ⟨4201, 4233, 1024, 44, 14, 1, false⟩,
   ⟨4233, 4265, 1024, 44, 15, 1, false⟩, ⟨4265, 4281, 1024, 44, 12, 1, false⟩,
   ⟨4281, 4297, 1024, 44, 12, 1, false⟩, ⟨4297, 4313, 1024, 44, 12, 1, false⟩,
   ⟨4313, 4329, 1024, 44, 12, 1, false⟩, ⟨4329, 4345, 1024, 44, 12, 1, false⟩,
   ⟨4345, 4361, 1024, 44, 12, 1, false⟩, ⟨4361, 4377, 1024, 44, 12, 1, false⟩,
   ⟨4377, 4393, 1024, 44, 12, 1, false⟩, ⟨4393, 4409, 1024, 44, 12, 1, false⟩,
   ⟨4409, 4425, 1024, 44, 12, 1, false⟩, ⟨4425, 4441, 1024, 44, 12, 1, false⟩,
   ⟨4441, 4457, 1024, 44, 12, 1, false⟩, ⟨4457, 4473, 1024, 44, 12, 1, false⟩,
   ⟨4473, 4489, 1024, 44, 12, 1, false⟩, ⟨4489, 4505, 1024, 44, 12, 1, false⟩,
   ⟨4505, 4521, 1024, 44, 12, 1, false⟩, ⟨4521, 4537, 1024, 44, 12, 1, false⟩,
   ⟨4537, 4553, 1024, 44, 11, 1, false⟩, ⟨4553, 4585, 1024, 44, 15, 1, false⟩,
   ⟨4585, 4617, 1024, 44, 13, 1, false⟩, ⟨4617, 4649, 1024, 44, 13, 1, false⟩,
   ⟨4649, 4681, 1024, 44, 12, 1, false⟩, ⟨4681, 4713, 1024, 44, 11, 1, false⟩,
   ⟨4713, 4745, 1024, 44, 11, 1, false⟩, ⟨4745, 4777, 1024, 44, 11, 1, false⟩,
   ⟨4777, 4809, 1024, 44, 11, 1, false⟩, ⟨4809, 4841, 1024, 44, 11, 1, false⟩,
   ⟨4841, 4873, 1024, 44, 11, 1, false⟩, ⟨4873, 4905, 1024, 44, 10, 1, false⟩,
   ⟨4905, 4937, 1024, 44, 10, 1, false⟩, ⟨4937, 4969, 1024, 44, 10, 1, false⟩,
   ⟨4969, 5001, 1024, 44, 10, 1, false⟩, ⟨5001, 5033, 1024, 44, 10, 1, false⟩,
   ⟨5033, 5097, 1024, 44, 13, 1, false⟩, ⟨5097, 5137, 1024, 44, 9, 1, false⟩,
   ⟨5137, 5177, 1024, 43, 9, 1, false⟩]
private theorem m7ba_07b_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7ba_07b_pPos m7ba_07b_pNeg m7ba_07b_pPosCol m7ba_07b_pNegCol
      1024 1027 2655 2660 2000 2 48 1 5177 1024 3321 1024 m7ba_07b_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od2_g0_64 <|
  checkOddSegFast_nil (by decide)

private theorem m7ba_07b_od2_g0 :
    OnRect 1024 1027 2655 2660 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7ba_07b_alpha 48 1 2
        3321 1024 5177 1024) :=
  m7ba_07b_gOddSeg 2 3321 1024 (by decide) 5177 1024 (by decide)
    m7ba_07b_od2_g0_boxes rfl m7ba_07b_od2_g0_ok

private theorem m7ba_07b_od3_g0_0 :
    m7ba_07b_odBoxOk 3
      ⟨64, 65, 16, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od3_g0_1 :
    m7ba_07b_odBoxOk 3
      ⟨65, 66, 16, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od3_g0_2 :
    m7ba_07b_odBoxOk 3
      ⟨66, 67, 16, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od3_g0_3 :
    m7ba_07b_odBoxOk 3
      ⟨134, 135, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od3_g0_4 :
    m7ba_07b_odBoxOk 3
      ⟨135, 136, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od3_g0_5 :
    m7ba_07b_odBoxOk 3
      ⟨136, 137, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od3_g0_6 :
    m7ba_07b_odBoxOk 3
      ⟨137, 138, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od3_g0_7 :
    m7ba_07b_odBoxOk 3
      ⟨138, 139, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od3_g0_8 :
    m7ba_07b_odBoxOk 3
      ⟨139, 140, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od3_g0_9 :
    m7ba_07b_odBoxOk 3
      ⟨140, 141, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od3_g0_10 :
    m7ba_07b_odBoxOk 3
      ⟨141, 142, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od3_g0_11 :
    m7ba_07b_odBoxOk 3
      ⟨142, 143, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od3_g0_12 :
    m7ba_07b_odBoxOk 3
      ⟨143, 144, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od3_g0_13 :
    m7ba_07b_odBoxOk 3
      ⟨144, 145, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od3_g0_14 :
    m7ba_07b_odBoxOk 3
      ⟨145, 146, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od3_g0_15 :
    m7ba_07b_odBoxOk 3
      ⟨146, 147, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od3_g0_16 :
    m7ba_07b_odBoxOk 3
      ⟨147, 148, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od3_g0_17 :
    m7ba_07b_odBoxOk 3
      ⟨148, 149, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od3_g0_18 :
    m7ba_07b_odBoxOk 3
      ⟨149, 150, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od3_g0_19 :
    m7ba_07b_odBoxOk 3
      ⟨150, 151, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od3_g0_20 :
    m7ba_07b_odBoxOk 3
      ⟨151, 152, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od3_g0_21 :
    m7ba_07b_odBoxOk 3
      ⟨152, 153, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od3_g0_22 :
    m7ba_07b_odBoxOk 3
      ⟨153, 154, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od3_g0_23 :
    m7ba_07b_odBoxOk 3
      ⟨154, 155, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od3_g0_24 :
    m7ba_07b_odBoxOk 3
      ⟨155, 156, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od3_g0_25 :
    m7ba_07b_odBoxOk 3
      ⟨156, 157, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od3_g0_26 :
    m7ba_07b_odBoxOk 3
      ⟨157, 158, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od3_g0_27 :
    m7ba_07b_odBoxOk 3
      ⟨158, 159, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od3_g0_28 :
    m7ba_07b_odBoxOk 3
      ⟨159, 160, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od3_g0_29 :
    m7ba_07b_odBoxOk 3
      ⟨160, 161, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od3_g0_30 :
    m7ba_07b_odBoxOk 3
      ⟨161, 162, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od3_g0_31 :
    m7ba_07b_odBoxOk 3
      ⟨162, 163, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od3_g0_32 :
    m7ba_07b_odBoxOk 3
      ⟨163, 164, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od3_g0_33 :
    m7ba_07b_odBoxOk 3
      ⟨164, 165, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od3_g0_34 :
    m7ba_07b_odBoxOk 3
      ⟨165, 166, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od3_g0_35 :
    m7ba_07b_odBoxOk 3
      ⟨166, 167, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od3_g0_36 :
    m7ba_07b_odBoxOk 3
      ⟨167, 168, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od3_g0_37 :
    m7ba_07b_odBoxOk 3
      ⟨168, 169, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od3_g0_38 :
    m7ba_07b_odBoxOk 3
      ⟨169, 170, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od3_g0_39 :
    m7ba_07b_odBoxOk 3
      ⟨85, 86, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private def m7ba_07b_od3_g0_boxes : List OddFastBox :=
  [⟨64, 65, 16, 44, 14, 1, true⟩, ⟨65, 66, 16, 44, 15, 1, true⟩, ⟨66, 67, 16, 44, 13, 4, true⟩,
   ⟨134, 135, 32, 44, 11, 1, true⟩, ⟨135, 136, 32, 44, 11, 1, true⟩,
   ⟨136, 137, 32, 44, 11, 1, true⟩, ⟨137, 138, 32, 44, 11, 1, true⟩,
   ⟨138, 139, 32, 44, 11, 1, true⟩, ⟨139, 140, 32, 44, 11, 1, true⟩,
   ⟨140, 141, 32, 44, 11, 1, true⟩, ⟨141, 142, 32, 44, 11, 1, true⟩,
   ⟨142, 143, 32, 44, 11, 1, true⟩, ⟨143, 144, 32, 44, 11, 1, true⟩,
   ⟨144, 145, 32, 44, 12, 1, false⟩, ⟨145, 146, 32, 44, 12, 1, false⟩,
   ⟨146, 147, 32, 44, 12, 1, false⟩, ⟨147, 148, 32, 44, 12, 1, false⟩,
   ⟨148, 149, 32, 44, 12, 1, false⟩, ⟨149, 150, 32, 44, 12, 1, false⟩,
   ⟨150, 151, 32, 44, 12, 1, false⟩, ⟨151, 152, 32, 44, 12, 1, false⟩,
   ⟨152, 153, 32, 44, 13, 1, false⟩, ⟨153, 154, 32, 44, 13, 1, false⟩,
   ⟨154, 155, 32, 44, 13, 1, false⟩, ⟨155, 156, 32, 44, 13, 1, false⟩,
   ⟨156, 157, 32, 44, 14, 1, false⟩, ⟨157, 158, 32, 44, 14, 1, false⟩,
   ⟨158, 159, 32, 44, 14, 1, false⟩, ⟨159, 160, 32, 44, 13, 1, false⟩,
   ⟨160, 161, 32, 43, 13, 1, false⟩, ⟨161, 162, 32, 43, 12, 1, false⟩,
   ⟨162, 163, 32, 43, 12, 1, false⟩, ⟨163, 164, 32, 43, 12, 1, false⟩,
   ⟨164, 165, 32, 43, 11, 1, false⟩, ⟨165, 166, 32, 43, 11, 1, false⟩,
   ⟨166, 167, 32, 43, 11, 1, false⟩, ⟨167, 168, 32, 43, 10, 1, false⟩,
   ⟨168, 169, 32, 43, 10, 1, false⟩, ⟨169, 170, 32, 43, 10, 1, false⟩,
   ⟨85, 86, 16, 43, 12, 1, false⟩]
private theorem m7ba_07b_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7ba_07b_pPos m7ba_07b_pNeg m7ba_07b_pPosCol m7ba_07b_pNegCol
      1024 1027 2655 2660 2000 3 48 1 86 16 64 16 m7ba_07b_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od3_g0_39 <|
  checkOddSegFast_nil (by decide)

private theorem m7ba_07b_od3_g0 :
    OnRect 1024 1027 2655 2660 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7ba_07b_alpha 48 1 3
        64 16 86 16) :=
  m7ba_07b_gOddSeg 3 64 16 (by decide) 86 16 (by decide)
    m7ba_07b_od3_g0_boxes rfl m7ba_07b_od3_g0_ok

private theorem m7ba_07b_od4_g0_0 :
    m7ba_07b_odBoxOk 4
      ⟨1515, 1525, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od4_g0_1 :
    m7ba_07b_odBoxOk 4
      ⟨1525, 1530, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od4_g0_2 :
    m7ba_07b_odBoxOk 4
      ⟨1530, 1535, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od4_g0_3 :
    m7ba_07b_odBoxOk 4
      ⟨1535, 1540, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od4_g0_4 :
    m7ba_07b_odBoxOk 4
      ⟨1540, 1545, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od4_g0_5 :
    m7ba_07b_odBoxOk 4
      ⟨1545, 1550, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od4_g0_6 :
    m7ba_07b_odBoxOk 4
      ⟨1550, 1555, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od4_g0_7 :
    m7ba_07b_odBoxOk 4
      ⟨1555, 1560, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od4_g0_8 :
    m7ba_07b_odBoxOk 4
      ⟨1560, 1565, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od4_g0_9 :
    m7ba_07b_odBoxOk 4
      ⟨1565, 1570, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od4_g0_10 :
    m7ba_07b_odBoxOk 4
      ⟨1570, 1575, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od4_g0_11 :
    m7ba_07b_odBoxOk 4
      ⟨1575, 1580, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od4_g0_12 :
    m7ba_07b_odBoxOk 4
      ⟨790, 795, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od4_g0_13 :
    m7ba_07b_odBoxOk 4
      ⟨1590, 1595, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private def m7ba_07b_od4_g0_boxes : List OddFastBox :=
  [⟨1515, 1525, 256, 43, 11, 1, false⟩, ⟨1525, 1530, 256, 43, 10, 1, false⟩,
   ⟨1530, 1535, 256, 43, 11, 1, false⟩, ⟨1535, 1540, 256, 43, 11, 1, false⟩,
   ⟨1540, 1545, 256, 42, 11, 1, false⟩, ⟨1545, 1550, 256, 42, 12, 1, false⟩,
   ⟨1550, 1555, 256, 42, 12, 1, false⟩, ⟨1555, 1560, 256, 42, 12, 1, false⟩,
   ⟨1560, 1565, 256, 42, 12, 1, false⟩, ⟨1565, 1570, 256, 42, 11, 1, false⟩,
   ⟨1570, 1575, 256, 42, 11, 1, false⟩, ⟨1575, 1580, 256, 42, 11, 1, false⟩,
   ⟨790, 795, 128, 42, 12, 1, false⟩, ⟨1590, 1595, 256, 42, 9, 1, false⟩]
private theorem m7ba_07b_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7ba_07b_pPos m7ba_07b_pNeg m7ba_07b_pPosCol m7ba_07b_pNegCol
      1024 1027 2655 2660 2000 4 48 1 1595 256 1515 256 m7ba_07b_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od4_g0_13 <|
  checkOddSegFast_nil (by decide)

private theorem m7ba_07b_od4_g0 :
    OnRect 1024 1027 2655 2660 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7ba_07b_alpha 48 1 4
        1515 256 1595 256) :=
  m7ba_07b_gOddSeg 4 1515 256 (by decide) 1595 256 (by decide)
    m7ba_07b_od4_g0_boxes rfl m7ba_07b_od4_g0_ok

private theorem m7ba_07b_od5_g0_0 :
    m7ba_07b_odBoxOk 5
      ⟨6955, 6992, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od5_g0_1 :
    m7ba_07b_odBoxOk 5
      ⟨6992, 7029, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od5_g0_2 :
    m7ba_07b_odBoxOk 5
      ⟨7029, 7066, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od5_g0_3 :
    m7ba_07b_odBoxOk 5
      ⟨7066, 7103, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od5_g0_4 :
    m7ba_07b_odBoxOk 5
      ⟨7103, 7140, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od5_g0_5 :
    m7ba_07b_odBoxOk 5
      ⟨7140, 7177, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od5_g0_6 :
    m7ba_07b_odBoxOk 5
      ⟨7177, 7214, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od5_g0_7 :
    m7ba_07b_odBoxOk 5
      ⟨7214, 7251, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od5_g0_8 :
    m7ba_07b_odBoxOk 5
      ⟨7251, 7288, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od5_g0_9 :
    m7ba_07b_odBoxOk 5
      ⟨14576, 14613, 2048, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od5_g0_10 :
    m7ba_07b_odBoxOk 5
      ⟨14613, 14650, 2048, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od5_g0_11 :
    m7ba_07b_odBoxOk 5
      ⟨14650, 14687, 2048, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od5_g0_12 :
    m7ba_07b_odBoxOk 5
      ⟨14687, 14724, 2048, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od5_g0_13 :
    m7ba_07b_odBoxOk 5
      ⟨14724, 14761, 2048, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od5_g0_14 :
    m7ba_07b_odBoxOk 5
      ⟨14761, 14798, 2048, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od5_g0_15 :
    m7ba_07b_odBoxOk 5
      ⟨7399, 7436, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od5_g0_16 :
    m7ba_07b_odBoxOk 5
      ⟨7436, 7473, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od5_g0_17 :
    m7ba_07b_odBoxOk 5
      ⟨7473, 7510, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od5_g0_18 :
    m7ba_07b_odBoxOk 5
      ⟨7510, 7547, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private def m7ba_07b_od5_g0_boxes : List OddFastBox :=
  [⟨6955, 6992, 1024, 42, 10, 1, false⟩, ⟨6992, 7029, 1024, 42, 11, 1, false⟩,
   ⟨7029, 7066, 1024, 42, 11, 1, false⟩, ⟨7066, 7103, 1024, 42, 11, 1, false⟩,
   ⟨7103, 7140, 1024, 42, 11, 1, false⟩, ⟨7140, 7177, 1024, 42, 11, 1, false⟩,
   ⟨7177, 7214, 1024, 41, 12, 1, false⟩, ⟨7214, 7251, 1024, 41, 12, 1, false⟩,
   ⟨7251, 7288, 1024, 41, 14, 1, false⟩, ⟨14576, 14613, 2048, 41, 10, 1, false⟩,
   ⟨14613, 14650, 2048, 41, 10, 1, false⟩, ⟨14650, 14687, 2048, 41, 10, 1, false⟩,
   ⟨14687, 14724, 2048, 41, 10, 1, false⟩, ⟨14724, 14761, 2048, 41, 10, 1, false⟩,
   ⟨14761, 14798, 2048, 41, 10, 1, false⟩, ⟨7399, 7436, 1024, 41, 13, 1, false⟩,
   ⟨7436, 7473, 1024, 41, 12, 1, false⟩, ⟨7473, 7510, 1024, 41, 11, 1, false⟩,
   ⟨7510, 7547, 1024, 41, 11, 1, false⟩]
private theorem m7ba_07b_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7ba_07b_pPos m7ba_07b_pNeg m7ba_07b_pPosCol m7ba_07b_pNegCol
      1024 1027 2655 2660 2000 5 48 1 7547 1024 6955 1024 m7ba_07b_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od5_g0_18 <|
  checkOddSegFast_nil (by decide)

private theorem m7ba_07b_od5_g0 :
    OnRect 1024 1027 2655 2660 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7ba_07b_alpha 48 1 5
        6955 1024 7547 1024) :=
  m7ba_07b_gOddSeg 5 6955 1024 (by decide) 7547 1024 (by decide)
    m7ba_07b_od5_g0_boxes rfl m7ba_07b_od5_g0_ok

private theorem m7ba_07b_od6_g0_0 :
    m7ba_07b_odBoxOk 6
      ⟨3813, 3825, 512, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od6_g0_1 :
    m7ba_07b_odBoxOk 6
      ⟨3825, 3837, 512, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od6_g0_2 :
    m7ba_07b_odBoxOk 6
      ⟨3837, 3849, 512, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_07b_od6_g0_3 :
    m7ba_07b_odBoxOk 6
      ⟨3849, 3861, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private def m7ba_07b_od6_g0_boxes : List OddFastBox :=
  [⟨3813, 3825, 512, 41, 11, 1, true⟩, ⟨3825, 3837, 512, 41, 11, 1, true⟩,
   ⟨3837, 3849, 512, 41, 11, 1, true⟩, ⟨3849, 3861, 512, 41, 11, 1, false⟩]
private theorem m7ba_07b_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7ba_07b_pPos m7ba_07b_pNeg m7ba_07b_pPosCol m7ba_07b_pNegCol
      1024 1027 2655 2660 2000 6 48 1 3861 512 3813 512 m7ba_07b_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_07b_od6_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m7ba_07b_od6_g0 :
    OnRect 1024 1027 2655 2660 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7ba_07b_alpha 48 1 6
        3813 512 3861 512) :=
  m7ba_07b_gOddSeg 6 3813 512 (by decide) 3861 512 (by decide)
    m7ba_07b_od6_g0_boxes rfl m7ba_07b_od6_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
