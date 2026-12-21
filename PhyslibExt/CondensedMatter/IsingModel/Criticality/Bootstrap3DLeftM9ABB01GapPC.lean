/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABB01Core

/-!
# Tile-level gap boxes for `m9abb_01` (windows the parent `pcp090` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m9abb_01_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m9abb_01_m11 m9abb_01_m12 m9abb_01_m22
      m9abb_01_m11Col m9abb_01_m12Col m9abb_01_m22Col
      m9abb_01_hsI m9abb_01_hσI m9abb_01_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 8240 8256 22085 22110 16000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9abb_01_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9abb_01_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m9abb_01_m11 m9abb_01_m12 m9abb_01_m22
    m9abb_01_m11Col m9abb_01_m12Col m9abb_01_m22Col
    (by decide) (by decide) (by decide) m9abb_01_mat_ok
    m9abb_01_m11Col_ok m9abb_01_m12Col_ok m9abb_01_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m9abb_01_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m9abb_01_pPos m9abb_01_pNeg
      m9abb_01_pPosCol m9abb_01_pNegCol
      8240 8256 22085 22110 16000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 8240 8256 22085 22110 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9abb_01_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m9abb_01_δ0I.Mem s35_scale
      (((22085 + 22110 - (8240 + 8256) : ℤ) : ℝ) / ((2 * 16000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m9abb_01_hδI.Mem s35_scale
      (((22110 - 22085 + (8256 - 8240) : ℤ) : ℝ) / ((2 * 16000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9abb_01_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9abb_01_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m9abb_01_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m9abb_01_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9abb_01_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m9abb_01_psi_ok
    m9abb_01_pPosCol_ok m9abb_01_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m9abb_01_od2_g0_0 :
    m9abb_01_odBoxOk 2
      ⟨3873, 3889, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_1 :
    m9abb_01_odBoxOk 2
      ⟨3889, 3905, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_2 :
    m9abb_01_odBoxOk 2
      ⟨3905, 3921, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_3 :
    m9abb_01_odBoxOk 2
      ⟨3921, 3937, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_4 :
    m9abb_01_odBoxOk 2
      ⟨3937, 3953, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_5 :
    m9abb_01_odBoxOk 2
      ⟨3953, 3969, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_6 :
    m9abb_01_odBoxOk 2
      ⟨3969, 3985, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_7 :
    m9abb_01_odBoxOk 2
      ⟨3985, 4001, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_8 :
    m9abb_01_odBoxOk 2
      ⟨4001, 4017, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_9 :
    m9abb_01_odBoxOk 2
      ⟨4017, 4033, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_10 :
    m9abb_01_odBoxOk 2
      ⟨4033, 4049, 1024, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_11 :
    m9abb_01_odBoxOk 2
      ⟨4049, 4057, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_12 :
    m9abb_01_odBoxOk 2
      ⟨4057, 4065, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_13 :
    m9abb_01_odBoxOk 2
      ⟨4065, 4073, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_14 :
    m9abb_01_odBoxOk 2
      ⟨4073, 4081, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_15 :
    m9abb_01_odBoxOk 2
      ⟨4081, 4089, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_16 :
    m9abb_01_odBoxOk 2
      ⟨4089, 4097, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_17 :
    m9abb_01_odBoxOk 2
      ⟨4097, 4105, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_18 :
    m9abb_01_odBoxOk 2
      ⟨4105, 4113, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_19 :
    m9abb_01_odBoxOk 2
      ⟨4113, 4121, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_20 :
    m9abb_01_odBoxOk 2
      ⟨4121, 4129, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_21 :
    m9abb_01_odBoxOk 2
      ⟨4129, 4137, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_22 :
    m9abb_01_odBoxOk 2
      ⟨4137, 4145, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_23 :
    m9abb_01_odBoxOk 2
      ⟨4145, 4153, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_24 :
    m9abb_01_odBoxOk 2
      ⟨4153, 4161, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_25 :
    m9abb_01_odBoxOk 2
      ⟨4161, 4169, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_26 :
    m9abb_01_odBoxOk 2
      ⟨4169, 4177, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_27 :
    m9abb_01_odBoxOk 2
      ⟨4177, 4185, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_28 :
    m9abb_01_odBoxOk 2
      ⟨4185, 4193, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_29 :
    m9abb_01_odBoxOk 2
      ⟨4193, 4209, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_30 :
    m9abb_01_odBoxOk 2
      ⟨4209, 4225, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_31 :
    m9abb_01_odBoxOk 2
      ⟨4225, 4241, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_32 :
    m9abb_01_odBoxOk 2
      ⟨4241, 4257, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_33 :
    m9abb_01_odBoxOk 2
      ⟨4257, 4273, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_34 :
    m9abb_01_odBoxOk 2
      ⟨4273, 4289, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_35 :
    m9abb_01_odBoxOk 2
      ⟨4289, 4305, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_36 :
    m9abb_01_odBoxOk 2
      ⟨4305, 4321, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_37 :
    m9abb_01_odBoxOk 2
      ⟨4321, 4337, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_38 :
    m9abb_01_odBoxOk 2
      ⟨4337, 4353, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_39 :
    m9abb_01_odBoxOk 2
      ⟨4353, 4369, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_40 :
    m9abb_01_odBoxOk 2
      ⟨4369, 4385, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_41 :
    m9abb_01_odBoxOk 2
      ⟨4385, 4401, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_42 :
    m9abb_01_odBoxOk 2
      ⟨4401, 4417, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_43 :
    m9abb_01_odBoxOk 2
      ⟨4417, 4433, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_44 :
    m9abb_01_odBoxOk 2
      ⟨4433, 4449, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_45 :
    m9abb_01_odBoxOk 2
      ⟨4449, 4465, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_46 :
    m9abb_01_odBoxOk 2
      ⟨4465, 4481, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_47 :
    m9abb_01_odBoxOk 2
      ⟨4481, 4497, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_48 :
    m9abb_01_odBoxOk 2
      ⟨4497, 4513, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_49 :
    m9abb_01_odBoxOk 2
      ⟨4513, 4529, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_50 :
    m9abb_01_odBoxOk 2
      ⟨4529, 4545, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_51 :
    m9abb_01_odBoxOk 2
      ⟨4545, 4561, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_52 :
    m9abb_01_odBoxOk 2
      ⟨4561, 4577, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_53 :
    m9abb_01_odBoxOk 2
      ⟨4577, 4593, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_54 :
    m9abb_01_odBoxOk 2
      ⟨4593, 4609, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_55 :
    m9abb_01_odBoxOk 2
      ⟨4609, 4625, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_56 :
    m9abb_01_odBoxOk 2
      ⟨4625, 4641, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_57 :
    m9abb_01_odBoxOk 2
      ⟨4641, 4657, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_58 :
    m9abb_01_odBoxOk 2
      ⟨4657, 4673, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_59 :
    m9abb_01_odBoxOk 2
      ⟨4673, 4689, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_60 :
    m9abb_01_odBoxOk 2
      ⟨4689, 4705, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_61 :
    m9abb_01_odBoxOk 2
      ⟨4705, 4721, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_62 :
    m9abb_01_odBoxOk 2
      ⟨4721, 4737, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_63 :
    m9abb_01_odBoxOk 2
      ⟨4737, 4753, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_64 :
    m9abb_01_odBoxOk 2
      ⟨4753, 4769, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_65 :
    m9abb_01_odBoxOk 2
      ⟨4769, 4785, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_66 :
    m9abb_01_odBoxOk 2
      ⟨4785, 4801, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_67 :
    m9abb_01_odBoxOk 2
      ⟨4801, 4817, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_68 :
    m9abb_01_odBoxOk 2
      ⟨4817, 4833, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_69 :
    m9abb_01_odBoxOk 2
      ⟨4833, 4849, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_70 :
    m9abb_01_odBoxOk 2
      ⟨4849, 4865, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_71 :
    m9abb_01_odBoxOk 2
      ⟨4865, 4881, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_72 :
    m9abb_01_odBoxOk 2
      ⟨4881, 4897, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_73 :
    m9abb_01_odBoxOk 2
      ⟨4897, 4913, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_74 :
    m9abb_01_odBoxOk 2
      ⟨4913, 4929, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_75 :
    m9abb_01_odBoxOk 2
      ⟨4929, 4945, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_76 :
    m9abb_01_odBoxOk 2
      ⟨4945, 4961, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_77 :
    m9abb_01_odBoxOk 2
      ⟨4961, 4977, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_78 :
    m9abb_01_odBoxOk 2
      ⟨4977, 4993, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_79 :
    m9abb_01_odBoxOk 2
      ⟨4993, 5009, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_80 :
    m9abb_01_odBoxOk 2
      ⟨5009, 5025, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_81 :
    m9abb_01_odBoxOk 2
      ⟨5025, 5041, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_82 :
    m9abb_01_odBoxOk 2
      ⟨5041, 5057, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_83 :
    m9abb_01_odBoxOk 2
      ⟨5057, 5073, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_84 :
    m9abb_01_odBoxOk 2
      ⟨5073, 5089, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_85 :
    m9abb_01_odBoxOk 2
      ⟨5089, 5105, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_86 :
    m9abb_01_odBoxOk 2
      ⟨5105, 5121, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_87 :
    m9abb_01_odBoxOk 2
      ⟨5121, 5137, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_88 :
    m9abb_01_odBoxOk 2
      ⟨5137, 5153, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_89 :
    m9abb_01_odBoxOk 2
      ⟨5153, 5169, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_90 :
    m9abb_01_odBoxOk 2
      ⟨5169, 5185, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_91 :
    m9abb_01_odBoxOk 2
      ⟨5185, 5201, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_92 :
    m9abb_01_odBoxOk 2
      ⟨5201, 5217, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_93 :
    m9abb_01_odBoxOk 2
      ⟨5217, 5233, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_94 :
    m9abb_01_odBoxOk 2
      ⟨5233, 5249, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_95 :
    m9abb_01_odBoxOk 2
      ⟨5249, 5265, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_96 :
    m9abb_01_odBoxOk 2
      ⟨5265, 5281, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_97 :
    m9abb_01_odBoxOk 2
      ⟨5281, 5297, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_98 :
    m9abb_01_odBoxOk 2
      ⟨5297, 5313, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_99 :
    m9abb_01_odBoxOk 2
      ⟨5313, 5329, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_100 :
    m9abb_01_odBoxOk 2
      ⟨5329, 5345, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_101 :
    m9abb_01_odBoxOk 2
      ⟨5345, 5361, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_102 :
    m9abb_01_odBoxOk 2
      ⟨5361, 5377, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_103 :
    m9abb_01_odBoxOk 2
      ⟨5377, 5393, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_104 :
    m9abb_01_odBoxOk 2
      ⟨5393, 5409, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_105 :
    m9abb_01_odBoxOk 2
      ⟨5409, 5425, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_106 :
    m9abb_01_odBoxOk 2
      ⟨5425, 5441, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_107 :
    m9abb_01_odBoxOk 2
      ⟨5441, 5457, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_108 :
    m9abb_01_odBoxOk 2
      ⟨5457, 5473, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_109 :
    m9abb_01_odBoxOk 2
      ⟨5473, 5489, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_110 :
    m9abb_01_odBoxOk 2
      ⟨5489, 5505, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_111 :
    m9abb_01_odBoxOk 2
      ⟨5505, 5521, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_112 :
    m9abb_01_odBoxOk 2
      ⟨5521, 5537, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_113 :
    m9abb_01_odBoxOk 2
      ⟨5537, 5553, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_114 :
    m9abb_01_odBoxOk 2
      ⟨5553, 5569, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_115 :
    m9abb_01_odBoxOk 2
      ⟨5569, 5585, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_116 :
    m9abb_01_odBoxOk 2
      ⟨5585, 5601, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_117 :
    m9abb_01_odBoxOk 2
      ⟨5601, 5617, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_118 :
    m9abb_01_odBoxOk 2
      ⟨5617, 5633, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_119 :
    m9abb_01_odBoxOk 2
      ⟨5633, 5649, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_120 :
    m9abb_01_odBoxOk 2
      ⟨5649, 5665, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_121 :
    m9abb_01_odBoxOk 2
      ⟨5665, 5681, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_122 :
    m9abb_01_odBoxOk 2
      ⟨5681, 5697, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_123 :
    m9abb_01_odBoxOk 2
      ⟨5697, 5713, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_124 :
    m9abb_01_odBoxOk 2
      ⟨5713, 5729, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_125 :
    m9abb_01_odBoxOk 2
      ⟨5729, 5745, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_126 :
    m9abb_01_odBoxOk 2
      ⟨5745, 5761, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_127 :
    m9abb_01_odBoxOk 2
      ⟨5761, 5777, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_128 :
    m9abb_01_odBoxOk 2
      ⟨5777, 5793, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_129 :
    m9abb_01_odBoxOk 2
      ⟨5793, 5809, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_130 :
    m9abb_01_odBoxOk 2
      ⟨5809, 5825, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od2_g0_131 :
    m9abb_01_odBoxOk 2
      ⟨5825, 5841, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private def m9abb_01_od2_g0_boxes_c0 : List OddFastBox :=
  [⟨3873, 3889, 1024, 45, 13, 1, false⟩, ⟨3889, 3905, 1024, 45, 13, 1, false⟩,
   ⟨3905, 3921, 1024, 45, 13, 1, false⟩, ⟨3921, 3937, 1024, 45, 13, 1, false⟩,
   ⟨3937, 3953, 1024, 45, 13, 1, false⟩, ⟨3953, 3969, 1024, 45, 14, 1, false⟩,
   ⟨3969, 3985, 1024, 45, 14, 1, false⟩, ⟨3985, 4001, 1024, 45, 15, 1, false⟩,
   ⟨4001, 4017, 1024, 45, 15, 1, false⟩, ⟨4017, 4033, 1024, 45, 15, 1, false⟩,
   ⟨4033, 4049, 1024, 45, 16, 1, false⟩, ⟨4049, 4057, 1024, 45, 14, 1, false⟩,
   ⟨4057, 4065, 1024, 45, 14, 1, false⟩, ⟨4065, 4073, 1024, 45, 14, 1, false⟩,
   ⟨4073, 4081, 1024, 45, 14, 1, false⟩, ⟨4081, 4089, 1024, 45, 14, 1, false⟩,
   ⟨4089, 4097, 1024, 45, 14, 1, false⟩, ⟨4097, 4105, 1024, 44, 14, 1, false⟩,
   ⟨4105, 4113, 1024, 44, 14, 1, false⟩, ⟨4113, 4121, 1024, 44, 14, 1, false⟩,
   ⟨4121, 4129, 1024, 44, 14, 1, false⟩, ⟨4129, 4137, 1024, 44, 14, 1, false⟩,
   ⟨4137, 4145, 1024, 44, 14, 1, false⟩, ⟨4145, 4153, 1024, 44, 14, 1, false⟩,
   ⟨4153, 4161, 1024, 44, 14, 1, false⟩, ⟨4161, 4169, 1024, 44, 14, 1, false⟩,
   ⟨4169, 4177, 1024, 44, 14, 1, false⟩, ⟨4177, 4185, 1024, 44, 14, 1, false⟩,
   ⟨4185, 4193, 1024, 44, 14, 1, false⟩, ⟨4193, 4209, 1024, 44, 16, 1, false⟩,
   ⟨4209, 4225, 1024, 44, 16, 1, false⟩, ⟨4225, 4241, 1024, 44, 15, 1, false⟩,
   ⟨4241, 4257, 1024, 44, 15, 1, false⟩, ⟨4257, 4273, 1024, 44, 15, 1, false⟩,
   ⟨4273, 4289, 1024, 44, 15, 1, false⟩, ⟨4289, 4305, 1024, 44, 14, 1, false⟩,
   ⟨4305, 4321, 1024, 44, 14, 1, false⟩, ⟨4321, 4337, 1024, 44, 14, 1, false⟩,
   ⟨4337, 4353, 1024, 44, 14, 1, false⟩, ⟨4353, 4369, 1024, 44, 14, 1, false⟩,
   ⟨4369, 4385, 1024, 44, 14, 1, false⟩, ⟨4385, 4401, 1024, 44, 14, 1, false⟩,
   ⟨4401, 4417, 1024, 44, 14, 1, false⟩, ⟨4417, 4433, 1024, 44, 13, 1, false⟩,
   ⟨4433, 4449, 1024, 44, 13, 1, false⟩, ⟨4449, 4465, 1024, 44, 13, 1, false⟩,
   ⟨4465, 4481, 1024, 44, 13, 1, false⟩, ⟨4481, 4497, 1024, 44, 13, 1, false⟩,
   ⟨4497, 4513, 1024, 44, 13, 1, false⟩, ⟨4513, 4529, 1024, 44, 13, 1, false⟩,
   ⟨4529, 4545, 1024, 44, 13, 1, false⟩, ⟨4545, 4561, 1024, 44, 13, 1, false⟩,
   ⟨4561, 4577, 1024, 44, 13, 1, false⟩, ⟨4577, 4593, 1024, 44, 13, 1, false⟩,
   ⟨4593, 4609, 1024, 44, 13, 1, false⟩, ⟨4609, 4625, 1024, 44, 13, 1, false⟩,
   ⟨4625, 4641, 1024, 44, 13, 1, false⟩, ⟨4641, 4657, 1024, 44, 13, 1, false⟩,
   ⟨4657, 4673, 1024, 44, 13, 1, false⟩, ⟨4673, 4689, 1024, 44, 13, 1, false⟩]
private def m9abb_01_od2_g0_boxes_c1 : List OddFastBox :=
  [⟨4689, 4705, 1024, 44, 13, 1, false⟩, ⟨4705, 4721, 1024, 44, 13, 1, false⟩,
   ⟨4721, 4737, 1024, 44, 13, 1, false⟩, ⟨4737, 4753, 1024, 44, 13, 1, false⟩,
   ⟨4753, 4769, 1024, 44, 13, 1, false⟩, ⟨4769, 4785, 1024, 44, 13, 1, false⟩,
   ⟨4785, 4801, 1024, 44, 13, 1, false⟩, ⟨4801, 4817, 1024, 44, 13, 1, false⟩,
   ⟨4817, 4833, 1024, 44, 13, 1, false⟩, ⟨4833, 4849, 1024, 44, 13, 1, false⟩,
   ⟨4849, 4865, 1024, 44, 13, 1, false⟩, ⟨4865, 4881, 1024, 44, 13, 1, false⟩,
   ⟨4881, 4897, 1024, 44, 13, 1, false⟩, ⟨4897, 4913, 1024, 44, 13, 1, false⟩,
   ⟨4913, 4929, 1024, 44, 13, 1, false⟩, ⟨4929, 4945, 1024, 44, 13, 1, false⟩,
   ⟨4945, 4961, 1024, 44, 13, 1, false⟩, ⟨4961, 4977, 1024, 44, 13, 1, false⟩,
   ⟨4977, 4993, 1024, 44, 13, 1, false⟩, ⟨4993, 5009, 1024, 44, 13, 1, false⟩,
   ⟨5009, 5025, 1024, 44, 13, 1, false⟩, ⟨5025, 5041, 1024, 44, 13, 1, false⟩,
   ⟨5041, 5057, 1024, 44, 13, 1, false⟩, ⟨5057, 5073, 1024, 44, 13, 1, false⟩,
   ⟨5073, 5089, 1024, 44, 13, 1, false⟩, ⟨5089, 5105, 1024, 44, 13, 1, false⟩,
   ⟨5105, 5121, 1024, 44, 13, 1, false⟩, ⟨5121, 5137, 1024, 43, 13, 1, false⟩,
   ⟨5137, 5153, 1024, 43, 13, 1, false⟩, ⟨5153, 5169, 1024, 43, 13, 1, false⟩,
   ⟨5169, 5185, 1024, 43, 13, 1, false⟩, ⟨5185, 5201, 1024, 43, 13, 1, false⟩,
   ⟨5201, 5217, 1024, 43, 13, 1, false⟩, ⟨5217, 5233, 1024, 43, 13, 1, false⟩,
   ⟨5233, 5249, 1024, 43, 13, 1, false⟩, ⟨5249, 5265, 1024, 43, 13, 1, false⟩,
   ⟨5265, 5281, 1024, 43, 13, 1, false⟩, ⟨5281, 5297, 1024, 43, 13, 1, false⟩,
   ⟨5297, 5313, 1024, 43, 13, 1, false⟩, ⟨5313, 5329, 1024, 43, 13, 1, false⟩,
   ⟨5329, 5345, 1024, 43, 13, 1, false⟩, ⟨5345, 5361, 1024, 43, 13, 1, false⟩,
   ⟨5361, 5377, 1024, 43, 13, 1, false⟩, ⟨5377, 5393, 1024, 43, 13, 1, false⟩,
   ⟨5393, 5409, 1024, 43, 13, 1, false⟩, ⟨5409, 5425, 1024, 43, 13, 1, false⟩,
   ⟨5425, 5441, 1024, 43, 13, 1, false⟩, ⟨5441, 5457, 1024, 43, 13, 1, false⟩,
   ⟨5457, 5473, 1024, 43, 13, 1, false⟩, ⟨5473, 5489, 1024, 43, 13, 1, false⟩,
   ⟨5489, 5505, 1024, 43, 13, 1, false⟩, ⟨5505, 5521, 1024, 43, 13, 1, false⟩,
   ⟨5521, 5537, 1024, 43, 12, 1, false⟩, ⟨5537, 5553, 1024, 43, 12, 1, false⟩,
   ⟨5553, 5569, 1024, 43, 12, 1, false⟩, ⟨5569, 5585, 1024, 43, 12, 1, false⟩,
   ⟨5585, 5601, 1024, 43, 12, 1, false⟩, ⟨5601, 5617, 1024, 43, 12, 1, false⟩,
   ⟨5617, 5633, 1024, 43, 12, 1, false⟩, ⟨5633, 5649, 1024, 43, 12, 1, false⟩]
private def m9abb_01_od2_g0_boxes_c2 : List OddFastBox :=
  [⟨5649, 5665, 1024, 43, 12, 1, false⟩, ⟨5665, 5681, 1024, 43, 12, 1, false⟩,
   ⟨5681, 5697, 1024, 43, 12, 1, false⟩, ⟨5697, 5713, 1024, 43, 12, 1, false⟩,
   ⟨5713, 5729, 1024, 43, 12, 1, false⟩, ⟨5729, 5745, 1024, 43, 12, 1, false⟩,
   ⟨5745, 5761, 1024, 43, 12, 1, false⟩, ⟨5761, 5777, 1024, 43, 12, 1, false⟩,
   ⟨5777, 5793, 1024, 43, 12, 1, false⟩, ⟨5793, 5809, 1024, 43, 12, 1, false⟩,
   ⟨5809, 5825, 1024, 43, 12, 1, false⟩, ⟨5825, 5841, 1024, 43, 12, 1, false⟩]
private def m9abb_01_od2_g0_boxes : List OddFastBox :=
  m9abb_01_od2_g0_boxes_c0 ++ m9abb_01_od2_g0_boxes_c1 ++ m9abb_01_od2_g0_boxes_c2
private theorem m9abb_01_od2_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9abb_01_pPos m9abb_01_pNeg m9abb_01_pPosCol m9abb_01_pNegCol
      8240 8256 22085 22110 16000 2 48 1 5841 1024
      4689 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9abb_01_pPos m9abb_01_pNeg m9abb_01_pPosCol m9abb_01_pNegCol
      8240 8256 22085 22110 16000 2 48 1 5841 1024
      3873 1024 (m9abb_01_od2_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_59 <|
  hr
private theorem m9abb_01_od2_g0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9abb_01_pPos m9abb_01_pNeg m9abb_01_pPosCol m9abb_01_pNegCol
      8240 8256 22085 22110 16000 2 48 1 5841 1024
      5649 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9abb_01_pPos m9abb_01_pNeg m9abb_01_pPosCol m9abb_01_pNegCol
      8240 8256 22085 22110 16000 2 48 1 5841 1024
      4689 1024 (m9abb_01_od2_g0_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_83 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_84 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_85 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_86 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_87 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_88 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_89 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_90 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_91 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_92 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_93 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_94 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_95 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_96 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_97 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_98 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_99 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_100 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_101 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_102 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_103 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_104 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_105 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_106 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_107 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_108 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_109 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_110 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_111 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_112 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_113 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_114 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_115 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_116 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_117 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_118 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_119 <|
  hr
private theorem m9abb_01_od2_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9abb_01_pPos m9abb_01_pNeg m9abb_01_pPosCol m9abb_01_pNegCol
      8240 8256 22085 22110 16000 2 48 1 5841 1024
      5649 1024 m9abb_01_od2_g0_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_120 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_121 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_122 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_123 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_124 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_125 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_126 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_127 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_128 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_129 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_130 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od2_g0_131 <|
  checkOddSegFast_nil (by decide)
private theorem m9abb_01_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9abb_01_pPos m9abb_01_pNeg m9abb_01_pPosCol m9abb_01_pNegCol
      8240 8256 22085 22110 16000 2 48 1 5841 1024
      3873 1024 m9abb_01_od2_g0_boxes = true :=
  m9abb_01_od2_g0_ok_s0 <|
  m9abb_01_od2_g0_ok_s1 <|
  m9abb_01_od2_g0_ok_last

private theorem m9abb_01_od2_g0 :
    OnRect 8240 8256 22085 22110 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9abb_01_alpha 48 1 2
        3873 1024 5841 1024) :=
  m9abb_01_gOddSeg 2 3873 1024 (by decide) 5841 1024 (by decide)
    m9abb_01_od2_g0_boxes rfl m9abb_01_od2_g0_ok

private theorem m9abb_01_od3_g0_0 :
    m9abb_01_odBoxOk 3
      ⟨256, 257, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
private def m9abb_01_od3_g0_boxes : List OddFastBox :=
  [⟨256, 257, 64, 44, 15, 4, true⟩]
private theorem m9abb_01_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9abb_01_pPos m9abb_01_pNeg m9abb_01_pPosCol m9abb_01_pNegCol
      8240 8256 22085 22110 16000 3 48 1 257 64 256 64 m9abb_01_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m9abb_01_od3_g0 :
    OnRect 8240 8256 22085 22110 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9abb_01_alpha 48 1 3
        256 64 257 64) :=
  m9abb_01_gOddSeg 3 256 64 (by decide) 257 64 (by decide)
    m9abb_01_od3_g0_boxes rfl m9abb_01_od3_g0_ok

private theorem m9abb_01_od3_g1_0 :
    m9abb_01_odBoxOk 3
      ⟨1127, 1131, 256, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_1 :
    m9abb_01_odBoxOk 3
      ⟨1131, 1135, 256, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_2 :
    m9abb_01_odBoxOk 3
      ⟨1135, 1139, 256, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_3 :
    m9abb_01_odBoxOk 3
      ⟨1139, 1143, 256, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_4 :
    m9abb_01_odBoxOk 3
      ⟨1143, 1147, 256, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_5 :
    m9abb_01_odBoxOk 3
      ⟨1147, 1151, 256, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_6 :
    m9abb_01_odBoxOk 3
      ⟨1151, 1155, 256, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_7 :
    m9abb_01_odBoxOk 3
      ⟨1155, 1157, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_8 :
    m9abb_01_odBoxOk 3
      ⟨1157, 1159, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_9 :
    m9abb_01_odBoxOk 3
      ⟨1159, 1161, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_10 :
    m9abb_01_odBoxOk 3
      ⟨1161, 1163, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_11 :
    m9abb_01_odBoxOk 3
      ⟨1163, 1165, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_12 :
    m9abb_01_odBoxOk 3
      ⟨1165, 1166, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_13 :
    m9abb_01_odBoxOk 3
      ⟨1166, 1167, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_14 :
    m9abb_01_odBoxOk 3
      ⟨1167, 1168, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_15 :
    m9abb_01_odBoxOk 3
      ⟨1168, 1169, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_16 :
    m9abb_01_odBoxOk 3
      ⟨1169, 1170, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_17 :
    m9abb_01_odBoxOk 3
      ⟨1170, 1171, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_18 :
    m9abb_01_odBoxOk 3
      ⟨1171, 1172, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_19 :
    m9abb_01_odBoxOk 3
      ⟨1172, 1173, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_20 :
    m9abb_01_odBoxOk 3
      ⟨1173, 1174, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_21 :
    m9abb_01_odBoxOk 3
      ⟨1174, 1175, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_22 :
    m9abb_01_odBoxOk 3
      ⟨1175, 1176, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_23 :
    m9abb_01_odBoxOk 3
      ⟨1176, 1177, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_24 :
    m9abb_01_odBoxOk 3
      ⟨1177, 1178, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_25 :
    m9abb_01_odBoxOk 3
      ⟨1178, 1179, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_26 :
    m9abb_01_odBoxOk 3
      ⟨1179, 1181, 256, 44, 18, 2, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_27 :
    m9abb_01_odBoxOk 3
      ⟨1181, 1183, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_28 :
    m9abb_01_odBoxOk 3
      ⟨1183, 1185, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_29 :
    m9abb_01_odBoxOk 3
      ⟨1185, 1187, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_30 :
    m9abb_01_odBoxOk 3
      ⟨1187, 1189, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_31 :
    m9abb_01_odBoxOk 3
      ⟨1189, 1191, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_32 :
    m9abb_01_odBoxOk 3
      ⟨1191, 1193, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_33 :
    m9abb_01_odBoxOk 3
      ⟨1193, 1195, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_34 :
    m9abb_01_odBoxOk 3
      ⟨1195, 1197, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_35 :
    m9abb_01_odBoxOk 3
      ⟨1197, 1199, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_36 :
    m9abb_01_odBoxOk 3
      ⟨1199, 1201, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_37 :
    m9abb_01_odBoxOk 3
      ⟨1201, 1203, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_38 :
    m9abb_01_odBoxOk 3
      ⟨1203, 1205, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_39 :
    m9abb_01_odBoxOk 3
      ⟨1205, 1207, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_40 :
    m9abb_01_odBoxOk 3
      ⟨1207, 1209, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_41 :
    m9abb_01_odBoxOk 3
      ⟨1209, 1211, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_42 :
    m9abb_01_odBoxOk 3
      ⟨1211, 1213, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_43 :
    m9abb_01_odBoxOk 3
      ⟨1213, 1217, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_44 :
    m9abb_01_odBoxOk 3
      ⟨1217, 1221, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_45 :
    m9abb_01_odBoxOk 3
      ⟨1221, 1225, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_46 :
    m9abb_01_odBoxOk 3
      ⟨1225, 1229, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_47 :
    m9abb_01_odBoxOk 3
      ⟨1229, 1233, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_48 :
    m9abb_01_odBoxOk 3
      ⟨1233, 1237, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_49 :
    m9abb_01_odBoxOk 3
      ⟨1237, 1241, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_50 :
    m9abb_01_odBoxOk 3
      ⟨1241, 1245, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_51 :
    m9abb_01_odBoxOk 3
      ⟨1245, 1249, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_52 :
    m9abb_01_odBoxOk 3
      ⟨1249, 1253, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_53 :
    m9abb_01_odBoxOk 3
      ⟨1253, 1257, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_54 :
    m9abb_01_odBoxOk 3
      ⟨1257, 1261, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_55 :
    m9abb_01_odBoxOk 3
      ⟨1261, 1265, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_56 :
    m9abb_01_odBoxOk 3
      ⟨1265, 1269, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g1_57 :
    m9abb_01_odBoxOk 3
      ⟨1269, 1275, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private def m9abb_01_od3_g1_boxes : List OddFastBox :=
  [⟨1127, 1131, 256, 44, 13, 1, true⟩, ⟨1131, 1135, 256, 44, 14, 1, true⟩,
   ⟨1135, 1139, 256, 44, 14, 1, true⟩, ⟨1139, 1143, 256, 44, 14, 1, true⟩,
   ⟨1143, 1147, 256, 44, 14, 1, true⟩, ⟨1147, 1151, 256, 44, 15, 1, true⟩,
   ⟨1151, 1155, 256, 44, 16, 1, true⟩, ⟨1155, 1157, 256, 44, 15, 1, false⟩,
   ⟨1157, 1159, 256, 44, 15, 1, false⟩, ⟨1159, 1161, 256, 44, 15, 1, false⟩,
   ⟨1161, 1163, 256, 44, 16, 1, false⟩, ⟨1163, 1165, 256, 44, 16, 1, false⟩,
   ⟨1165, 1166, 256, 50, 14, 1, false⟩, ⟨1166, 1167, 256, 50, 15, 1, false⟩,
   ⟨1167, 1168, 256, 50, 15, 1, false⟩, ⟨1168, 1169, 256, 50, 15, 1, false⟩,
   ⟨1169, 1170, 256, 50, 15, 1, false⟩, ⟨1170, 1171, 256, 50, 15, 1, false⟩,
   ⟨1171, 1172, 256, 50, 15, 1, false⟩, ⟨1172, 1173, 256, 50, 15, 1, false⟩,
   ⟨1173, 1174, 256, 50, 15, 1, false⟩, ⟨1174, 1175, 256, 50, 15, 1, false⟩,
   ⟨1175, 1176, 256, 50, 15, 1, false⟩, ⟨1176, 1177, 256, 50, 15, 1, false⟩,
   ⟨1177, 1178, 256, 50, 15, 1, false⟩, ⟨1178, 1179, 256, 50, 15, 1, false⟩,
   ⟨1179, 1181, 256, 44, 18, 2, false⟩, ⟨1181, 1183, 256, 44, 17, 1, false⟩,
   ⟨1183, 1185, 256, 44, 16, 1, false⟩, ⟨1185, 1187, 256, 44, 16, 1, false⟩,
   ⟨1187, 1189, 256, 44, 15, 1, false⟩, ⟨1189, 1191, 256, 44, 15, 1, false⟩,
   ⟨1191, 1193, 256, 44, 15, 1, false⟩, ⟨1193, 1195, 256, 44, 14, 1, false⟩,
   ⟨1195, 1197, 256, 44, 14, 1, false⟩, ⟨1197, 1199, 256, 44, 14, 1, false⟩,
   ⟨1199, 1201, 256, 44, 14, 1, false⟩, ⟨1201, 1203, 256, 44, 14, 1, false⟩,
   ⟨1203, 1205, 256, 44, 14, 1, false⟩, ⟨1205, 1207, 256, 44, 14, 1, false⟩,
   ⟨1207, 1209, 256, 44, 14, 1, false⟩, ⟨1209, 1211, 256, 44, 14, 1, false⟩,
   ⟨1211, 1213, 256, 44, 13, 1, false⟩, ⟨1213, 1217, 256, 44, 16, 1, false⟩,
   ⟨1217, 1221, 256, 44, 15, 1, false⟩, ⟨1221, 1225, 256, 44, 14, 1, false⟩,
   ⟨1225, 1229, 256, 44, 14, 1, false⟩, ⟨1229, 1233, 256, 44, 14, 1, false⟩,
   ⟨1233, 1237, 256, 44, 14, 1, false⟩, ⟨1237, 1241, 256, 44, 13, 1, false⟩,
   ⟨1241, 1245, 256, 44, 13, 1, false⟩, ⟨1245, 1249, 256, 44, 13, 1, false⟩,
   ⟨1249, 1253, 256, 44, 13, 1, false⟩, ⟨1253, 1257, 256, 44, 13, 1, false⟩,
   ⟨1257, 1261, 256, 44, 13, 1, false⟩, ⟨1261, 1265, 256, 44, 13, 1, false⟩,
   ⟨1265, 1269, 256, 44, 13, 1, false⟩, ⟨1269, 1275, 256, 44, 15, 1, false⟩]
private theorem m9abb_01_od3_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9abb_01_pPos m9abb_01_pNeg m9abb_01_pPosCol m9abb_01_pNegCol
      8240 8256 22085 22110 16000 3 48 1 1275 256 1127 256 m9abb_01_od3_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_55 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_56 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g1_57 <|
  checkOddSegFast_nil (by decide)

private theorem m9abb_01_od3_g1 :
    OnRect 8240 8256 22085 22110 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9abb_01_alpha 48 1 3
        1127 256 1275 256) :=
  m9abb_01_gOddSeg 3 1127 256 (by decide) 1275 256 (by decide)
    m9abb_01_od3_g1_boxes rfl m9abb_01_od3_g1_ok

private theorem m9abb_01_od3_g2_0 :
    m9abb_01_odBoxOk 3
      ⟨5202, 5225, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g2_1 :
    m9abb_01_odBoxOk 3
      ⟨5225, 5248, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g2_2 :
    m9abb_01_odBoxOk 3
      ⟨5248, 5271, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g2_3 :
    m9abb_01_odBoxOk 3
      ⟨5271, 5294, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g2_4 :
    m9abb_01_odBoxOk 3
      ⟨5294, 5317, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g2_5 :
    m9abb_01_odBoxOk 3
      ⟨5317, 5340, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g2_6 :
    m9abb_01_odBoxOk 3
      ⟨5340, 5363, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g2_7 :
    m9abb_01_odBoxOk 3
      ⟨5363, 5386, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g2_8 :
    m9abb_01_odBoxOk 3
      ⟨5386, 5409, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g2_9 :
    m9abb_01_odBoxOk 3
      ⟨5409, 5432, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g2_10 :
    m9abb_01_odBoxOk 3
      ⟨5432, 5455, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g2_11 :
    m9abb_01_odBoxOk 3
      ⟨5455, 5478, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g2_12 :
    m9abb_01_odBoxOk 3
      ⟨5478, 5501, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g2_13 :
    m9abb_01_odBoxOk 3
      ⟨5501, 5524, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g2_14 :
    m9abb_01_odBoxOk 3
      ⟨5524, 5547, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od3_g2_15 :
    m9abb_01_odBoxOk 3
      ⟨5547, 5570, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private def m9abb_01_od3_g2_boxes : List OddFastBox :=
  [⟨5202, 5225, 1024, 43, 14, 1, false⟩, ⟨5225, 5248, 1024, 43, 14, 1, false⟩,
   ⟨5248, 5271, 1024, 43, 14, 1, false⟩, ⟨5271, 5294, 1024, 43, 14, 1, false⟩,
   ⟨5294, 5317, 1024, 43, 14, 1, false⟩, ⟨5317, 5340, 1024, 43, 14, 1, false⟩,
   ⟨5340, 5363, 1024, 43, 14, 1, false⟩, ⟨5363, 5386, 1024, 43, 14, 1, false⟩,
   ⟨5386, 5409, 1024, 43, 14, 1, false⟩, ⟨5409, 5432, 1024, 43, 14, 1, false⟩,
   ⟨5432, 5455, 1024, 43, 14, 1, false⟩, ⟨5455, 5478, 1024, 43, 14, 1, false⟩,
   ⟨5478, 5501, 1024, 43, 14, 1, false⟩, ⟨5501, 5524, 1024, 43, 14, 1, false⟩,
   ⟨5524, 5547, 1024, 43, 14, 1, false⟩, ⟨5547, 5570, 1024, 43, 14, 1, false⟩]
private theorem m9abb_01_od3_g2_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9abb_01_pPos m9abb_01_pNeg m9abb_01_pPosCol m9abb_01_pNegCol
      8240 8256 22085 22110 16000 3 48 1 5570 1024 5202 1024 m9abb_01_od3_g2_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g2_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g2_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g2_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g2_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g2_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g2_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g2_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g2_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g2_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g2_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g2_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g2_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g2_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g2_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g2_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od3_g2_15 <|
  checkOddSegFast_nil (by decide)

private theorem m9abb_01_od3_g2 :
    OnRect 8240 8256 22085 22110 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9abb_01_alpha 48 1 3
        5202 1024 5570 1024) :=
  m9abb_01_gOddSeg 3 5202 1024 (by decide) 5570 1024 (by decide)
    m9abb_01_od3_g2_boxes rfl m9abb_01_od3_g2_ok

private theorem m9abb_01_od4_g0_0 :
    m9abb_01_odBoxOk 4
      ⟨1555, 1558, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od4_g0_1 :
    m9abb_01_odBoxOk 4
      ⟨1558, 1561, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od4_g0_2 :
    m9abb_01_odBoxOk 4
      ⟨1561, 1564, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od4_g0_3 :
    m9abb_01_odBoxOk 4
      ⟨1564, 1567, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od4_g0_4 :
    m9abb_01_odBoxOk 4
      ⟨1567, 1570, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od4_g0_5 :
    m9abb_01_odBoxOk 4
      ⟨1570, 1573, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od4_g0_6 :
    m9abb_01_odBoxOk 4
      ⟨1573, 1576, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od4_g0_7 :
    m9abb_01_odBoxOk 4
      ⟨1576, 1579, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m9abb_01_od4_g0_boxes : List OddFastBox :=
  [⟨1555, 1558, 256, 42, 12, 1, false⟩, ⟨1558, 1561, 256, 42, 13, 1, false⟩,
   ⟨1561, 1564, 256, 42, 13, 1, false⟩, ⟨1564, 1567, 256, 42, 13, 1, false⟩,
   ⟨1567, 1570, 256, 42, 13, 1, false⟩, ⟨1570, 1573, 256, 42, 13, 1, false⟩,
   ⟨1573, 1576, 256, 42, 12, 1, false⟩, ⟨1576, 1579, 256, 42, 12, 1, false⟩]
private theorem m9abb_01_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9abb_01_pPos m9abb_01_pNeg m9abb_01_pPosCol m9abb_01_pNegCol
      8240 8256 22085 22110 16000 4 48 1 1579 256 1555 256 m9abb_01_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od4_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9abb_01_od4_g0 :
    OnRect 8240 8256 22085 22110 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9abb_01_alpha 48 1 4
        1555 256 1579 256) :=
  m9abb_01_gOddSeg 4 1555 256 (by decide) 1579 256 (by decide)
    m9abb_01_od4_g0_boxes rfl m9abb_01_od4_g0_ok

private theorem m9abb_01_od5_g0_0 :
    m9abb_01_odBoxOk 5
      ⟨3259, 3271, 512, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_01_od5_g0_1 :
    m9abb_01_odBoxOk 5
      ⟨3271, 3277, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_01_od5_g0_2 :
    m9abb_01_odBoxOk 5
      ⟨3277, 3283, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_01_od5_g0_3 :
    m9abb_01_odBoxOk 5
      ⟨3283, 3289, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_01_od5_g0_4 :
    m9abb_01_odBoxOk 5
      ⟨3289, 3295, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_01_od5_g0_5 :
    m9abb_01_odBoxOk 5
      ⟨3295, 3301, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_01_od5_g0_6 :
    m9abb_01_odBoxOk 5
      ⟨3301, 3307, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_01_od5_g0_7 :
    m9abb_01_odBoxOk 5
      ⟨3307, 3313, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_01_od5_g0_8 :
    m9abb_01_odBoxOk 5
      ⟨3313, 3319, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_01_od5_g0_9 :
    m9abb_01_odBoxOk 5
      ⟨3319, 3331, 512, 42, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m9abb_01_od5_g0_10 :
    m9abb_01_odBoxOk 5
      ⟨3331, 3337, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od5_g0_11 :
    m9abb_01_odBoxOk 5
      ⟨3337, 3343, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od5_g0_12 :
    m9abb_01_odBoxOk 5
      ⟨3343, 3349, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od5_g0_13 :
    m9abb_01_odBoxOk 5
      ⟨3349, 3355, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m9abb_01_od5_g0_boxes : List OddFastBox :=
  [⟨3259, 3271, 512, 42, 15, 1, true⟩, ⟨3271, 3277, 512, 42, 12, 1, true⟩,
   ⟨3277, 3283, 512, 42, 12, 1, true⟩, ⟨3283, 3289, 512, 42, 12, 1, true⟩,
   ⟨3289, 3295, 512, 42, 12, 1, true⟩, ⟨3295, 3301, 512, 42, 12, 1, true⟩,
   ⟨3301, 3307, 512, 42, 12, 1, true⟩, ⟨3307, 3313, 512, 42, 12, 1, true⟩,
   ⟨3313, 3319, 512, 42, 12, 1, true⟩, ⟨3319, 3331, 512, 42, 15, 4, true⟩,
   ⟨3331, 3337, 512, 42, 12, 1, false⟩, ⟨3337, 3343, 512, 42, 12, 1, false⟩,
   ⟨3343, 3349, 512, 42, 12, 1, false⟩, ⟨3349, 3355, 512, 42, 12, 1, false⟩]
private theorem m9abb_01_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9abb_01_pPos m9abb_01_pNeg m9abb_01_pPosCol m9abb_01_pNegCol
      8240 8256 22085 22110 16000 5 48 1 3355 512 3259 512 m9abb_01_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od5_g0_13 <|
  checkOddSegFast_nil (by decide)

private theorem m9abb_01_od5_g0 :
    OnRect 8240 8256 22085 22110 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9abb_01_alpha 48 1 5
        3259 512 3355 512) :=
  m9abb_01_gOddSeg 5 3259 512 (by decide) 3355 512 (by decide)
    m9abb_01_od5_g0_boxes rfl m9abb_01_od5_g0_ok

private theorem m9abb_01_od5_g1_0 :
    m9abb_01_odBoxOk 5
      ⟨6976, 6991, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od5_g1_1 :
    m9abb_01_odBoxOk 5
      ⟨6991, 7006, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od5_g1_2 :
    m9abb_01_odBoxOk 5
      ⟨7006, 7021, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od5_g1_3 :
    m9abb_01_odBoxOk 5
      ⟨7021, 7036, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od5_g1_4 :
    m9abb_01_odBoxOk 5
      ⟨7036, 7051, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od5_g1_5 :
    m9abb_01_odBoxOk 5
      ⟨7051, 7066, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od5_g1_6 :
    m9abb_01_odBoxOk 5
      ⟨7066, 7081, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od5_g1_7 :
    m9abb_01_odBoxOk 5
      ⟨7081, 7096, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od5_g1_8 :
    m9abb_01_odBoxOk 5
      ⟨7096, 7111, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od5_g1_9 :
    m9abb_01_odBoxOk 5
      ⟨7111, 7126, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od5_g1_10 :
    m9abb_01_odBoxOk 5
      ⟨7126, 7141, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od5_g1_11 :
    m9abb_01_odBoxOk 5
      ⟨7141, 7156, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od5_g1_12 :
    m9abb_01_odBoxOk 5
      ⟨7156, 7171, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od5_g1_13 :
    m9abb_01_odBoxOk 5
      ⟨7171, 7186, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od5_g1_14 :
    m9abb_01_odBoxOk 5
      ⟨7186, 7201, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od5_g1_15 :
    m9abb_01_odBoxOk 5
      ⟨7201, 7216, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private def m9abb_01_od5_g1_boxes : List OddFastBox :=
  [⟨6976, 6991, 1024, 42, 12, 1, false⟩, ⟨6991, 7006, 1024, 42, 12, 1, false⟩,
   ⟨7006, 7021, 1024, 42, 12, 1, false⟩, ⟨7021, 7036, 1024, 42, 12, 1, false⟩,
   ⟨7036, 7051, 1024, 42, 12, 1, false⟩, ⟨7051, 7066, 1024, 42, 12, 1, false⟩,
   ⟨7066, 7081, 1024, 42, 12, 1, false⟩, ⟨7081, 7096, 1024, 42, 12, 1, false⟩,
   ⟨7096, 7111, 1024, 42, 12, 1, false⟩, ⟨7111, 7126, 1024, 42, 12, 1, false⟩,
   ⟨7126, 7141, 1024, 42, 12, 1, false⟩, ⟨7141, 7156, 1024, 42, 12, 1, false⟩,
   ⟨7156, 7171, 1024, 42, 12, 1, false⟩, ⟨7171, 7186, 1024, 41, 12, 1, false⟩,
   ⟨7186, 7201, 1024, 41, 12, 1, false⟩, ⟨7201, 7216, 1024, 41, 12, 1, false⟩]
private theorem m9abb_01_od5_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9abb_01_pPos m9abb_01_pNeg m9abb_01_pPosCol m9abb_01_pNegCol
      8240 8256 22085 22110 16000 5 48 1 7216 1024 6976 1024 m9abb_01_od5_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od5_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od5_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od5_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od5_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od5_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od5_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od5_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od5_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od5_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od5_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od5_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od5_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od5_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od5_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od5_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od5_g1_15 <|
  checkOddSegFast_nil (by decide)

private theorem m9abb_01_od5_g1 :
    OnRect 8240 8256 22085 22110 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9abb_01_alpha 48 1 5
        6976 1024 7216 1024) :=
  m9abb_01_gOddSeg 5 6976 1024 (by decide) 7216 1024 (by decide)
    m9abb_01_od5_g1_boxes rfl m9abb_01_od5_g1_ok

private theorem m9abb_01_od6_g0_0 :
    m9abb_01_odBoxOk 6
      ⟨3979, 3987, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od6_g0_1 :
    m9abb_01_odBoxOk 6
      ⟨3987, 3995, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od6_g0_2 :
    m9abb_01_odBoxOk 6
      ⟨3995, 4003, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od6_g0_3 :
    m9abb_01_odBoxOk 6
      ⟨4003, 4011, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private def m9abb_01_od6_g0_boxes : List OddFastBox :=
  [⟨3979, 3987, 512, 41, 11, 1, false⟩, ⟨3987, 3995, 512, 41, 11, 1, false⟩,
   ⟨3995, 4003, 512, 41, 11, 1, false⟩, ⟨4003, 4011, 512, 41, 11, 1, false⟩]
private theorem m9abb_01_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9abb_01_pPos m9abb_01_pNeg m9abb_01_pPosCol m9abb_01_pNegCol
      8240 8256 22085 22110 16000 6 48 1 4011 512 3979 512 m9abb_01_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od6_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m9abb_01_od6_g0 :
    OnRect 8240 8256 22085 22110 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9abb_01_alpha 48 1 6
        3979 512 4011 512) :=
  m9abb_01_gOddSeg 6 3979 512 (by decide) 4011 512 (by decide)
    m9abb_01_od6_g0_boxes rfl m9abb_01_od6_g0_ok

private theorem m9abb_01_od8_g0_0 :
    m9abb_01_odBoxOk 8
      ⟨2601, 2607, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_01_od8_g0_1 :
    m9abb_01_odBoxOk 8
      ⟨2607, 2613, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private def m9abb_01_od8_g0_boxes : List OddFastBox :=
  [⟨2601, 2607, 256, 38, 10, 1, false⟩, ⟨2607, 2613, 256, 38, 10, 1, false⟩]
private theorem m9abb_01_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9abb_01_pPos m9abb_01_pNeg m9abb_01_pPosCol m9abb_01_pNegCol
      8240 8256 22085 22110 16000 8 48 1 2613 256 2601 256 m9abb_01_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_01_od8_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m9abb_01_od8_g0 :
    OnRect 8240 8256 22085 22110 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9abb_01_alpha 48 1 8
        2601 256 2613 256) :=
  m9abb_01_gOddSeg 8 2601 256 (by decide) 2613 256 (by decide)
    m9abb_01_od8_g0_boxes rfl m9abb_01_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
