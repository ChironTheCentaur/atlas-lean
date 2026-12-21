/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABB05bbCore

/-!
# Tile-level gap boxes for `m9abb_05bb` (windows the parent `pcp090` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m9abb_05bb_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m9abb_05bb_m11 m9abb_05bb_m12 m9abb_05bb_m22
      m9abb_05bb_m11Col m9abb_05bb_m12Col m9abb_05bb_m22Col
      m9abb_05bb_hsI m9abb_05bb_hσI m9abb_05bb_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 16528 16544 44195 44220 32000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9abb_05bb_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9abb_05bb_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m9abb_05bb_m11 m9abb_05bb_m12 m9abb_05bb_m22
    m9abb_05bb_m11Col m9abb_05bb_m12Col m9abb_05bb_m22Col
    (by decide) (by decide) (by decide) m9abb_05bb_mat_ok
    m9abb_05bb_m11Col_ok m9abb_05bb_m12Col_ok m9abb_05bb_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m9abb_05bb_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m9abb_05bb_pPos m9abb_05bb_pNeg
      m9abb_05bb_pPosCol m9abb_05bb_pNegCol
      16528 16544 44195 44220 32000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 16528 16544 44195 44220 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9abb_05bb_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m9abb_05bb_δ0I.Mem s35_scale
      (((44195 + 44220 - (16528 + 16544) : ℤ) : ℝ) / ((2 * 32000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m9abb_05bb_hδI.Mem s35_scale
      (((44220 - 44195 + (16544 - 16528) : ℤ) : ℝ) / ((2 * 32000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9abb_05bb_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9abb_05bb_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m9abb_05bb_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m9abb_05bb_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9abb_05bb_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m9abb_05bb_psi_ok
    m9abb_05bb_pPosCol_ok m9abb_05bb_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m9abb_05bb_od2_g0_0 :
    m9abb_05bb_odBoxOk 2
      ⟨3873, 3889, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_1 :
    m9abb_05bb_odBoxOk 2
      ⟨3889, 3905, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_2 :
    m9abb_05bb_odBoxOk 2
      ⟨3905, 3921, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_3 :
    m9abb_05bb_odBoxOk 2
      ⟨3921, 3937, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_4 :
    m9abb_05bb_odBoxOk 2
      ⟨3937, 3953, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_5 :
    m9abb_05bb_odBoxOk 2
      ⟨3953, 3969, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_6 :
    m9abb_05bb_odBoxOk 2
      ⟨3969, 3977, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_7 :
    m9abb_05bb_odBoxOk 2
      ⟨3977, 3985, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_8 :
    m9abb_05bb_odBoxOk 2
      ⟨3985, 3993, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_9 :
    m9abb_05bb_odBoxOk 2
      ⟨3993, 4001, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_10 :
    m9abb_05bb_odBoxOk 2
      ⟨4001, 4009, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_11 :
    m9abb_05bb_odBoxOk 2
      ⟨4009, 4017, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_12 :
    m9abb_05bb_odBoxOk 2
      ⟨4017, 4025, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_13 :
    m9abb_05bb_odBoxOk 2
      ⟨4025, 4033, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_14 :
    m9abb_05bb_odBoxOk 2
      ⟨4033, 4041, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_15 :
    m9abb_05bb_odBoxOk 2
      ⟨4041, 4049, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_16 :
    m9abb_05bb_odBoxOk 2
      ⟨4049, 4057, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_17 :
    m9abb_05bb_odBoxOk 2
      ⟨4057, 4065, 1024, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_18 :
    m9abb_05bb_odBoxOk 2
      ⟨4065, 4073, 1024, 45, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_19 :
    m9abb_05bb_odBoxOk 2
      ⟨4073, 4077, 1024, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_20 :
    m9abb_05bb_odBoxOk 2
      ⟨4077, 4081, 1024, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_21 :
    m9abb_05bb_odBoxOk 2
      ⟨4081, 4085, 1024, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_22 :
    m9abb_05bb_odBoxOk 2
      ⟨4085, 4089, 1024, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_23 :
    m9abb_05bb_odBoxOk 2
      ⟨4089, 4093, 1024, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_24 :
    m9abb_05bb_odBoxOk 2
      ⟨4093, 4097, 1024, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_25 :
    m9abb_05bb_odBoxOk 2
      ⟨4097, 4101, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_26 :
    m9abb_05bb_odBoxOk 2
      ⟨4101, 4105, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_27 :
    m9abb_05bb_odBoxOk 2
      ⟨4105, 4109, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_28 :
    m9abb_05bb_odBoxOk 2
      ⟨4109, 4113, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_29 :
    m9abb_05bb_odBoxOk 2
      ⟨4113, 4117, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_30 :
    m9abb_05bb_odBoxOk 2
      ⟨4117, 4121, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_31 :
    m9abb_05bb_odBoxOk 2
      ⟨4121, 4125, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_32 :
    m9abb_05bb_odBoxOk 2
      ⟨4125, 4129, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_33 :
    m9abb_05bb_odBoxOk 2
      ⟨4129, 4133, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_34 :
    m9abb_05bb_odBoxOk 2
      ⟨4133, 4137, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_35 :
    m9abb_05bb_odBoxOk 2
      ⟨4137, 4141, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_36 :
    m9abb_05bb_odBoxOk 2
      ⟨4141, 4145, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_37 :
    m9abb_05bb_odBoxOk 2
      ⟨4145, 4149, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_38 :
    m9abb_05bb_odBoxOk 2
      ⟨4149, 4157, 1024, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_39 :
    m9abb_05bb_odBoxOk 2
      ⟨4157, 4165, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_40 :
    m9abb_05bb_odBoxOk 2
      ⟨4165, 4173, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_41 :
    m9abb_05bb_odBoxOk 2
      ⟨4173, 4181, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_42 :
    m9abb_05bb_odBoxOk 2
      ⟨4181, 4189, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_43 :
    m9abb_05bb_odBoxOk 2
      ⟨4189, 4197, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_44 :
    m9abb_05bb_odBoxOk 2
      ⟨4197, 4205, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_45 :
    m9abb_05bb_odBoxOk 2
      ⟨4205, 4213, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_46 :
    m9abb_05bb_odBoxOk 2
      ⟨4213, 4221, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_47 :
    m9abb_05bb_odBoxOk 2
      ⟨4221, 4229, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_48 :
    m9abb_05bb_odBoxOk 2
      ⟨4229, 4237, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_49 :
    m9abb_05bb_odBoxOk 2
      ⟨4237, 4245, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_50 :
    m9abb_05bb_odBoxOk 2
      ⟨4245, 4253, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_51 :
    m9abb_05bb_odBoxOk 2
      ⟨4253, 4261, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_52 :
    m9abb_05bb_odBoxOk 2
      ⟨4261, 4269, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_53 :
    m9abb_05bb_odBoxOk 2
      ⟨4269, 4277, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_54 :
    m9abb_05bb_odBoxOk 2
      ⟨4277, 4285, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_55 :
    m9abb_05bb_odBoxOk 2
      ⟨4285, 4293, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_56 :
    m9abb_05bb_odBoxOk 2
      ⟨4293, 4309, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_57 :
    m9abb_05bb_odBoxOk 2
      ⟨4309, 4325, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_58 :
    m9abb_05bb_odBoxOk 2
      ⟨4325, 4341, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_59 :
    m9abb_05bb_odBoxOk 2
      ⟨4341, 4357, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_60 :
    m9abb_05bb_odBoxOk 2
      ⟨4357, 4373, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_61 :
    m9abb_05bb_odBoxOk 2
      ⟨4373, 4389, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_62 :
    m9abb_05bb_odBoxOk 2
      ⟨4389, 4405, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_63 :
    m9abb_05bb_odBoxOk 2
      ⟨4405, 4421, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_64 :
    m9abb_05bb_odBoxOk 2
      ⟨4421, 4437, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_65 :
    m9abb_05bb_odBoxOk 2
      ⟨4437, 4453, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_66 :
    m9abb_05bb_odBoxOk 2
      ⟨4453, 4469, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_67 :
    m9abb_05bb_odBoxOk 2
      ⟨4469, 4485, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_68 :
    m9abb_05bb_odBoxOk 2
      ⟨4485, 4501, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_69 :
    m9abb_05bb_odBoxOk 2
      ⟨4501, 4517, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_70 :
    m9abb_05bb_odBoxOk 2
      ⟨4517, 4533, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_71 :
    m9abb_05bb_odBoxOk 2
      ⟨4533, 4549, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_72 :
    m9abb_05bb_odBoxOk 2
      ⟨4549, 4565, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_73 :
    m9abb_05bb_odBoxOk 2
      ⟨4565, 4581, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_74 :
    m9abb_05bb_odBoxOk 2
      ⟨4581, 4597, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_75 :
    m9abb_05bb_odBoxOk 2
      ⟨4597, 4613, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_76 :
    m9abb_05bb_odBoxOk 2
      ⟨4613, 4629, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_77 :
    m9abb_05bb_odBoxOk 2
      ⟨4629, 4645, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_78 :
    m9abb_05bb_odBoxOk 2
      ⟨4645, 4661, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_79 :
    m9abb_05bb_odBoxOk 2
      ⟨4661, 4677, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_80 :
    m9abb_05bb_odBoxOk 2
      ⟨4677, 4693, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_81 :
    m9abb_05bb_odBoxOk 2
      ⟨4693, 4709, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_82 :
    m9abb_05bb_odBoxOk 2
      ⟨4709, 4725, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_83 :
    m9abb_05bb_odBoxOk 2
      ⟨4725, 4741, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_84 :
    m9abb_05bb_odBoxOk 2
      ⟨4741, 4757, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_85 :
    m9abb_05bb_odBoxOk 2
      ⟨4757, 4773, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_86 :
    m9abb_05bb_odBoxOk 2
      ⟨4773, 4789, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_87 :
    m9abb_05bb_odBoxOk 2
      ⟨4789, 4805, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_88 :
    m9abb_05bb_odBoxOk 2
      ⟨4805, 4821, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_89 :
    m9abb_05bb_odBoxOk 2
      ⟨4821, 4837, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_90 :
    m9abb_05bb_odBoxOk 2
      ⟨4837, 4853, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_91 :
    m9abb_05bb_odBoxOk 2
      ⟨4853, 4869, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_92 :
    m9abb_05bb_odBoxOk 2
      ⟨4869, 4885, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_93 :
    m9abb_05bb_odBoxOk 2
      ⟨4885, 4901, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_94 :
    m9abb_05bb_odBoxOk 2
      ⟨4901, 4917, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_95 :
    m9abb_05bb_odBoxOk 2
      ⟨4917, 4933, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_96 :
    m9abb_05bb_odBoxOk 2
      ⟨4933, 4949, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_97 :
    m9abb_05bb_odBoxOk 2
      ⟨4949, 4965, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_98 :
    m9abb_05bb_odBoxOk 2
      ⟨4965, 4981, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_99 :
    m9abb_05bb_odBoxOk 2
      ⟨4981, 4997, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_100 :
    m9abb_05bb_odBoxOk 2
      ⟨4997, 5013, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_101 :
    m9abb_05bb_odBoxOk 2
      ⟨5013, 5029, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_102 :
    m9abb_05bb_odBoxOk 2
      ⟨5029, 5045, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_103 :
    m9abb_05bb_odBoxOk 2
      ⟨5045, 5061, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_104 :
    m9abb_05bb_odBoxOk 2
      ⟨5061, 5077, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_105 :
    m9abb_05bb_odBoxOk 2
      ⟨5077, 5093, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_106 :
    m9abb_05bb_odBoxOk 2
      ⟨5093, 5109, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_107 :
    m9abb_05bb_odBoxOk 2
      ⟨5109, 5125, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_108 :
    m9abb_05bb_odBoxOk 2
      ⟨5125, 5141, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_109 :
    m9abb_05bb_odBoxOk 2
      ⟨5141, 5157, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_110 :
    m9abb_05bb_odBoxOk 2
      ⟨5157, 5173, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_111 :
    m9abb_05bb_odBoxOk 2
      ⟨5173, 5189, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_112 :
    m9abb_05bb_odBoxOk 2
      ⟨5189, 5205, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_113 :
    m9abb_05bb_odBoxOk 2
      ⟨5205, 5221, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_114 :
    m9abb_05bb_odBoxOk 2
      ⟨5221, 5237, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_115 :
    m9abb_05bb_odBoxOk 2
      ⟨5237, 5253, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_116 :
    m9abb_05bb_odBoxOk 2
      ⟨5253, 5269, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_117 :
    m9abb_05bb_odBoxOk 2
      ⟨5269, 5285, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_118 :
    m9abb_05bb_odBoxOk 2
      ⟨5285, 5301, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_119 :
    m9abb_05bb_odBoxOk 2
      ⟨5301, 5317, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_120 :
    m9abb_05bb_odBoxOk 2
      ⟨5317, 5333, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_121 :
    m9abb_05bb_odBoxOk 2
      ⟨5333, 5349, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_122 :
    m9abb_05bb_odBoxOk 2
      ⟨5349, 5365, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_123 :
    m9abb_05bb_odBoxOk 2
      ⟨5365, 5381, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_124 :
    m9abb_05bb_odBoxOk 2
      ⟨5381, 5397, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_125 :
    m9abb_05bb_odBoxOk 2
      ⟨5397, 5413, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_126 :
    m9abb_05bb_odBoxOk 2
      ⟨5413, 5429, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_127 :
    m9abb_05bb_odBoxOk 2
      ⟨5429, 5445, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_128 :
    m9abb_05bb_odBoxOk 2
      ⟨5445, 5461, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_129 :
    m9abb_05bb_odBoxOk 2
      ⟨5461, 5477, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_130 :
    m9abb_05bb_odBoxOk 2
      ⟨5477, 5493, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_131 :
    m9abb_05bb_odBoxOk 2
      ⟨5493, 5509, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_132 :
    m9abb_05bb_odBoxOk 2
      ⟨5509, 5525, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_133 :
    m9abb_05bb_odBoxOk 2
      ⟨5525, 5541, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_134 :
    m9abb_05bb_odBoxOk 2
      ⟨5541, 5557, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_135 :
    m9abb_05bb_odBoxOk 2
      ⟨5557, 5573, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_136 :
    m9abb_05bb_odBoxOk 2
      ⟨5573, 5589, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_137 :
    m9abb_05bb_odBoxOk 2
      ⟨5589, 5605, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_138 :
    m9abb_05bb_odBoxOk 2
      ⟨5605, 5621, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_139 :
    m9abb_05bb_odBoxOk 2
      ⟨5621, 5637, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_140 :
    m9abb_05bb_odBoxOk 2
      ⟨5637, 5653, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_141 :
    m9abb_05bb_odBoxOk 2
      ⟨5653, 5669, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_142 :
    m9abb_05bb_odBoxOk 2
      ⟨5669, 5685, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_143 :
    m9abb_05bb_odBoxOk 2
      ⟨5685, 5701, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_144 :
    m9abb_05bb_odBoxOk 2
      ⟨5701, 5717, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_145 :
    m9abb_05bb_odBoxOk 2
      ⟨5717, 5733, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_146 :
    m9abb_05bb_odBoxOk 2
      ⟨5733, 5749, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_147 :
    m9abb_05bb_odBoxOk 2
      ⟨5749, 5765, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_148 :
    m9abb_05bb_odBoxOk 2
      ⟨5765, 5781, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_149 :
    m9abb_05bb_odBoxOk 2
      ⟨5781, 5797, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_150 :
    m9abb_05bb_odBoxOk 2
      ⟨5797, 5813, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_151 :
    m9abb_05bb_odBoxOk 2
      ⟨5813, 5827, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_g0_152 :
    m9abb_05bb_odBoxOk 2
      ⟨5827, 5841, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private def m9abb_05bb_od2_g0_boxes_c0 : List OddFastBox :=
  [⟨3873, 3889, 1024, 45, 13, 1, false⟩, ⟨3889, 3905, 1024, 45, 13, 1, false⟩,
   ⟨3905, 3921, 1024, 45, 13, 1, false⟩, ⟨3921, 3937, 1024, 45, 14, 1, false⟩,
   ⟨3937, 3953, 1024, 45, 14, 1, false⟩, ⟨3953, 3969, 1024, 45, 15, 1, false⟩,
   ⟨3969, 3977, 1024, 45, 13, 1, false⟩, ⟨3977, 3985, 1024, 45, 13, 1, false⟩,
   ⟨3985, 3993, 1024, 45, 13, 1, false⟩, ⟨3993, 4001, 1024, 45, 14, 1, false⟩,
   ⟨4001, 4009, 1024, 45, 14, 1, false⟩, ⟨4009, 4017, 1024, 45, 14, 1, false⟩,
   ⟨4017, 4025, 1024, 45, 14, 1, false⟩, ⟨4025, 4033, 1024, 45, 15, 1, false⟩,
   ⟨4033, 4041, 1024, 45, 15, 1, false⟩, ⟨4041, 4049, 1024, 45, 15, 1, false⟩,
   ⟨4049, 4057, 1024, 45, 15, 1, false⟩, ⟨4057, 4065, 1024, 45, 16, 1, false⟩,
   ⟨4065, 4073, 1024, 45, 17, 1, false⟩, ⟨4073, 4077, 1024, 51, 15, 1, false⟩,
   ⟨4077, 4081, 1024, 51, 15, 1, false⟩, ⟨4081, 4085, 1024, 51, 15, 1, false⟩,
   ⟨4085, 4089, 1024, 51, 15, 1, false⟩, ⟨4089, 4093, 1024, 51, 15, 1, false⟩,
   ⟨4093, 4097, 1024, 51, 15, 1, false⟩, ⟨4097, 4101, 1024, 50, 16, 1, false⟩,
   ⟨4101, 4105, 1024, 50, 16, 1, false⟩, ⟨4105, 4109, 1024, 50, 16, 1, false⟩,
   ⟨4109, 4113, 1024, 50, 16, 1, false⟩, ⟨4113, 4117, 1024, 50, 16, 1, false⟩,
   ⟨4117, 4121, 1024, 50, 16, 1, false⟩, ⟨4121, 4125, 1024, 50, 16, 1, false⟩,
   ⟨4125, 4129, 1024, 50, 15, 1, false⟩, ⟨4129, 4133, 1024, 50, 15, 1, false⟩,
   ⟨4133, 4137, 1024, 50, 15, 1, false⟩, ⟨4137, 4141, 1024, 50, 15, 1, false⟩,
   ⟨4141, 4145, 1024, 50, 15, 1, false⟩, ⟨4145, 4149, 1024, 50, 15, 1, false⟩,
   ⟨4149, 4157, 1024, 44, 17, 1, false⟩, ⟨4157, 4165, 1024, 44, 16, 1, false⟩,
   ⟨4165, 4173, 1024, 44, 16, 1, false⟩, ⟨4173, 4181, 1024, 44, 15, 1, false⟩,
   ⟨4181, 4189, 1024, 44, 15, 1, false⟩, ⟨4189, 4197, 1024, 44, 15, 1, false⟩,
   ⟨4197, 4205, 1024, 44, 15, 1, false⟩, ⟨4205, 4213, 1024, 44, 15, 1, false⟩,
   ⟨4213, 4221, 1024, 44, 14, 1, false⟩, ⟨4221, 4229, 1024, 44, 14, 1, false⟩,
   ⟨4229, 4237, 1024, 44, 14, 1, false⟩, ⟨4237, 4245, 1024, 44, 14, 1, false⟩,
   ⟨4245, 4253, 1024, 44, 14, 1, false⟩, ⟨4253, 4261, 1024, 44, 14, 1, false⟩,
   ⟨4261, 4269, 1024, 44, 14, 1, false⟩, ⟨4269, 4277, 1024, 44, 14, 1, false⟩,
   ⟨4277, 4285, 1024, 44, 13, 1, false⟩, ⟨4285, 4293, 1024, 44, 13, 1, false⟩,
   ⟨4293, 4309, 1024, 44, 16, 1, false⟩, ⟨4309, 4325, 1024, 44, 15, 1, false⟩,
   ⟨4325, 4341, 1024, 44, 15, 1, false⟩, ⟨4341, 4357, 1024, 44, 14, 1, false⟩]
private def m9abb_05bb_od2_g0_boxes_c1 : List OddFastBox :=
  [⟨4357, 4373, 1024, 44, 14, 1, false⟩, ⟨4373, 4389, 1024, 44, 14, 1, false⟩,
   ⟨4389, 4405, 1024, 44, 14, 1, false⟩, ⟨4405, 4421, 1024, 44, 14, 1, false⟩,
   ⟨4421, 4437, 1024, 44, 14, 1, false⟩, ⟨4437, 4453, 1024, 44, 14, 1, false⟩,
   ⟨4453, 4469, 1024, 44, 13, 1, false⟩, ⟨4469, 4485, 1024, 44, 13, 1, false⟩,
   ⟨4485, 4501, 1024, 44, 13, 1, false⟩, ⟨4501, 4517, 1024, 44, 13, 1, false⟩,
   ⟨4517, 4533, 1024, 44, 13, 1, false⟩, ⟨4533, 4549, 1024, 44, 13, 1, false⟩,
   ⟨4549, 4565, 1024, 44, 13, 1, false⟩, ⟨4565, 4581, 1024, 44, 13, 1, false⟩,
   ⟨4581, 4597, 1024, 44, 13, 1, false⟩, ⟨4597, 4613, 1024, 44, 13, 1, false⟩,
   ⟨4613, 4629, 1024, 44, 13, 1, false⟩, ⟨4629, 4645, 1024, 44, 13, 1, false⟩,
   ⟨4645, 4661, 1024, 44, 13, 1, false⟩, ⟨4661, 4677, 1024, 44, 13, 1, false⟩,
   ⟨4677, 4693, 1024, 44, 13, 1, false⟩, ⟨4693, 4709, 1024, 44, 13, 1, false⟩,
   ⟨4709, 4725, 1024, 44, 13, 1, false⟩, ⟨4725, 4741, 1024, 44, 13, 1, false⟩,
   ⟨4741, 4757, 1024, 44, 13, 1, false⟩, ⟨4757, 4773, 1024, 44, 13, 1, false⟩,
   ⟨4773, 4789, 1024, 44, 13, 1, false⟩, ⟨4789, 4805, 1024, 44, 13, 1, false⟩,
   ⟨4805, 4821, 1024, 44, 13, 1, false⟩, ⟨4821, 4837, 1024, 44, 13, 1, false⟩,
   ⟨4837, 4853, 1024, 44, 13, 1, false⟩, ⟨4853, 4869, 1024, 44, 13, 1, false⟩,
   ⟨4869, 4885, 1024, 44, 13, 1, false⟩, ⟨4885, 4901, 1024, 44, 13, 1, false⟩,
   ⟨4901, 4917, 1024, 44, 13, 1, false⟩, ⟨4917, 4933, 1024, 44, 13, 1, false⟩,
   ⟨4933, 4949, 1024, 44, 13, 1, false⟩, ⟨4949, 4965, 1024, 44, 13, 1, false⟩,
   ⟨4965, 4981, 1024, 44, 13, 1, false⟩, ⟨4981, 4997, 1024, 44, 13, 1, false⟩,
   ⟨4997, 5013, 1024, 44, 13, 1, false⟩, ⟨5013, 5029, 1024, 44, 13, 1, false⟩,
   ⟨5029, 5045, 1024, 44, 13, 1, false⟩, ⟨5045, 5061, 1024, 44, 13, 1, false⟩,
   ⟨5061, 5077, 1024, 44, 13, 1, false⟩, ⟨5077, 5093, 1024, 44, 13, 1, false⟩,
   ⟨5093, 5109, 1024, 44, 13, 1, false⟩, ⟨5109, 5125, 1024, 44, 13, 1, false⟩,
   ⟨5125, 5141, 1024, 43, 13, 1, false⟩, ⟨5141, 5157, 1024, 43, 13, 1, false⟩,
   ⟨5157, 5173, 1024, 43, 13, 1, false⟩, ⟨5173, 5189, 1024, 43, 13, 1, false⟩,
   ⟨5189, 5205, 1024, 43, 13, 1, false⟩, ⟨5205, 5221, 1024, 43, 13, 1, false⟩,
   ⟨5221, 5237, 1024, 43, 13, 1, false⟩, ⟨5237, 5253, 1024, 43, 13, 1, false⟩,
   ⟨5253, 5269, 1024, 43, 13, 1, false⟩, ⟨5269, 5285, 1024, 43, 13, 1, false⟩,
   ⟨5285, 5301, 1024, 43, 13, 1, false⟩, ⟨5301, 5317, 1024, 43, 13, 1, false⟩]
private def m9abb_05bb_od2_g0_boxes_c2 : List OddFastBox :=
  [⟨5317, 5333, 1024, 43, 13, 1, false⟩, ⟨5333, 5349, 1024, 43, 13, 1, false⟩,
   ⟨5349, 5365, 1024, 43, 13, 1, false⟩, ⟨5365, 5381, 1024, 43, 13, 1, false⟩,
   ⟨5381, 5397, 1024, 43, 13, 1, false⟩, ⟨5397, 5413, 1024, 43, 13, 1, false⟩,
   ⟨5413, 5429, 1024, 43, 13, 1, false⟩, ⟨5429, 5445, 1024, 43, 13, 1, false⟩,
   ⟨5445, 5461, 1024, 43, 13, 1, false⟩, ⟨5461, 5477, 1024, 43, 13, 1, false⟩,
   ⟨5477, 5493, 1024, 43, 13, 1, false⟩, ⟨5493, 5509, 1024, 43, 13, 1, false⟩,
   ⟨5509, 5525, 1024, 43, 13, 1, false⟩, ⟨5525, 5541, 1024, 43, 13, 1, false⟩,
   ⟨5541, 5557, 1024, 43, 13, 1, false⟩, ⟨5557, 5573, 1024, 43, 12, 1, false⟩,
   ⟨5573, 5589, 1024, 43, 12, 1, false⟩, ⟨5589, 5605, 1024, 43, 12, 1, false⟩,
   ⟨5605, 5621, 1024, 43, 12, 1, false⟩, ⟨5621, 5637, 1024, 43, 12, 1, false⟩,
   ⟨5637, 5653, 1024, 43, 12, 1, false⟩, ⟨5653, 5669, 1024, 43, 12, 1, false⟩,
   ⟨5669, 5685, 1024, 43, 12, 1, false⟩, ⟨5685, 5701, 1024, 43, 12, 1, false⟩,
   ⟨5701, 5717, 1024, 43, 12, 1, false⟩, ⟨5717, 5733, 1024, 43, 12, 1, false⟩,
   ⟨5733, 5749, 1024, 43, 12, 1, false⟩, ⟨5749, 5765, 1024, 43, 12, 1, false⟩,
   ⟨5765, 5781, 1024, 43, 12, 1, false⟩, ⟨5781, 5797, 1024, 43, 12, 1, false⟩,
   ⟨5797, 5813, 1024, 43, 12, 1, false⟩, ⟨5813, 5827, 1024, 43, 12, 1, false⟩,
   ⟨5827, 5841, 1024, 43, 12, 1, false⟩]
private def m9abb_05bb_od2_g0_boxes : List OddFastBox :=
  m9abb_05bb_od2_g0_boxes_c0 ++ m9abb_05bb_od2_g0_boxes_c1 ++ m9abb_05bb_od2_g0_boxes_c2
private theorem m9abb_05bb_od2_g0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9abb_05bb_pPos m9abb_05bb_pNeg m9abb_05bb_pPosCol m9abb_05bb_pNegCol
      16528 16544 44195 44220 32000 2 48 1 5841 1024
      4357 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9abb_05bb_pPos m9abb_05bb_pNeg m9abb_05bb_pPosCol m9abb_05bb_pNegCol
      16528 16544 44195 44220 32000 2 48 1 5841 1024
      3873 1024 (m9abb_05bb_od2_g0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_59 <|
  hr
private theorem m9abb_05bb_od2_g0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      m9abb_05bb_pPos m9abb_05bb_pNeg m9abb_05bb_pPosCol m9abb_05bb_pNegCol
      16528 16544 44195 44220 32000 2 48 1 5841 1024
      5317 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9abb_05bb_pPos m9abb_05bb_pNeg m9abb_05bb_pPosCol m9abb_05bb_pNegCol
      16528 16544 44195 44220 32000 2 48 1 5841 1024
      4357 1024 (m9abb_05bb_od2_g0_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_76 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_77 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_78 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_79 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_80 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_81 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_82 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_83 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_84 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_85 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_86 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_87 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_88 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_89 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_90 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_91 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_92 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_93 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_94 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_95 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_96 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_97 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_98 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_99 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_100 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_101 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_102 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_103 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_104 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_105 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_106 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_107 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_108 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_109 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_110 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_111 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_112 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_113 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_114 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_115 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_116 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_117 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_118 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_119 <|
  hr
private theorem m9abb_05bb_od2_g0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9abb_05bb_pPos m9abb_05bb_pNeg m9abb_05bb_pPosCol m9abb_05bb_pNegCol
      16528 16544 44195 44220 32000 2 48 1 5841 1024
      5317 1024 m9abb_05bb_od2_g0_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_120 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_121 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_122 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_123 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_124 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_125 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_126 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_127 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_128 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_129 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_130 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_131 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_132 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_133 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_134 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_135 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_136 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_137 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_138 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_139 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_140 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_141 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_142 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_143 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_144 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_145 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_146 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_147 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_148 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_149 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_150 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_151 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od2_g0_152 <|
  checkOddSegFast_nil (by decide)
private theorem m9abb_05bb_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9abb_05bb_pPos m9abb_05bb_pNeg m9abb_05bb_pPosCol m9abb_05bb_pNegCol
      16528 16544 44195 44220 32000 2 48 1 5841 1024
      3873 1024 m9abb_05bb_od2_g0_boxes = true :=
  m9abb_05bb_od2_g0_ok_s0 <|
  m9abb_05bb_od2_g0_ok_s1 <|
  m9abb_05bb_od2_g0_ok_last

private theorem m9abb_05bb_od2_g0 :
    OnRect 16528 16544 44195 44220 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9abb_05bb_alpha 48 1 2
        3873 1024 5841 1024) :=
  m9abb_05bb_gOddSeg 2 3873 1024 (by decide) 5841 1024 (by decide)
    m9abb_05bb_od2_g0_boxes rfl m9abb_05bb_od2_g0_ok

private theorem m9abb_05bb_od3_g0_0 :
    m9abb_05bb_odBoxOk 3
      ⟨256, 257, 64, 44, 18, 1, true⟩ = true := by
  decide +kernel
private def m9abb_05bb_od3_g0_boxes : List OddFastBox :=
  [⟨256, 257, 64, 44, 18, 1, true⟩]
private theorem m9abb_05bb_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9abb_05bb_pPos m9abb_05bb_pNeg m9abb_05bb_pPosCol m9abb_05bb_pNegCol
      16528 16544 44195 44220 32000 3 48 1 257 64 256 64 m9abb_05bb_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m9abb_05bb_od3_g0 :
    OnRect 16528 16544 44195 44220 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9abb_05bb_alpha 48 1 3
        256 64 257 64) :=
  m9abb_05bb_gOddSeg 3 256 64 (by decide) 257 64 (by decide)
    m9abb_05bb_od3_g0_boxes rfl m9abb_05bb_od3_g0_ok

private theorem m9abb_05bb_od3_g1_0 :
    m9abb_05bb_odBoxOk 3
      ⟨1127, 1131, 256, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_1 :
    m9abb_05bb_odBoxOk 3
      ⟨1131, 1135, 256, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_2 :
    m9abb_05bb_odBoxOk 3
      ⟨1135, 1139, 256, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_3 :
    m9abb_05bb_odBoxOk 3
      ⟨1139, 1143, 256, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_4 :
    m9abb_05bb_odBoxOk 3
      ⟨1143, 1147, 256, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_5 :
    m9abb_05bb_odBoxOk 3
      ⟨1147, 1151, 256, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_6 :
    m9abb_05bb_odBoxOk 3
      ⟨1151, 1155, 256, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_7 :
    m9abb_05bb_odBoxOk 3
      ⟨1155, 1157, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_8 :
    m9abb_05bb_odBoxOk 3
      ⟨1157, 1159, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_9 :
    m9abb_05bb_odBoxOk 3
      ⟨1159, 1161, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_10 :
    m9abb_05bb_odBoxOk 3
      ⟨1161, 1163, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_11 :
    m9abb_05bb_odBoxOk 3
      ⟨1163, 1165, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_12 :
    m9abb_05bb_odBoxOk 3
      ⟨1165, 1167, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_13 :
    m9abb_05bb_odBoxOk 3
      ⟨1167, 1169, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_14 :
    m9abb_05bb_odBoxOk 3
      ⟨1169, 1171, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_15 :
    m9abb_05bb_odBoxOk 3
      ⟨1171, 1173, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_16 :
    m9abb_05bb_odBoxOk 3
      ⟨1173, 1175, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_17 :
    m9abb_05bb_odBoxOk 3
      ⟨1175, 1177, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_18 :
    m9abb_05bb_odBoxOk 3
      ⟨1177, 1179, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_19 :
    m9abb_05bb_odBoxOk 3
      ⟨1179, 1181, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_20 :
    m9abb_05bb_odBoxOk 3
      ⟨1181, 1183, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_21 :
    m9abb_05bb_odBoxOk 3
      ⟨1183, 1185, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_22 :
    m9abb_05bb_odBoxOk 3
      ⟨1185, 1187, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_23 :
    m9abb_05bb_odBoxOk 3
      ⟨1187, 1189, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_24 :
    m9abb_05bb_odBoxOk 3
      ⟨1189, 1191, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_25 :
    m9abb_05bb_odBoxOk 3
      ⟨1191, 1193, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_26 :
    m9abb_05bb_odBoxOk 3
      ⟨1193, 1195, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_27 :
    m9abb_05bb_odBoxOk 3
      ⟨1195, 1197, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_28 :
    m9abb_05bb_odBoxOk 3
      ⟨1197, 1199, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_29 :
    m9abb_05bb_odBoxOk 3
      ⟨1199, 1201, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_30 :
    m9abb_05bb_odBoxOk 3
      ⟨1201, 1203, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_31 :
    m9abb_05bb_odBoxOk 3
      ⟨1203, 1205, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_32 :
    m9abb_05bb_odBoxOk 3
      ⟨1205, 1207, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_33 :
    m9abb_05bb_odBoxOk 3
      ⟨1207, 1209, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_34 :
    m9abb_05bb_odBoxOk 3
      ⟨1209, 1211, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_35 :
    m9abb_05bb_odBoxOk 3
      ⟨1211, 1215, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_36 :
    m9abb_05bb_odBoxOk 3
      ⟨1215, 1219, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_37 :
    m9abb_05bb_odBoxOk 3
      ⟨1219, 1223, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_38 :
    m9abb_05bb_odBoxOk 3
      ⟨1223, 1227, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_39 :
    m9abb_05bb_odBoxOk 3
      ⟨1227, 1231, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_40 :
    m9abb_05bb_odBoxOk 3
      ⟨1231, 1235, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_41 :
    m9abb_05bb_odBoxOk 3
      ⟨1235, 1239, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_42 :
    m9abb_05bb_odBoxOk 3
      ⟨1239, 1243, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_43 :
    m9abb_05bb_odBoxOk 3
      ⟨1243, 1247, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_44 :
    m9abb_05bb_odBoxOk 3
      ⟨1247, 1251, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_45 :
    m9abb_05bb_odBoxOk 3
      ⟨1251, 1255, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_46 :
    m9abb_05bb_odBoxOk 3
      ⟨1255, 1259, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_47 :
    m9abb_05bb_odBoxOk 3
      ⟨1259, 1263, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_48 :
    m9abb_05bb_odBoxOk 3
      ⟨1263, 1267, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_49 :
    m9abb_05bb_odBoxOk 3
      ⟨1267, 1271, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g1_50 :
    m9abb_05bb_odBoxOk 3
      ⟨1271, 1275, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m9abb_05bb_od3_g1_boxes : List OddFastBox :=
  [⟨1127, 1131, 256, 44, 13, 1, true⟩, ⟨1131, 1135, 256, 44, 13, 1, true⟩,
   ⟨1135, 1139, 256, 44, 13, 1, true⟩, ⟨1139, 1143, 256, 44, 14, 1, true⟩,
   ⟨1143, 1147, 256, 44, 14, 1, true⟩, ⟨1147, 1151, 256, 44, 14, 1, true⟩,
   ⟨1151, 1155, 256, 44, 14, 1, true⟩, ⟨1155, 1157, 256, 44, 14, 1, false⟩,
   ⟨1157, 1159, 256, 44, 14, 1, false⟩, ⟨1159, 1161, 256, 44, 14, 1, false⟩,
   ⟨1161, 1163, 256, 44, 14, 1, false⟩, ⟨1163, 1165, 256, 44, 14, 1, false⟩,
   ⟨1165, 1167, 256, 44, 14, 1, false⟩, ⟨1167, 1169, 256, 44, 14, 1, false⟩,
   ⟨1169, 1171, 256, 44, 14, 1, false⟩, ⟨1171, 1173, 256, 44, 15, 1, false⟩,
   ⟨1173, 1175, 256, 44, 15, 1, false⟩, ⟨1175, 1177, 256, 44, 15, 1, false⟩,
   ⟨1177, 1179, 256, 44, 14, 1, false⟩, ⟨1179, 1181, 256, 44, 14, 1, false⟩,
   ⟨1181, 1183, 256, 44, 14, 1, false⟩, ⟨1183, 1185, 256, 44, 14, 1, false⟩,
   ⟨1185, 1187, 256, 44, 14, 1, false⟩, ⟨1187, 1189, 256, 44, 14, 1, false⟩,
   ⟨1189, 1191, 256, 44, 14, 1, false⟩, ⟨1191, 1193, 256, 44, 14, 1, false⟩,
   ⟨1193, 1195, 256, 44, 14, 1, false⟩, ⟨1195, 1197, 256, 44, 14, 1, false⟩,
   ⟨1197, 1199, 256, 44, 14, 1, false⟩, ⟨1199, 1201, 256, 44, 14, 1, false⟩,
   ⟨1201, 1203, 256, 44, 14, 1, false⟩, ⟨1203, 1205, 256, 44, 13, 1, false⟩,
   ⟨1205, 1207, 256, 44, 13, 1, false⟩, ⟨1207, 1209, 256, 44, 13, 1, false⟩,
   ⟨1209, 1211, 256, 44, 13, 1, false⟩, ⟨1211, 1215, 256, 44, 16, 1, false⟩,
   ⟨1215, 1219, 256, 44, 15, 1, false⟩, ⟨1219, 1223, 256, 44, 14, 1, false⟩,
   ⟨1223, 1227, 256, 44, 14, 1, false⟩, ⟨1227, 1231, 256, 44, 14, 1, false⟩,
   ⟨1231, 1235, 256, 44, 14, 1, false⟩, ⟨1235, 1239, 256, 44, 13, 1, false⟩,
   ⟨1239, 1243, 256, 44, 13, 1, false⟩, ⟨1243, 1247, 256, 44, 13, 1, false⟩,
   ⟨1247, 1251, 256, 44, 13, 1, false⟩, ⟨1251, 1255, 256, 44, 13, 1, false⟩,
   ⟨1255, 1259, 256, 44, 13, 1, false⟩, ⟨1259, 1263, 256, 44, 13, 1, false⟩,
   ⟨1263, 1267, 256, 44, 13, 1, false⟩, ⟨1267, 1271, 256, 44, 12, 1, false⟩,
   ⟨1271, 1275, 256, 44, 12, 1, false⟩]
private theorem m9abb_05bb_od3_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9abb_05bb_pPos m9abb_05bb_pNeg m9abb_05bb_pPosCol m9abb_05bb_pNegCol
      16528 16544 44195 44220 32000 3 48 1 1275 256 1127 256 m9abb_05bb_od3_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g1_50 <|
  checkOddSegFast_nil (by decide)

private theorem m9abb_05bb_od3_g1 :
    OnRect 16528 16544 44195 44220 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9abb_05bb_alpha 48 1 3
        1127 256 1275 256) :=
  m9abb_05bb_gOddSeg 3 1127 256 (by decide) 1275 256 (by decide)
    m9abb_05bb_od3_g1_boxes rfl m9abb_05bb_od3_g1_ok

private theorem m9abb_05bb_od3_g2_0 :
    m9abb_05bb_odBoxOk 3
      ⟨5202, 5225, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g2_1 :
    m9abb_05bb_odBoxOk 3
      ⟨5225, 5248, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g2_2 :
    m9abb_05bb_odBoxOk 3
      ⟨5248, 5271, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g2_3 :
    m9abb_05bb_odBoxOk 3
      ⟨5271, 5294, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g2_4 :
    m9abb_05bb_odBoxOk 3
      ⟨5294, 5317, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g2_5 :
    m9abb_05bb_odBoxOk 3
      ⟨5317, 5340, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g2_6 :
    m9abb_05bb_odBoxOk 3
      ⟨10680, 10703, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g2_7 :
    m9abb_05bb_odBoxOk 3
      ⟨10703, 10726, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g2_8 :
    m9abb_05bb_odBoxOk 3
      ⟨10726, 10749, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g2_9 :
    m9abb_05bb_odBoxOk 3
      ⟨10749, 10772, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g2_10 :
    m9abb_05bb_odBoxOk 3
      ⟨10772, 10795, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g2_11 :
    m9abb_05bb_odBoxOk 3
      ⟨10795, 10818, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g2_12 :
    m9abb_05bb_odBoxOk 3
      ⟨10818, 10841, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g2_13 :
    m9abb_05bb_odBoxOk 3
      ⟨10841, 10864, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g2_14 :
    m9abb_05bb_odBoxOk 3
      ⟨10864, 10887, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g2_15 :
    m9abb_05bb_odBoxOk 3
      ⟨10887, 10910, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g2_16 :
    m9abb_05bb_odBoxOk 3
      ⟨10910, 10933, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g2_17 :
    m9abb_05bb_odBoxOk 3
      ⟨10933, 10956, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g2_18 :
    m9abb_05bb_odBoxOk 3
      ⟨10956, 10979, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g2_19 :
    m9abb_05bb_odBoxOk 3
      ⟨10979, 11002, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g2_20 :
    m9abb_05bb_odBoxOk 3
      ⟨11002, 11025, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g2_21 :
    m9abb_05bb_odBoxOk 3
      ⟨11025, 11048, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g2_22 :
    m9abb_05bb_odBoxOk 3
      ⟨5524, 5547, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od3_g2_23 :
    m9abb_05bb_odBoxOk 3
      ⟨5547, 5570, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private def m9abb_05bb_od3_g2_boxes : List OddFastBox :=
  [⟨5202, 5225, 1024, 43, 14, 1, false⟩, ⟨5225, 5248, 1024, 43, 14, 1, false⟩,
   ⟨5248, 5271, 1024, 43, 14, 1, false⟩, ⟨5271, 5294, 1024, 43, 14, 1, false⟩,
   ⟨5294, 5317, 1024, 43, 14, 1, false⟩, ⟨5317, 5340, 1024, 43, 15, 1, false⟩,
   ⟨10680, 10703, 2048, 43, 12, 1, false⟩, ⟨10703, 10726, 2048, 43, 12, 1, false⟩,
   ⟨10726, 10749, 2048, 43, 12, 1, false⟩, ⟨10749, 10772, 2048, 43, 12, 1, false⟩,
   ⟨10772, 10795, 2048, 43, 12, 1, false⟩, ⟨10795, 10818, 2048, 43, 12, 1, false⟩,
   ⟨10818, 10841, 2048, 43, 12, 1, false⟩, ⟨10841, 10864, 2048, 43, 12, 1, false⟩,
   ⟨10864, 10887, 2048, 43, 12, 1, false⟩, ⟨10887, 10910, 2048, 43, 12, 1, false⟩,
   ⟨10910, 10933, 2048, 43, 12, 1, false⟩, ⟨10933, 10956, 2048, 43, 12, 1, false⟩,
   ⟨10956, 10979, 2048, 43, 12, 1, false⟩, ⟨10979, 11002, 2048, 43, 12, 1, false⟩,
   ⟨11002, 11025, 2048, 43, 12, 1, false⟩, ⟨11025, 11048, 2048, 43, 12, 1, false⟩,
   ⟨5524, 5547, 1024, 43, 15, 1, false⟩, ⟨5547, 5570, 1024, 43, 14, 1, false⟩]
private theorem m9abb_05bb_od3_g2_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9abb_05bb_pPos m9abb_05bb_pNeg m9abb_05bb_pPosCol m9abb_05bb_pNegCol
      16528 16544 44195 44220 32000 3 48 1 5570 1024 5202 1024 m9abb_05bb_od3_g2_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g2_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g2_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g2_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g2_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g2_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g2_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g2_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g2_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g2_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g2_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g2_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g2_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g2_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g2_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g2_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g2_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g2_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g2_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g2_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g2_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g2_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g2_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g2_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od3_g2_23 <|
  checkOddSegFast_nil (by decide)

private theorem m9abb_05bb_od3_g2 :
    OnRect 16528 16544 44195 44220 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9abb_05bb_alpha 48 1 3
        5202 1024 5570 1024) :=
  m9abb_05bb_gOddSeg 3 5202 1024 (by decide) 5570 1024 (by decide)
    m9abb_05bb_od3_g2_boxes rfl m9abb_05bb_od3_g2_ok

private theorem m9abb_05bb_od4_g0_0 :
    m9abb_05bb_odBoxOk 4
      ⟨1555, 1558, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od4_g0_1 :
    m9abb_05bb_odBoxOk 4
      ⟨1558, 1561, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od4_g0_2 :
    m9abb_05bb_odBoxOk 4
      ⟨1561, 1564, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od4_g0_3 :
    m9abb_05bb_odBoxOk 4
      ⟨1564, 1567, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od4_g0_4 :
    m9abb_05bb_odBoxOk 4
      ⟨1567, 1570, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od4_g0_5 :
    m9abb_05bb_odBoxOk 4
      ⟨1570, 1573, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od4_g0_6 :
    m9abb_05bb_odBoxOk 4
      ⟨1573, 1576, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od4_g0_7 :
    m9abb_05bb_odBoxOk 4
      ⟨1576, 1579, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m9abb_05bb_od4_g0_boxes : List OddFastBox :=
  [⟨1555, 1558, 256, 42, 13, 1, false⟩, ⟨1558, 1561, 256, 42, 13, 1, false⟩,
   ⟨1561, 1564, 256, 42, 14, 1, false⟩, ⟨1564, 1567, 256, 42, 15, 1, false⟩,
   ⟨1567, 1570, 256, 42, 14, 1, false⟩, ⟨1570, 1573, 256, 42, 13, 1, false⟩,
   ⟨1573, 1576, 256, 42, 13, 1, false⟩, ⟨1576, 1579, 256, 42, 12, 1, false⟩]
private theorem m9abb_05bb_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9abb_05bb_pPos m9abb_05bb_pNeg m9abb_05bb_pPosCol m9abb_05bb_pNegCol
      16528 16544 44195 44220 32000 4 48 1 1579 256 1555 256 m9abb_05bb_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od4_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9abb_05bb_od4_g0 :
    OnRect 16528 16544 44195 44220 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9abb_05bb_alpha 48 1 4
        1555 256 1579 256) :=
  m9abb_05bb_gOddSeg 4 1555 256 (by decide) 1579 256 (by decide)
    m9abb_05bb_od4_g0_boxes rfl m9abb_05bb_od4_g0_ok

private theorem m9abb_05bb_od5_g0_0 :
    m9abb_05bb_odBoxOk 5
      ⟨3259, 3265, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od5_g0_1 :
    m9abb_05bb_odBoxOk 5
      ⟨3265, 3271, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od5_g0_2 :
    m9abb_05bb_odBoxOk 5
      ⟨3271, 3277, 512, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od5_g0_3 :
    m9abb_05bb_odBoxOk 5
      ⟨3277, 3283, 512, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od5_g0_4 :
    m9abb_05bb_odBoxOk 5
      ⟨3283, 3289, 512, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od5_g0_5 :
    m9abb_05bb_odBoxOk 5
      ⟨3289, 3295, 512, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od5_g0_6 :
    m9abb_05bb_odBoxOk 5
      ⟨3295, 3301, 512, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od5_g0_7 :
    m9abb_05bb_odBoxOk 5
      ⟨3301, 3307, 512, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od5_g0_8 :
    m9abb_05bb_odBoxOk 5
      ⟨3307, 3313, 512, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od5_g0_9 :
    m9abb_05bb_odBoxOk 5
      ⟨3313, 3319, 512, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od5_g0_10 :
    m9abb_05bb_odBoxOk 5
      ⟨3319, 3325, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od5_g0_11 :
    m9abb_05bb_odBoxOk 5
      ⟨3325, 3331, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od5_g0_12 :
    m9abb_05bb_odBoxOk 5
      ⟨3331, 3337, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od5_g0_13 :
    m9abb_05bb_odBoxOk 5
      ⟨3337, 3343, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od5_g0_14 :
    m9abb_05bb_odBoxOk 5
      ⟨3343, 3349, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od5_g0_15 :
    m9abb_05bb_odBoxOk 5
      ⟨3349, 3355, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m9abb_05bb_od5_g0_boxes : List OddFastBox :=
  [⟨3259, 3265, 512, 42, 12, 1, true⟩, ⟨3265, 3271, 512, 42, 12, 1, true⟩,
   ⟨3271, 3277, 512, 42, 13, 1, true⟩, ⟨3277, 3283, 512, 42, 13, 1, true⟩,
   ⟨3283, 3289, 512, 42, 13, 1, true⟩, ⟨3289, 3295, 512, 42, 13, 1, true⟩,
   ⟨3295, 3301, 512, 42, 13, 1, true⟩, ⟨3301, 3307, 512, 42, 13, 1, true⟩,
   ⟨3307, 3313, 512, 42, 13, 1, true⟩, ⟨3313, 3319, 512, 42, 13, 1, true⟩,
   ⟨3319, 3325, 512, 42, 12, 1, true⟩, ⟨3325, 3331, 512, 42, 12, 1, true⟩,
   ⟨3331, 3337, 512, 42, 13, 1, false⟩, ⟨3337, 3343, 512, 42, 12, 1, false⟩,
   ⟨3343, 3349, 512, 42, 12, 1, false⟩, ⟨3349, 3355, 512, 42, 12, 1, false⟩]
private theorem m9abb_05bb_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9abb_05bb_pPos m9abb_05bb_pNeg m9abb_05bb_pPosCol m9abb_05bb_pNegCol
      16528 16544 44195 44220 32000 5 48 1 3355 512 3259 512 m9abb_05bb_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem m9abb_05bb_od5_g0 :
    OnRect 16528 16544 44195 44220 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9abb_05bb_alpha 48 1 5
        3259 512 3355 512) :=
  m9abb_05bb_gOddSeg 5 3259 512 (by decide) 3355 512 (by decide)
    m9abb_05bb_od5_g0_boxes rfl m9abb_05bb_od5_g0_ok

private theorem m9abb_05bb_od5_g1_0 :
    m9abb_05bb_odBoxOk 5
      ⟨6976, 6991, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od5_g1_1 :
    m9abb_05bb_odBoxOk 5
      ⟨6991, 7006, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od5_g1_2 :
    m9abb_05bb_odBoxOk 5
      ⟨7006, 7021, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od5_g1_3 :
    m9abb_05bb_odBoxOk 5
      ⟨7021, 7036, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od5_g1_4 :
    m9abb_05bb_odBoxOk 5
      ⟨14072, 14087, 2048, 48, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od5_g1_5 :
    m9abb_05bb_odBoxOk 5
      ⟨14087, 14102, 2048, 48, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od5_g1_6 :
    m9abb_05bb_odBoxOk 5
      ⟨14102, 14117, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od5_g1_7 :
    m9abb_05bb_odBoxOk 5
      ⟨14117, 14132, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od5_g1_8 :
    m9abb_05bb_odBoxOk 5
      ⟨14132, 14147, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od5_g1_9 :
    m9abb_05bb_odBoxOk 5
      ⟨14147, 14162, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od5_g1_10 :
    m9abb_05bb_odBoxOk 5
      ⟨14162, 14177, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od5_g1_11 :
    m9abb_05bb_odBoxOk 5
      ⟨14177, 14192, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od5_g1_12 :
    m9abb_05bb_odBoxOk 5
      ⟨14192, 14207, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od5_g1_13 :
    m9abb_05bb_odBoxOk 5
      ⟨14207, 14222, 2048, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od5_g1_14 :
    m9abb_05bb_odBoxOk 5
      ⟨14222, 14237, 2048, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od5_g1_15 :
    m9abb_05bb_odBoxOk 5
      ⟨14237, 14252, 2048, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od5_g1_16 :
    m9abb_05bb_odBoxOk 5
      ⟨14252, 14267, 2048, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od5_g1_17 :
    m9abb_05bb_odBoxOk 5
      ⟨14267, 14282, 2048, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od5_g1_18 :
    m9abb_05bb_odBoxOk 5
      ⟨14282, 14297, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od5_g1_19 :
    m9abb_05bb_odBoxOk 5
      ⟨14297, 14312, 2048, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od5_g1_20 :
    m9abb_05bb_odBoxOk 5
      ⟨14312, 14327, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od5_g1_21 :
    m9abb_05bb_odBoxOk 5
      ⟨14327, 14342, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od5_g1_22 :
    m9abb_05bb_odBoxOk 5
      ⟨14342, 14357, 2048, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od5_g1_23 :
    m9abb_05bb_odBoxOk 5
      ⟨14357, 14372, 2048, 47, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od5_g1_24 :
    m9abb_05bb_odBoxOk 5
      ⟨7186, 7201, 1024, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od5_g1_25 :
    m9abb_05bb_odBoxOk 5
      ⟨7201, 7216, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
private def m9abb_05bb_od5_g1_boxes : List OddFastBox :=
  [⟨6976, 6991, 1024, 42, 13, 1, false⟩, ⟨6991, 7006, 1024, 42, 13, 1, false⟩,
   ⟨7006, 7021, 1024, 42, 14, 1, false⟩, ⟨7021, 7036, 1024, 42, 15, 1, false⟩,
   ⟨14072, 14087, 2048, 48, 12, 1, false⟩, ⟨14087, 14102, 2048, 48, 12, 1, false⟩,
   ⟨14102, 14117, 2048, 48, 13, 1, false⟩, ⟨14117, 14132, 2048, 48, 13, 1, false⟩,
   ⟨14132, 14147, 2048, 48, 13, 1, false⟩, ⟨14147, 14162, 2048, 48, 13, 1, false⟩,
   ⟨14162, 14177, 2048, 48, 14, 1, false⟩, ⟨14177, 14192, 2048, 48, 14, 1, false⟩,
   ⟨14192, 14207, 2048, 48, 14, 1, false⟩, ⟨14207, 14222, 2048, 48, 15, 1, false⟩,
   ⟨14222, 14237, 2048, 48, 16, 1, false⟩, ⟨14237, 14252, 2048, 48, 16, 1, false⟩,
   ⟨14252, 14267, 2048, 48, 16, 1, false⟩, ⟨14267, 14282, 2048, 48, 15, 1, false⟩,
   ⟨14282, 14297, 2048, 48, 14, 1, false⟩, ⟨14297, 14312, 2048, 48, 14, 1, false⟩,
   ⟨14312, 14327, 2048, 48, 13, 1, false⟩, ⟨14327, 14342, 2048, 48, 13, 1, false⟩,
   ⟨14342, 14357, 2048, 47, 13, 1, false⟩, ⟨14357, 14372, 2048, 47, 12, 1, false⟩,
   ⟨7186, 7201, 1024, 41, 15, 1, false⟩, ⟨7201, 7216, 1024, 41, 13, 1, false⟩]
private theorem m9abb_05bb_od5_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9abb_05bb_pPos m9abb_05bb_pNeg m9abb_05bb_pPosCol m9abb_05bb_pNegCol
      16528 16544 44195 44220 32000 5 48 1 7216 1024 6976 1024 m9abb_05bb_od5_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od5_g1_25 <|
  checkOddSegFast_nil (by decide)

private theorem m9abb_05bb_od5_g1 :
    OnRect 16528 16544 44195 44220 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9abb_05bb_alpha 48 1 5
        6976 1024 7216 1024) :=
  m9abb_05bb_gOddSeg 5 6976 1024 (by decide) 7216 1024 (by decide)
    m9abb_05bb_od5_g1_boxes rfl m9abb_05bb_od5_g1_ok

private theorem m9abb_05bb_od6_g0_0 :
    m9abb_05bb_odBoxOk 6
      ⟨3979, 3983, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_g0_1 :
    m9abb_05bb_odBoxOk 6
      ⟨3983, 3987, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_g0_2 :
    m9abb_05bb_odBoxOk 6
      ⟨3987, 3991, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_g0_3 :
    m9abb_05bb_odBoxOk 6
      ⟨3991, 3995, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_g0_4 :
    m9abb_05bb_odBoxOk 6
      ⟨3995, 3999, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_g0_5 :
    m9abb_05bb_odBoxOk 6
      ⟨3999, 4007, 512, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_g0_6 :
    m9abb_05bb_odBoxOk 6
      ⟨4007, 4011, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private def m9abb_05bb_od6_g0_boxes : List OddFastBox :=
  [⟨3979, 3983, 512, 41, 12, 1, false⟩, ⟨3983, 3987, 512, 41, 12, 1, false⟩,
   ⟨3987, 3991, 512, 41, 12, 1, false⟩, ⟨3991, 3995, 512, 41, 12, 1, false⟩,
   ⟨3995, 3999, 512, 41, 12, 1, false⟩, ⟨3999, 4007, 512, 41, 15, 1, false⟩,
   ⟨4007, 4011, 512, 41, 11, 1, false⟩]
private theorem m9abb_05bb_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9abb_05bb_pPos m9abb_05bb_pNeg m9abb_05bb_pPosCol m9abb_05bb_pNegCol
      16528 16544 44195 44220 32000 6 48 1 4011 512 3979 512 m9abb_05bb_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od6_g0_6 <|
  checkOddSegFast_nil (by decide)

private theorem m9abb_05bb_od6_g0 :
    OnRect 16528 16544 44195 44220 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9abb_05bb_alpha 48 1 6
        3979 512 4011 512) :=
  m9abb_05bb_gOddSeg 6 3979 512 (by decide) 4011 512 (by decide)
    m9abb_05bb_od6_g0_boxes rfl m9abb_05bb_od6_g0_ok

private theorem m9abb_05bb_od8_g0_0 :
    m9abb_05bb_odBoxOk 8
      ⟨2601, 2607, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od8_g0_1 :
    m9abb_05bb_odBoxOk 8
      ⟨2607, 2613, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private def m9abb_05bb_od8_g0_boxes : List OddFastBox :=
  [⟨2601, 2607, 256, 38, 11, 1, false⟩, ⟨2607, 2613, 256, 38, 11, 1, false⟩]
private theorem m9abb_05bb_od8_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9abb_05bb_pPos m9abb_05bb_pNeg m9abb_05bb_pPosCol m9abb_05bb_pNegCol
      16528 16544 44195 44220 32000 8 48 1 2613 256 2601 256 m9abb_05bb_od8_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od8_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9abb_05bb_od8_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m9abb_05bb_od8_g0 :
    OnRect 16528 16544 44195 44220 32000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9abb_05bb_alpha 48 1 8
        2601 256 2613 256) :=
  m9abb_05bb_gOddSeg 8 2601 256 (by decide) 2613 256 (by decide)
    m9abb_05bb_od8_g0_boxes rfl m9abb_05bb_od8_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
