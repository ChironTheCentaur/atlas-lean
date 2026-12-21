/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo04bCore

/-!
# Tile-level gap boxes for `m7bblo_04b` (windows the parent `pcp104` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7bblo_04b_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7bblo_04b_m11 m7bblo_04b_m12 m7bblo_04b_m22
      m7bblo_04b_m11Col m7bblo_04b_m12Col m7bblo_04b_m22Col
      m7bblo_04b_hsI m7bblo_04b_hσI m7bblo_04b_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4096 4108 10815 10830 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7bblo_04b_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7bblo_04b_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7bblo_04b_m11 m7bblo_04b_m12 m7bblo_04b_m22
    m7bblo_04b_m11Col m7bblo_04b_m12Col m7bblo_04b_m22Col
    (by decide) (by decide) (by decide) m7bblo_04b_mat_ok
    m7bblo_04b_m11Col_ok m7bblo_04b_m12Col_ok m7bblo_04b_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7bblo_04b_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7bblo_04b_pPos m7bblo_04b_pNeg
      m7bblo_04b_pPosCol m7bblo_04b_pNegCol
      4096 4108 10815 10830 8000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4096 4108 10815 10830 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bblo_04b_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7bblo_04b_δ0I.Mem s35_scale
      (((10815 + 10830 - (4096 + 4108) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7bblo_04b_hδI.Mem s35_scale
      (((10830 - 10815 + (4108 - 4096) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7bblo_04b_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7bblo_04b_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7bblo_04b_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7bblo_04b_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7bblo_04b_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7bblo_04b_psi_ok
    m7bblo_04b_pPosCol_ok m7bblo_04b_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7bblo_04b_od2_g0_0 :
    m7bblo_04b_odBoxOk 2
      ⟨3649, 3665, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_1 :
    m7bblo_04b_odBoxOk 2
      ⟨3665, 3681, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_2 :
    m7bblo_04b_odBoxOk 2
      ⟨3681, 3697, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_3 :
    m7bblo_04b_odBoxOk 2
      ⟨3697, 3713, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_4 :
    m7bblo_04b_odBoxOk 2
      ⟨3713, 3729, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_5 :
    m7bblo_04b_odBoxOk 2
      ⟨3729, 3745, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_6 :
    m7bblo_04b_odBoxOk 2
      ⟨3745, 3761, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_7 :
    m7bblo_04b_odBoxOk 2
      ⟨3761, 3777, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_8 :
    m7bblo_04b_odBoxOk 2
      ⟨3777, 3793, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_9 :
    m7bblo_04b_odBoxOk 2
      ⟨3793, 3809, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_10 :
    m7bblo_04b_odBoxOk 2
      ⟨3809, 3825, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_11 :
    m7bblo_04b_odBoxOk 2
      ⟨3825, 3841, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_12 :
    m7bblo_04b_odBoxOk 2
      ⟨3841, 3857, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_13 :
    m7bblo_04b_odBoxOk 2
      ⟨3857, 3873, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_14 :
    m7bblo_04b_odBoxOk 2
      ⟨3873, 3889, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_15 :
    m7bblo_04b_odBoxOk 2
      ⟨3889, 3905, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_16 :
    m7bblo_04b_odBoxOk 2
      ⟨3905, 3921, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_17 :
    m7bblo_04b_odBoxOk 2
      ⟨3921, 3937, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_18 :
    m7bblo_04b_odBoxOk 2
      ⟨3937, 3953, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_19 :
    m7bblo_04b_odBoxOk 2
      ⟨3953, 3969, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_20 :
    m7bblo_04b_odBoxOk 2
      ⟨3969, 3985, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_21 :
    m7bblo_04b_odBoxOk 2
      ⟨3985, 4001, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_22 :
    m7bblo_04b_odBoxOk 2
      ⟨4001, 4017, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_23 :
    m7bblo_04b_odBoxOk 2
      ⟨4017, 4033, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_24 :
    m7bblo_04b_odBoxOk 2
      ⟨4033, 4049, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_25 :
    m7bblo_04b_odBoxOk 2
      ⟨4049, 4065, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_26 :
    m7bblo_04b_odBoxOk 2
      ⟨4065, 4081, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_27 :
    m7bblo_04b_odBoxOk 2
      ⟨4081, 4097, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_28 :
    m7bblo_04b_odBoxOk 2
      ⟨4097, 4113, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_29 :
    m7bblo_04b_odBoxOk 2
      ⟨4113, 4129, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_30 :
    m7bblo_04b_odBoxOk 2
      ⟨4129, 4145, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_31 :
    m7bblo_04b_odBoxOk 2
      ⟨4145, 4161, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_32 :
    m7bblo_04b_odBoxOk 2
      ⟨4161, 4177, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_33 :
    m7bblo_04b_odBoxOk 2
      ⟨4177, 4193, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_34 :
    m7bblo_04b_odBoxOk 2
      ⟨4193, 4209, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_35 :
    m7bblo_04b_odBoxOk 2
      ⟨4209, 4225, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_36 :
    m7bblo_04b_odBoxOk 2
      ⟨4225, 4241, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_37 :
    m7bblo_04b_odBoxOk 2
      ⟨4241, 4257, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_38 :
    m7bblo_04b_odBoxOk 2
      ⟨4257, 4273, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_39 :
    m7bblo_04b_odBoxOk 2
      ⟨4273, 4289, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_40 :
    m7bblo_04b_odBoxOk 2
      ⟨4289, 4305, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_41 :
    m7bblo_04b_odBoxOk 2
      ⟨4305, 4321, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_42 :
    m7bblo_04b_odBoxOk 2
      ⟨4321, 4337, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_43 :
    m7bblo_04b_odBoxOk 2
      ⟨4337, 4353, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_44 :
    m7bblo_04b_odBoxOk 2
      ⟨4353, 4369, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_45 :
    m7bblo_04b_odBoxOk 2
      ⟨4369, 4385, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_46 :
    m7bblo_04b_odBoxOk 2
      ⟨4385, 4401, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_47 :
    m7bblo_04b_odBoxOk 2
      ⟨4401, 4417, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_48 :
    m7bblo_04b_odBoxOk 2
      ⟨4417, 4433, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_49 :
    m7bblo_04b_odBoxOk 2
      ⟨4433, 4449, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_50 :
    m7bblo_04b_odBoxOk 2
      ⟨4449, 4465, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_51 :
    m7bblo_04b_odBoxOk 2
      ⟨4465, 4481, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_52 :
    m7bblo_04b_odBoxOk 2
      ⟨4481, 4497, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_53 :
    m7bblo_04b_odBoxOk 2
      ⟨4497, 4513, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_54 :
    m7bblo_04b_odBoxOk 2
      ⟨4513, 4529, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_55 :
    m7bblo_04b_odBoxOk 2
      ⟨4529, 4545, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_56 :
    m7bblo_04b_odBoxOk 2
      ⟨4545, 4561, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_57 :
    m7bblo_04b_odBoxOk 2
      ⟨4561, 4577, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_58 :
    m7bblo_04b_odBoxOk 2
      ⟨4577, 4593, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_59 :
    m7bblo_04b_odBoxOk 2
      ⟨4593, 4609, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_60 :
    m7bblo_04b_odBoxOk 2
      ⟨4609, 4625, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_61 :
    m7bblo_04b_odBoxOk 2
      ⟨4625, 4641, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_62 :
    m7bblo_04b_odBoxOk 2
      ⟨4641, 4657, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_63 :
    m7bblo_04b_odBoxOk 2
      ⟨4657, 4689, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_64 :
    m7bblo_04b_odBoxOk 2
      ⟨4689, 4721, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_65 :
    m7bblo_04b_odBoxOk 2
      ⟨4721, 4753, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od2_g0_66 :
    m7bblo_04b_odBoxOk 2
      ⟨4753, 4785, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m7bblo_04b_od2_g0_boxes : List OddFastBox :=
  [⟨3649, 3665, 1024, 45, 12, 1, false⟩, ⟨3665, 3681, 1024, 45, 12, 1, false⟩,
   ⟨3681, 3697, 1024, 45, 13, 1, false⟩, ⟨3697, 3713, 1024, 45, 13, 1, false⟩,
   ⟨3713, 3729, 1024, 45, 13, 1, false⟩, ⟨3729, 3745, 1024, 45, 13, 1, false⟩,
   ⟨3745, 3761, 1024, 45, 13, 1, false⟩, ⟨3761, 3777, 1024, 45, 13, 1, false⟩,
   ⟨3777, 3793, 1024, 45, 13, 1, false⟩, ⟨3793, 3809, 1024, 45, 13, 1, false⟩,
   ⟨3809, 3825, 1024, 45, 13, 1, false⟩, ⟨3825, 3841, 1024, 45, 13, 1, false⟩,
   ⟨3841, 3857, 1024, 45, 13, 1, false⟩, ⟨3857, 3873, 1024, 45, 13, 1, false⟩,
   ⟨3873, 3889, 1024, 45, 13, 1, false⟩, ⟨3889, 3905, 1024, 45, 13, 1, false⟩,
   ⟨3905, 3921, 1024, 45, 13, 1, false⟩, ⟨3921, 3937, 1024, 45, 13, 1, false⟩,
   ⟨3937, 3953, 1024, 45, 13, 1, false⟩, ⟨3953, 3969, 1024, 45, 13, 1, false⟩,
   ⟨3969, 3985, 1024, 45, 13, 1, false⟩, ⟨3985, 4001, 1024, 45, 13, 1, false⟩,
   ⟨4001, 4017, 1024, 45, 13, 1, false⟩, ⟨4017, 4033, 1024, 45, 13, 1, false⟩,
   ⟨4033, 4049, 1024, 45, 13, 1, false⟩, ⟨4049, 4065, 1024, 45, 13, 1, false⟩,
   ⟨4065, 4081, 1024, 45, 13, 1, false⟩, ⟨4081, 4097, 1024, 45, 13, 1, false⟩,
   ⟨4097, 4113, 1024, 44, 13, 1, false⟩, ⟨4113, 4129, 1024, 44, 13, 1, false⟩,
   ⟨4129, 4145, 1024, 44, 13, 1, false⟩, ⟨4145, 4161, 1024, 44, 13, 1, false⟩,
   ⟨4161, 4177, 1024, 44, 13, 1, false⟩, ⟨4177, 4193, 1024, 44, 13, 1, false⟩,
   ⟨4193, 4209, 1024, 44, 13, 1, false⟩, ⟨4209, 4225, 1024, 44, 13, 1, false⟩,
   ⟨4225, 4241, 1024, 44, 13, 1, false⟩, ⟨4241, 4257, 1024, 44, 13, 1, false⟩,
   ⟨4257, 4273, 1024, 44, 13, 1, false⟩, ⟨4273, 4289, 1024, 44, 13, 1, false⟩,
   ⟨4289, 4305, 1024, 44, 13, 1, false⟩, ⟨4305, 4321, 1024, 44, 13, 1, false⟩,
   ⟨4321, 4337, 1024, 44, 13, 1, false⟩, ⟨4337, 4353, 1024, 44, 13, 1, false⟩,
   ⟨4353, 4369, 1024, 44, 13, 1, false⟩, ⟨4369, 4385, 1024, 44, 13, 1, false⟩,
   ⟨4385, 4401, 1024, 44, 13, 1, false⟩, ⟨4401, 4417, 1024, 44, 13, 1, false⟩,
   ⟨4417, 4433, 1024, 44, 13, 1, false⟩, ⟨4433, 4449, 1024, 44, 13, 1, false⟩,
   ⟨4449, 4465, 1024, 44, 13, 1, false⟩, ⟨4465, 4481, 1024, 44, 13, 1, false⟩,
   ⟨4481, 4497, 1024, 44, 13, 1, false⟩, ⟨4497, 4513, 1024, 44, 13, 1, false⟩,
   ⟨4513, 4529, 1024, 44, 13, 1, false⟩, ⟨4529, 4545, 1024, 44, 13, 1, false⟩,
   ⟨4545, 4561, 1024, 44, 13, 1, false⟩, ⟨4561, 4577, 1024, 44, 13, 1, false⟩,
   ⟨4577, 4593, 1024, 44, 13, 1, false⟩, ⟨4593, 4609, 1024, 44, 12, 1, false⟩,
   ⟨4609, 4625, 1024, 44, 12, 1, false⟩, ⟨4625, 4641, 1024, 44, 12, 1, false⟩,
   ⟨4641, 4657, 1024, 44, 12, 1, false⟩, ⟨4657, 4689, 1024, 44, 14, 1, false⟩,
   ⟨4689, 4721, 1024, 44, 13, 1, false⟩, ⟨4721, 4753, 1024, 44, 13, 1, false⟩,
   ⟨4753, 4785, 1024, 44, 12, 1, false⟩]
private theorem m7bblo_04b_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bblo_04b_pPos m7bblo_04b_pNeg m7bblo_04b_pPosCol m7bblo_04b_pNegCol
      4096 4108 10815 10830 8000 2 48 1 4785 1024 3649 1024 m7bblo_04b_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od2_g0_66 <|
  checkOddSegFast_nil (by decide)

private theorem m7bblo_04b_od2_g0 :
    OnRect 4096 4108 10815 10830 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bblo_04b_alpha 48 1 2
        3649 1024 4785 1024) :=
  m7bblo_04b_gOddSeg 2 3649 1024 (by decide) 4785 1024 (by decide)
    m7bblo_04b_od2_g0_boxes rfl m7bblo_04b_od2_g0_ok

private theorem m7bblo_04b_od3_g0_0 :
    m7bblo_04b_odBoxOk 3
      ⟨2304, 2313, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od3_g0_1 :
    m7bblo_04b_odBoxOk 3
      ⟨2313, 2322, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od3_g0_2 :
    m7bblo_04b_odBoxOk 3
      ⟨2322, 2331, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od3_g0_3 :
    m7bblo_04b_odBoxOk 3
      ⟨2331, 2340, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od3_g0_4 :
    m7bblo_04b_odBoxOk 3
      ⟨2340, 2349, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od3_g0_5 :
    m7bblo_04b_odBoxOk 3
      ⟨2349, 2358, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od3_g0_6 :
    m7bblo_04b_odBoxOk 3
      ⟨2358, 2367, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od3_g0_7 :
    m7bblo_04b_odBoxOk 3
      ⟨2367, 2376, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m7bblo_04b_od3_g0_boxes : List OddFastBox :=
  [⟨2304, 2313, 512, 44, 12, 1, false⟩, ⟨2313, 2322, 512, 44, 12, 1, false⟩,
   ⟨2322, 2331, 512, 44, 12, 1, false⟩, ⟨2331, 2340, 512, 44, 12, 1, false⟩,
   ⟨2340, 2349, 512, 44, 12, 1, false⟩, ⟨2349, 2358, 512, 44, 12, 1, false⟩,
   ⟨2358, 2367, 512, 44, 12, 1, false⟩, ⟨2367, 2376, 512, 44, 12, 1, false⟩]
private theorem m7bblo_04b_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bblo_04b_pPos m7bblo_04b_pNeg m7bblo_04b_pPosCol m7bblo_04b_pNegCol
      4096 4108 10815 10830 8000 3 48 1 2376 512 2304 512 m7bblo_04b_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od3_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m7bblo_04b_od3_g0 :
    OnRect 4096 4108 10815 10830 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bblo_04b_alpha 48 1 3
        2304 512 2376 512) :=
  m7bblo_04b_gOddSeg 3 2304 512 (by decide) 2376 512 (by decide)
    m7bblo_04b_od3_g0_boxes rfl m7bblo_04b_od3_g0_ok

private theorem m7bblo_04b_od3_g1_0 :
    m7bblo_04b_odBoxOk 3
      ⟨5021, 5039, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od3_g1_1 :
    m7bblo_04b_odBoxOk 3
      ⟨5039, 5075, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od3_g1_2 :
    m7bblo_04b_odBoxOk 3
      ⟨5075, 5111, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od3_g1_3 :
    m7bblo_04b_odBoxOk 3
      ⟨5111, 5138, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_04b_od3_g1_4 :
    m7bblo_04b_odBoxOk 3
      ⟨5138, 5165, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private def m7bblo_04b_od3_g1_boxes : List OddFastBox :=
  [⟨5021, 5039, 1024, 44, 12, 1, false⟩, ⟨5039, 5075, 1024, 44, 14, 1, false⟩,
   ⟨5075, 5111, 1024, 44, 14, 1, false⟩, ⟨5111, 5138, 1024, 44, 12, 1, false⟩,
   ⟨5138, 5165, 1024, 43, 12, 1, false⟩]
private theorem m7bblo_04b_od3_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bblo_04b_pPos m7bblo_04b_pNeg m7bblo_04b_pPosCol m7bblo_04b_pNegCol
      4096 4108 10815 10830 8000 3 48 1 5165 1024 5021 1024 m7bblo_04b_od3_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od3_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od3_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od3_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od3_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7bblo_04b_od3_g1_4 <|
  checkOddSegFast_nil (by decide)

private theorem m7bblo_04b_od3_g1 :
    OnRect 4096 4108 10815 10830 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bblo_04b_alpha 48 1 3
        5021 1024 5165 1024) :=
  m7bblo_04b_gOddSeg 3 5021 1024 (by decide) 5165 1024 (by decide)
    m7bblo_04b_od3_g1_boxes rfl m7bblo_04b_od3_g1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
