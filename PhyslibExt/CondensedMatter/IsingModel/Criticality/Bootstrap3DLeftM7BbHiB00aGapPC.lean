/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiB00aCore

/-!
# Tile-level gap boxes for `m7bbhb_00a` (windows the parent `pcp103` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7bbhb_00a_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7bbhb_00a_m11 m7bbhb_00a_m12 m7bbhb_00a_m22
      m7bbhb_00a_m11Col m7bbhb_00a_m12Col m7bbhb_00a_m22Col
      m7bbhb_00a_hsI m7bbhb_00a_hσI m7bbhb_00a_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4096 4108 10950 10965 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7bbhb_00a_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7bbhb_00a_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7bbhb_00a_m11 m7bbhb_00a_m12 m7bbhb_00a_m22
    m7bbhb_00a_m11Col m7bbhb_00a_m12Col m7bbhb_00a_m22Col
    (by decide) (by decide) (by decide) m7bbhb_00a_mat_ok
    m7bbhb_00a_m11Col_ok m7bbhb_00a_m12Col_ok m7bbhb_00a_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7bbhb_00a_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7bbhb_00a_pPos m7bbhb_00a_pNeg
      m7bbhb_00a_pPosCol m7bbhb_00a_pNegCol
      4096 4108 10950 10965 8000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4096 4108 10950 10965 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bbhb_00a_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7bbhb_00a_δ0I.Mem s35_scale
      (((10950 + 10965 - (4096 + 4108) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7bbhb_00a_hδI.Mem s35_scale
      (((10965 - 10950 + (4108 - 4096) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7bbhb_00a_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7bbhb_00a_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7bbhb_00a_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7bbhb_00a_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7bbhb_00a_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7bbhb_00a_psi_ok
    m7bbhb_00a_pPosCol_ok m7bbhb_00a_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7bbhb_00a_od2_g0_0 :
    m7bbhb_00a_odBoxOk 2
      ⟨3589, 3621, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_1 :
    m7bbhb_00a_odBoxOk 2
      ⟨3621, 3653, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_2 :
    m7bbhb_00a_odBoxOk 2
      ⟨3653, 3669, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_3 :
    m7bbhb_00a_odBoxOk 2
      ⟨3669, 3685, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_4 :
    m7bbhb_00a_odBoxOk 2
      ⟨3685, 3701, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_5 :
    m7bbhb_00a_odBoxOk 2
      ⟨3701, 3717, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_6 :
    m7bbhb_00a_odBoxOk 2
      ⟨3717, 3733, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_7 :
    m7bbhb_00a_odBoxOk 2
      ⟨3733, 3749, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_8 :
    m7bbhb_00a_odBoxOk 2
      ⟨3749, 3765, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_9 :
    m7bbhb_00a_odBoxOk 2
      ⟨3765, 3781, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_10 :
    m7bbhb_00a_odBoxOk 2
      ⟨3781, 3797, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_11 :
    m7bbhb_00a_odBoxOk 2
      ⟨3797, 3813, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_12 :
    m7bbhb_00a_odBoxOk 2
      ⟨3813, 3829, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_13 :
    m7bbhb_00a_odBoxOk 2
      ⟨3829, 3845, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_14 :
    m7bbhb_00a_odBoxOk 2
      ⟨3845, 3861, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_15 :
    m7bbhb_00a_odBoxOk 2
      ⟨3861, 3877, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_16 :
    m7bbhb_00a_odBoxOk 2
      ⟨3877, 3893, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_17 :
    m7bbhb_00a_odBoxOk 2
      ⟨3893, 3909, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_18 :
    m7bbhb_00a_odBoxOk 2
      ⟨3909, 3925, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_19 :
    m7bbhb_00a_odBoxOk 2
      ⟨3925, 3941, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_20 :
    m7bbhb_00a_odBoxOk 2
      ⟨3941, 3957, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_21 :
    m7bbhb_00a_odBoxOk 2
      ⟨3957, 3973, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_22 :
    m7bbhb_00a_odBoxOk 2
      ⟨3973, 3989, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_23 :
    m7bbhb_00a_odBoxOk 2
      ⟨3989, 4005, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_24 :
    m7bbhb_00a_odBoxOk 2
      ⟨4005, 4021, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_25 :
    m7bbhb_00a_odBoxOk 2
      ⟨4021, 4037, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_26 :
    m7bbhb_00a_odBoxOk 2
      ⟨4037, 4053, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_27 :
    m7bbhb_00a_odBoxOk 2
      ⟨4053, 4069, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_28 :
    m7bbhb_00a_odBoxOk 2
      ⟨4069, 4085, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_29 :
    m7bbhb_00a_odBoxOk 2
      ⟨4085, 4101, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_30 :
    m7bbhb_00a_odBoxOk 2
      ⟨4101, 4117, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_31 :
    m7bbhb_00a_odBoxOk 2
      ⟨4117, 4133, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_32 :
    m7bbhb_00a_odBoxOk 2
      ⟨4133, 4149, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_33 :
    m7bbhb_00a_odBoxOk 2
      ⟨4149, 4165, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_34 :
    m7bbhb_00a_odBoxOk 2
      ⟨4165, 4181, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_35 :
    m7bbhb_00a_odBoxOk 2
      ⟨4181, 4197, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_36 :
    m7bbhb_00a_odBoxOk 2
      ⟨4197, 4213, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_37 :
    m7bbhb_00a_odBoxOk 2
      ⟨4213, 4229, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_38 :
    m7bbhb_00a_odBoxOk 2
      ⟨4229, 4245, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_39 :
    m7bbhb_00a_odBoxOk 2
      ⟨4245, 4261, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_40 :
    m7bbhb_00a_odBoxOk 2
      ⟨4261, 4277, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_41 :
    m7bbhb_00a_odBoxOk 2
      ⟨4277, 4293, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_42 :
    m7bbhb_00a_odBoxOk 2
      ⟨4293, 4309, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_43 :
    m7bbhb_00a_odBoxOk 2
      ⟨4309, 4325, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_44 :
    m7bbhb_00a_odBoxOk 2
      ⟨4325, 4341, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_45 :
    m7bbhb_00a_odBoxOk 2
      ⟨4341, 4373, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_46 :
    m7bbhb_00a_odBoxOk 2
      ⟨4373, 4405, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_47 :
    m7bbhb_00a_odBoxOk 2
      ⟨4405, 4437, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_48 :
    m7bbhb_00a_odBoxOk 2
      ⟨4437, 4469, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_49 :
    m7bbhb_00a_odBoxOk 2
      ⟨4469, 4501, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_50 :
    m7bbhb_00a_odBoxOk 2
      ⟨4501, 4533, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_51 :
    m7bbhb_00a_odBoxOk 2
      ⟨4533, 4565, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_52 :
    m7bbhb_00a_odBoxOk 2
      ⟨4565, 4597, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_53 :
    m7bbhb_00a_odBoxOk 2
      ⟨4597, 4629, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_54 :
    m7bbhb_00a_odBoxOk 2
      ⟨4629, 4661, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_55 :
    m7bbhb_00a_odBoxOk 2
      ⟨4661, 4693, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_56 :
    m7bbhb_00a_odBoxOk 2
      ⟨4693, 4725, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_57 :
    m7bbhb_00a_odBoxOk 2
      ⟨4725, 4757, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_58 :
    m7bbhb_00a_odBoxOk 2
      ⟨4757, 4789, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_59 :
    m7bbhb_00a_odBoxOk 2
      ⟨4789, 4821, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_60 :
    m7bbhb_00a_odBoxOk 2
      ⟨4821, 4853, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_61 :
    m7bbhb_00a_odBoxOk 2
      ⟨4853, 4885, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_g0_62 :
    m7bbhb_00a_odBoxOk 2
      ⟨4885, 4917, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def m7bbhb_00a_od2_g0_boxes : List OddFastBox :=
  [⟨3589, 3621, 1024, 45, 13, 1, false⟩, ⟨3621, 3653, 1024, 45, 14, 1, false⟩,
   ⟨3653, 3669, 1024, 45, 11, 1, false⟩, ⟨3669, 3685, 1024, 45, 12, 1, false⟩,
   ⟨3685, 3701, 1024, 45, 12, 1, false⟩, ⟨3701, 3717, 1024, 45, 12, 1, false⟩,
   ⟨3717, 3733, 1024, 45, 12, 1, false⟩, ⟨3733, 3749, 1024, 45, 12, 1, false⟩,
   ⟨3749, 3765, 1024, 45, 13, 1, false⟩, ⟨3765, 3781, 1024, 45, 13, 1, false⟩,
   ⟨3781, 3797, 1024, 45, 13, 1, false⟩, ⟨3797, 3813, 1024, 45, 13, 1, false⟩,
   ⟨3813, 3829, 1024, 45, 13, 1, false⟩, ⟨3829, 3845, 1024, 45, 13, 1, false⟩,
   ⟨3845, 3861, 1024, 45, 13, 1, false⟩, ⟨3861, 3877, 1024, 45, 13, 1, false⟩,
   ⟨3877, 3893, 1024, 45, 13, 1, false⟩, ⟨3893, 3909, 1024, 45, 13, 1, false⟩,
   ⟨3909, 3925, 1024, 45, 13, 1, false⟩, ⟨3925, 3941, 1024, 45, 13, 1, false⟩,
   ⟨3941, 3957, 1024, 45, 13, 1, false⟩, ⟨3957, 3973, 1024, 45, 13, 1, false⟩,
   ⟨3973, 3989, 1024, 45, 13, 1, false⟩, ⟨3989, 4005, 1024, 45, 13, 1, false⟩,
   ⟨4005, 4021, 1024, 45, 13, 1, false⟩, ⟨4021, 4037, 1024, 45, 13, 1, false⟩,
   ⟨4037, 4053, 1024, 45, 13, 1, false⟩, ⟨4053, 4069, 1024, 45, 13, 1, false⟩,
   ⟨4069, 4085, 1024, 45, 13, 1, false⟩, ⟨4085, 4101, 1024, 45, 13, 1, false⟩,
   ⟨4101, 4117, 1024, 44, 13, 1, false⟩, ⟨4117, 4133, 1024, 44, 13, 1, false⟩,
   ⟨4133, 4149, 1024, 44, 13, 1, false⟩, ⟨4149, 4165, 1024, 44, 13, 1, false⟩,
   ⟨4165, 4181, 1024, 44, 13, 1, false⟩, ⟨4181, 4197, 1024, 44, 13, 1, false⟩,
   ⟨4197, 4213, 1024, 44, 13, 1, false⟩, ⟨4213, 4229, 1024, 44, 13, 1, false⟩,
   ⟨4229, 4245, 1024, 44, 12, 1, false⟩, ⟨4245, 4261, 1024, 44, 12, 1, false⟩,
   ⟨4261, 4277, 1024, 44, 12, 1, false⟩, ⟨4277, 4293, 1024, 44, 12, 1, false⟩,
   ⟨4293, 4309, 1024, 44, 12, 1, false⟩, ⟨4309, 4325, 1024, 44, 12, 1, false⟩,
   ⟨4325, 4341, 1024, 44, 12, 1, false⟩, ⟨4341, 4373, 1024, 44, 15, 1, false⟩,
   ⟨4373, 4405, 1024, 44, 14, 1, false⟩, ⟨4405, 4437, 1024, 44, 14, 1, false⟩,
   ⟨4437, 4469, 1024, 44, 13, 1, false⟩, ⟨4469, 4501, 1024, 44, 13, 1, false⟩,
   ⟨4501, 4533, 1024, 44, 13, 1, false⟩, ⟨4533, 4565, 1024, 44, 13, 1, false⟩,
   ⟨4565, 4597, 1024, 44, 13, 1, false⟩, ⟨4597, 4629, 1024, 44, 13, 1, false⟩,
   ⟨4629, 4661, 1024, 44, 12, 1, false⟩, ⟨4661, 4693, 1024, 44, 12, 1, false⟩,
   ⟨4693, 4725, 1024, 44, 12, 1, false⟩, ⟨4725, 4757, 1024, 44, 12, 1, false⟩,
   ⟨4757, 4789, 1024, 44, 11, 1, false⟩, ⟨4789, 4821, 1024, 44, 11, 1, false⟩,
   ⟨4821, 4853, 1024, 44, 11, 1, false⟩, ⟨4853, 4885, 1024, 44, 11, 1, false⟩,
   ⟨4885, 4917, 1024, 44, 11, 1, false⟩]
private theorem m7bbhb_00a_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bbhb_00a_pPos m7bbhb_00a_pNeg m7bbhb_00a_pPosCol m7bbhb_00a_pNegCol
      4096 4108 10950 10965 8000 2 48 1 4917 1024 3589 1024 m7bbhb_00a_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od2_g0_62 <|
  checkOddSegFast_nil (by decide)

private theorem m7bbhb_00a_od2_g0 :
    OnRect 4096 4108 10950 10965 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bbhb_00a_alpha 48 1 2
        3589 1024 4917 1024) :=
  m7bbhb_00a_gOddSeg 2 3589 1024 (by decide) 4917 1024 (by decide)
    m7bbhb_00a_od2_g0_boxes rfl m7bbhb_00a_od2_g0_ok

private theorem m7bbhb_00a_od3_g0_0 :
    m7bbhb_00a_odBoxOk 3
      ⟨4383, 4415, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_g0_1 :
    m7bbhb_00a_odBoxOk 3
      ⟨4415, 4447, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_g0_2 :
    m7bbhb_00a_odBoxOk 3
      ⟨4447, 4479, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_g0_3 :
    m7bbhb_00a_odBoxOk 3
      ⟨4479, 4511, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_g0_4 :
    m7bbhb_00a_odBoxOk 3
      ⟨4511, 4543, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_g0_5 :
    m7bbhb_00a_odBoxOk 3
      ⟨4543, 4575, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_g0_6 :
    m7bbhb_00a_odBoxOk 3
      ⟨4575, 4607, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_g0_7 :
    m7bbhb_00a_odBoxOk 3
      ⟨4607, 4639, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_g0_8 :
    m7bbhb_00a_odBoxOk 3
      ⟨4639, 4655, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_g0_9 :
    m7bbhb_00a_odBoxOk 3
      ⟨4655, 4671, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_g0_10 :
    m7bbhb_00a_odBoxOk 3
      ⟨4671, 4687, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_g0_11 :
    m7bbhb_00a_odBoxOk 3
      ⟨4687, 4703, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_g0_12 :
    m7bbhb_00a_odBoxOk 3
      ⟨4703, 4719, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_g0_13 :
    m7bbhb_00a_odBoxOk 3
      ⟨4719, 4735, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_g0_14 :
    m7bbhb_00a_odBoxOk 3
      ⟨4735, 4751, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_g0_15 :
    m7bbhb_00a_odBoxOk 3
      ⟨4751, 4767, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_g0_16 :
    m7bbhb_00a_odBoxOk 3
      ⟨4767, 4783, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_g0_17 :
    m7bbhb_00a_odBoxOk 3
      ⟨4783, 4799, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_g0_18 :
    m7bbhb_00a_odBoxOk 3
      ⟨4799, 4815, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_g0_19 :
    m7bbhb_00a_odBoxOk 3
      ⟨4815, 4831, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_g0_20 :
    m7bbhb_00a_odBoxOk 3
      ⟨4831, 4847, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_g0_21 :
    m7bbhb_00a_odBoxOk 3
      ⟨4847, 4863, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_g0_22 :
    m7bbhb_00a_odBoxOk 3
      ⟨4863, 4879, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_g0_23 :
    m7bbhb_00a_odBoxOk 3
      ⟨4879, 4895, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_g0_24 :
    m7bbhb_00a_odBoxOk 3
      ⟨4895, 4911, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_g0_25 :
    m7bbhb_00a_odBoxOk 3
      ⟨4911, 4927, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_g0_26 :
    m7bbhb_00a_odBoxOk 3
      ⟨4927, 4943, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_g0_27 :
    m7bbhb_00a_odBoxOk 3
      ⟨4943, 4959, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_g0_28 :
    m7bbhb_00a_odBoxOk 3
      ⟨4959, 4975, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_g0_29 :
    m7bbhb_00a_odBoxOk 3
      ⟨4975, 4991, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_g0_30 :
    m7bbhb_00a_odBoxOk 3
      ⟨4991, 5023, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_g0_31 :
    m7bbhb_00a_odBoxOk 3
      ⟨5023, 5055, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_g0_32 :
    m7bbhb_00a_odBoxOk 3
      ⟨5055, 5087, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_g0_33 :
    m7bbhb_00a_odBoxOk 3
      ⟨5087, 5119, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_g0_34 :
    m7bbhb_00a_odBoxOk 3
      ⟨5119, 5151, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_g0_35 :
    m7bbhb_00a_odBoxOk 3
      ⟨5151, 5183, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_g0_36 :
    m7bbhb_00a_odBoxOk 3
      ⟨5183, 5215, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_g0_37 :
    m7bbhb_00a_odBoxOk 3
      ⟨5215, 5247, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_g0_38 :
    m7bbhb_00a_odBoxOk 3
      ⟨5247, 5279, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_g0_39 :
    m7bbhb_00a_odBoxOk 3
      ⟨5279, 5311, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od3_g0_40 :
    m7bbhb_00a_odBoxOk 3
      ⟨5311, 5343, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private def m7bbhb_00a_od3_g0_boxes : List OddFastBox :=
  [⟨4383, 4415, 1024, 44, 12, 1, true⟩, ⟨4415, 4447, 1024, 44, 12, 1, true⟩,
   ⟨4447, 4479, 1024, 44, 12, 1, true⟩, ⟨4479, 4511, 1024, 44, 12, 1, true⟩,
   ⟨4511, 4543, 1024, 44, 13, 1, true⟩, ⟨4543, 4575, 1024, 44, 13, 1, true⟩,
   ⟨4575, 4607, 1024, 44, 13, 1, true⟩, ⟨4607, 4639, 1024, 44, 13, 1, true⟩,
   ⟨4639, 4655, 1024, 44, 12, 1, false⟩, ⟨4655, 4671, 1024, 44, 12, 1, false⟩,
   ⟨4671, 4687, 1024, 44, 12, 1, false⟩, ⟨4687, 4703, 1024, 44, 12, 1, false⟩,
   ⟨4703, 4719, 1024, 44, 12, 1, false⟩, ⟨4719, 4735, 1024, 44, 12, 1, false⟩,
   ⟨4735, 4751, 1024, 44, 12, 1, false⟩, ⟨4751, 4767, 1024, 44, 12, 1, false⟩,
   ⟨4767, 4783, 1024, 44, 12, 1, false⟩, ⟨4783, 4799, 1024, 44, 12, 1, false⟩,
   ⟨4799, 4815, 1024, 44, 12, 1, false⟩, ⟨4815, 4831, 1024, 44, 12, 1, false⟩,
   ⟨4831, 4847, 1024, 44, 12, 1, false⟩, ⟨4847, 4863, 1024, 44, 12, 1, false⟩,
   ⟨4863, 4879, 1024, 44, 12, 1, false⟩, ⟨4879, 4895, 1024, 44, 12, 1, false⟩,
   ⟨4895, 4911, 1024, 44, 12, 1, false⟩, ⟨4911, 4927, 1024, 44, 12, 1, false⟩,
   ⟨4927, 4943, 1024, 44, 12, 1, false⟩, ⟨4943, 4959, 1024, 44, 12, 1, false⟩,
   ⟨4959, 4975, 1024, 44, 12, 1, false⟩, ⟨4975, 4991, 1024, 44, 12, 1, false⟩,
   ⟨4991, 5023, 1024, 44, 15, 1, false⟩, ⟨5023, 5055, 1024, 44, 14, 1, false⟩,
   ⟨5055, 5087, 1024, 44, 13, 1, false⟩, ⟨5087, 5119, 1024, 44, 13, 1, false⟩,
   ⟨5119, 5151, 1024, 44, 12, 1, false⟩, ⟨5151, 5183, 1024, 43, 12, 1, false⟩,
   ⟨5183, 5215, 1024, 43, 12, 1, false⟩, ⟨5215, 5247, 1024, 43, 12, 1, false⟩,
   ⟨5247, 5279, 1024, 43, 12, 1, false⟩, ⟨5279, 5311, 1024, 43, 11, 1, false⟩,
   ⟨5311, 5343, 1024, 43, 11, 1, false⟩]
private theorem m7bbhb_00a_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bbhb_00a_pPos m7bbhb_00a_pNeg m7bbhb_00a_pPosCol m7bbhb_00a_pNegCol
      4096 4108 10950 10965 8000 3 48 1 5343 1024 4383 1024 m7bbhb_00a_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od3_g0_40 <|
  checkOddSegFast_nil (by decide)

private theorem m7bbhb_00a_od3_g0 :
    OnRect 4096 4108 10950 10965 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bbhb_00a_alpha 48 1 3
        4383 1024 5343 1024) :=
  m7bbhb_00a_gOddSeg 3 4383 1024 (by decide) 5343 1024 (by decide)
    m7bbhb_00a_od3_g0_boxes rfl m7bbhb_00a_od3_g0_ok

private theorem m7bbhb_00a_od4_g0_0 :
    m7bbhb_00a_odBoxOk 4
      ⟨1543, 1548, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od4_g0_1 :
    m7bbhb_00a_odBoxOk 4
      ⟨1548, 1553, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od4_g0_2 :
    m7bbhb_00a_odBoxOk 4
      ⟨1553, 1558, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od4_g0_3 :
    m7bbhb_00a_odBoxOk 4
      ⟨1558, 1563, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od4_g0_4 :
    m7bbhb_00a_odBoxOk 4
      ⟨1563, 1568, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od4_g0_5 :
    m7bbhb_00a_odBoxOk 4
      ⟨1568, 1573, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od4_g0_6 :
    m7bbhb_00a_odBoxOk 4
      ⟨1573, 1578, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od4_g0_7 :
    m7bbhb_00a_odBoxOk 4
      ⟨1578, 1583, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private def m7bbhb_00a_od4_g0_boxes : List OddFastBox :=
  [⟨1543, 1548, 256, 42, 11, 1, false⟩, ⟨1548, 1553, 256, 42, 11, 1, false⟩,
   ⟨1553, 1558, 256, 42, 11, 1, false⟩, ⟨1558, 1563, 256, 42, 12, 1, false⟩,
   ⟨1563, 1568, 256, 42, 12, 1, false⟩, ⟨1568, 1573, 256, 42, 11, 1, false⟩,
   ⟨1573, 1578, 256, 42, 11, 1, false⟩, ⟨1578, 1583, 256, 42, 11, 1, false⟩]
private theorem m7bbhb_00a_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7bbhb_00a_pPos m7bbhb_00a_pNeg m7bbhb_00a_pPosCol m7bbhb_00a_pNegCol
      4096 4108 10950 10965 8000 4 48 1 1583 256 1543 256 m7bbhb_00a_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7bbhb_00a_od4_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m7bbhb_00a_od4_g0 :
    OnRect 4096 4108 10950 10965 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7bbhb_00a_alpha 48 1 4
        1543 256 1583 256) :=
  m7bbhb_00a_gOddSeg 4 1543 256 (by decide) 1583 256 (by decide)
    m7bbhb_00a_od4_g0_boxes rfl m7bbhb_00a_od4_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
