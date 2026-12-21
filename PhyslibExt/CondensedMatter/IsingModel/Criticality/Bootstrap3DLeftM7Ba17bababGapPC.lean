/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba17bababCore

/-!
# Tile-level gap boxes for `m7ba_17babab` (windows the parent `pcp041` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7ba_17babab_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7ba_17babab_m11 m7ba_17babab_m12 m7ba_17babab_m22
      m7ba_17babab_m11Col m7ba_17babab_m12Col m7ba_17babab_m22Col
      m7ba_17babab_hsI m7ba_17babab_hσI m7ba_17babab_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4108 4111 10675 10680 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7ba_17babab_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7ba_17babab_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7ba_17babab_m11 m7ba_17babab_m12 m7ba_17babab_m22
    m7ba_17babab_m11Col m7ba_17babab_m12Col m7ba_17babab_m22Col
    (by decide) (by decide) (by decide) m7ba_17babab_mat_ok
    m7ba_17babab_m11Col_ok m7ba_17babab_m12Col_ok m7ba_17babab_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7ba_17babab_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7ba_17babab_pPos m7ba_17babab_pNeg
      m7ba_17babab_pPosCol m7ba_17babab_pNegCol
      4108 4111 10675 10680 8000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4108 4111 10675 10680 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7ba_17babab_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7ba_17babab_δ0I.Mem s35_scale
      (((10675 + 10680 - (4108 + 4111) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7ba_17babab_hδI.Mem s35_scale
      (((10680 - 10675 + (4111 - 4108) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7ba_17babab_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7ba_17babab_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7ba_17babab_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7ba_17babab_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7ba_17babab_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7ba_17babab_psi_ok
    m7ba_17babab_pPosCol_ok m7ba_17babab_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7ba_17babab_od2_g0_0 :
    m7ba_17babab_odBoxOk 2
      ⟨3461, 3493, 1024, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_1 :
    m7ba_17babab_odBoxOk 2
      ⟨3493, 3525, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_2 :
    m7ba_17babab_odBoxOk 2
      ⟨3525, 3557, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_3 :
    m7ba_17babab_odBoxOk 2
      ⟨3557, 3589, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_4 :
    m7ba_17babab_odBoxOk 2
      ⟨3589, 3605, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_5 :
    m7ba_17babab_odBoxOk 2
      ⟨3605, 3621, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_6 :
    m7ba_17babab_odBoxOk 2
      ⟨3621, 3637, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_7 :
    m7ba_17babab_odBoxOk 2
      ⟨3637, 3653, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_8 :
    m7ba_17babab_odBoxOk 2
      ⟨3653, 3669, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_9 :
    m7ba_17babab_odBoxOk 2
      ⟨3669, 3685, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_10 :
    m7ba_17babab_odBoxOk 2
      ⟨3685, 3701, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_11 :
    m7ba_17babab_odBoxOk 2
      ⟨3701, 3717, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_12 :
    m7ba_17babab_odBoxOk 2
      ⟨3717, 3733, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_13 :
    m7ba_17babab_odBoxOk 2
      ⟨3733, 3749, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_14 :
    m7ba_17babab_odBoxOk 2
      ⟨3749, 3765, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_15 :
    m7ba_17babab_odBoxOk 2
      ⟨3765, 3781, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_16 :
    m7ba_17babab_odBoxOk 2
      ⟨3781, 3813, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_17 :
    m7ba_17babab_odBoxOk 2
      ⟨3813, 3845, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_18 :
    m7ba_17babab_odBoxOk 2
      ⟨3845, 3877, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_19 :
    m7ba_17babab_odBoxOk 2
      ⟨3877, 3909, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_20 :
    m7ba_17babab_odBoxOk 2
      ⟨3909, 3941, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_21 :
    m7ba_17babab_odBoxOk 2
      ⟨3941, 3973, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_22 :
    m7ba_17babab_odBoxOk 2
      ⟨3973, 4005, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_23 :
    m7ba_17babab_odBoxOk 2
      ⟨4005, 4037, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_24 :
    m7ba_17babab_odBoxOk 2
      ⟨4037, 4069, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_25 :
    m7ba_17babab_odBoxOk 2
      ⟨4069, 4101, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_26 :
    m7ba_17babab_odBoxOk 2
      ⟨4101, 4133, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_27 :
    m7ba_17babab_odBoxOk 2
      ⟨4133, 4165, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_28 :
    m7ba_17babab_odBoxOk 2
      ⟨4165, 4197, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_29 :
    m7ba_17babab_odBoxOk 2
      ⟨4197, 4213, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_30 :
    m7ba_17babab_odBoxOk 2
      ⟨4213, 4229, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_31 :
    m7ba_17babab_odBoxOk 2
      ⟨4229, 4245, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_32 :
    m7ba_17babab_odBoxOk 2
      ⟨4245, 4261, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_33 :
    m7ba_17babab_odBoxOk 2
      ⟨4261, 4277, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_34 :
    m7ba_17babab_odBoxOk 2
      ⟨4277, 4293, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_35 :
    m7ba_17babab_odBoxOk 2
      ⟨4293, 4309, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_36 :
    m7ba_17babab_odBoxOk 2
      ⟨4309, 4325, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_37 :
    m7ba_17babab_odBoxOk 2
      ⟨4325, 4341, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_38 :
    m7ba_17babab_odBoxOk 2
      ⟨4341, 4357, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_39 :
    m7ba_17babab_odBoxOk 2
      ⟨4357, 4373, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_40 :
    m7ba_17babab_odBoxOk 2
      ⟨4373, 4389, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_41 :
    m7ba_17babab_odBoxOk 2
      ⟨4389, 4405, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_42 :
    m7ba_17babab_odBoxOk 2
      ⟨4405, 4421, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_43 :
    m7ba_17babab_odBoxOk 2
      ⟨4421, 4437, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_44 :
    m7ba_17babab_odBoxOk 2
      ⟨4437, 4453, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_45 :
    m7ba_17babab_odBoxOk 2
      ⟨4453, 4469, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_46 :
    m7ba_17babab_odBoxOk 2
      ⟨4469, 4485, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_47 :
    m7ba_17babab_odBoxOk 2
      ⟨4485, 4501, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_48 :
    m7ba_17babab_odBoxOk 2
      ⟨4501, 4517, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_49 :
    m7ba_17babab_odBoxOk 2
      ⟨4517, 4533, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_50 :
    m7ba_17babab_odBoxOk 2
      ⟨4533, 4565, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_51 :
    m7ba_17babab_odBoxOk 2
      ⟨4565, 4597, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_52 :
    m7ba_17babab_odBoxOk 2
      ⟨4597, 4629, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_53 :
    m7ba_17babab_odBoxOk 2
      ⟨4629, 4661, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_54 :
    m7ba_17babab_odBoxOk 2
      ⟨4661, 4693, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_55 :
    m7ba_17babab_odBoxOk 2
      ⟨4693, 4725, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_56 :
    m7ba_17babab_odBoxOk 2
      ⟨4725, 4749, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od2_g0_57 :
    m7ba_17babab_odBoxOk 2
      ⟨4749, 4773, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private def m7ba_17babab_od2_g0_boxes : List OddFastBox :=
  [⟨3461, 3493, 1024, 45, 11, 1, true⟩, ⟨3493, 3525, 1024, 45, 12, 1, true⟩,
   ⟨3525, 3557, 1024, 45, 12, 1, true⟩, ⟨3557, 3589, 1024, 45, 13, 1, true⟩,
   ⟨3589, 3605, 1024, 45, 12, 1, false⟩, ⟨3605, 3621, 1024, 45, 12, 1, false⟩,
   ⟨3621, 3637, 1024, 45, 12, 1, false⟩, ⟨3637, 3653, 1024, 45, 12, 1, false⟩,
   ⟨3653, 3669, 1024, 45, 12, 1, false⟩, ⟨3669, 3685, 1024, 45, 12, 1, false⟩,
   ⟨3685, 3701, 1024, 45, 12, 1, false⟩, ⟨3701, 3717, 1024, 45, 12, 1, false⟩,
   ⟨3717, 3733, 1024, 45, 12, 1, false⟩, ⟨3733, 3749, 1024, 45, 11, 1, false⟩,
   ⟨3749, 3765, 1024, 45, 11, 1, false⟩, ⟨3765, 3781, 1024, 45, 11, 1, false⟩,
   ⟨3781, 3813, 1024, 45, 14, 1, false⟩, ⟨3813, 3845, 1024, 45, 13, 1, false⟩,
   ⟨3845, 3877, 1024, 45, 13, 1, false⟩, ⟨3877, 3909, 1024, 45, 13, 1, false⟩,
   ⟨3909, 3941, 1024, 45, 13, 1, false⟩, ⟨3941, 3973, 1024, 45, 12, 1, false⟩,
   ⟨3973, 4005, 1024, 45, 12, 1, false⟩, ⟨4005, 4037, 1024, 45, 12, 1, false⟩,
   ⟨4037, 4069, 1024, 45, 13, 1, false⟩, ⟨4069, 4101, 1024, 45, 13, 1, false⟩,
   ⟨4101, 4133, 1024, 44, 13, 1, false⟩, ⟨4133, 4165, 1024, 44, 13, 1, false⟩,
   ⟨4165, 4197, 1024, 44, 14, 1, false⟩, ⟨4197, 4213, 1024, 44, 11, 1, false⟩,
   ⟨4213, 4229, 1024, 44, 11, 1, false⟩, ⟨4229, 4245, 1024, 44, 11, 1, false⟩,
   ⟨4245, 4261, 1024, 44, 11, 1, false⟩, ⟨4261, 4277, 1024, 44, 11, 1, false⟩,
   ⟨4277, 4293, 1024, 44, 11, 1, false⟩, ⟨4293, 4309, 1024, 44, 12, 1, false⟩,
   ⟨4309, 4325, 1024, 44, 12, 1, false⟩, ⟨4325, 4341, 1024, 44, 12, 1, false⟩,
   ⟨4341, 4357, 1024, 44, 12, 1, false⟩, ⟨4357, 4373, 1024, 44, 12, 1, false⟩,
   ⟨4373, 4389, 1024, 44, 12, 1, false⟩, ⟨4389, 4405, 1024, 44, 12, 1, false⟩,
   ⟨4405, 4421, 1024, 44, 12, 1, false⟩, ⟨4421, 4437, 1024, 44, 12, 1, false⟩,
   ⟨4437, 4453, 1024, 44, 11, 1, false⟩, ⟨4453, 4469, 1024, 44, 11, 1, false⟩,
   ⟨4469, 4485, 1024, 44, 11, 1, false⟩, ⟨4485, 4501, 1024, 44, 11, 1, false⟩,
   ⟨4501, 4517, 1024, 44, 11, 1, false⟩, ⟨4517, 4533, 1024, 44, 11, 1, false⟩,
   ⟨4533, 4565, 1024, 44, 15, 1, false⟩, ⟨4565, 4597, 1024, 44, 13, 1, false⟩,
   ⟨4597, 4629, 1024, 44, 12, 1, false⟩, ⟨4629, 4661, 1024, 44, 12, 1, false⟩,
   ⟨4661, 4693, 1024, 44, 11, 1, false⟩, ⟨4693, 4725, 1024, 44, 11, 1, false⟩,
   ⟨4725, 4749, 1024, 44, 10, 1, false⟩, ⟨4749, 4773, 1024, 44, 10, 1, false⟩]
private theorem m7ba_17babab_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7ba_17babab_pPos m7ba_17babab_pNeg m7ba_17babab_pPosCol m7ba_17babab_pNegCol
      4108 4111 10675 10680 8000 2 48 1 4773 1024 3461 1024 m7ba_17babab_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od2_g0_57 <|
  checkOddSegFast_nil (by decide)

private theorem m7ba_17babab_od2_g0 :
    OnRect 4108 4111 10675 10680 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7ba_17babab_alpha 48 1 2
        3461 1024 4773 1024) :=
  m7ba_17babab_gOddSeg 2 3461 1024 (by decide) 4773 1024 (by decide)
    m7ba_17babab_od2_g0_boxes rfl m7ba_17babab_od2_g0_ok

private theorem m7ba_17babab_od3_g0_0 :
    m7ba_17babab_odBoxOk 3
      ⟨4725, 4761, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od3_g0_1 :
    m7ba_17babab_odBoxOk 3
      ⟨4761, 4797, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od3_g0_2 :
    m7ba_17babab_odBoxOk 3
      ⟨4797, 4833, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od3_g0_3 :
    m7ba_17babab_odBoxOk 3
      ⟨4833, 4869, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od3_g0_4 :
    m7ba_17babab_odBoxOk 3
      ⟨4869, 4905, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od3_g0_5 :
    m7ba_17babab_odBoxOk 3
      ⟨4905, 4941, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od3_g0_6 :
    m7ba_17babab_odBoxOk 3
      ⟨4941, 4959, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od3_g0_7 :
    m7ba_17babab_odBoxOk 3
      ⟨4959, 4977, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od3_g0_8 :
    m7ba_17babab_odBoxOk 3
      ⟨4977, 4995, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od3_g0_9 :
    m7ba_17babab_odBoxOk 3
      ⟨4995, 5013, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od3_g0_10 :
    m7ba_17babab_odBoxOk 3
      ⟨5013, 5031, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od3_g0_11 :
    m7ba_17babab_odBoxOk 3
      ⟨5031, 5049, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od3_g0_12 :
    m7ba_17babab_odBoxOk 3
      ⟨5049, 5067, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od3_g0_13 :
    m7ba_17babab_odBoxOk 3
      ⟨5067, 5085, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od3_g0_14 :
    m7ba_17babab_odBoxOk 3
      ⟨5085, 5103, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od3_g0_15 :
    m7ba_17babab_odBoxOk 3
      ⟨5103, 5121, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od3_g0_16 :
    m7ba_17babab_odBoxOk 3
      ⟨5121, 5139, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od3_g0_17 :
    m7ba_17babab_odBoxOk 3
      ⟨5139, 5157, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od3_g0_18 :
    m7ba_17babab_odBoxOk 3
      ⟨5157, 5175, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od3_g0_19 :
    m7ba_17babab_odBoxOk 3
      ⟨5175, 5193, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od3_g0_20 :
    m7ba_17babab_odBoxOk 3
      ⟨5193, 5229, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od3_g0_21 :
    m7ba_17babab_odBoxOk 3
      ⟨5229, 5265, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od3_g0_22 :
    m7ba_17babab_odBoxOk 3
      ⟨5265, 5301, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private def m7ba_17babab_od3_g0_boxes : List OddFastBox :=
  [⟨4725, 4761, 1024, 44, 12, 1, false⟩, ⟨4761, 4797, 1024, 44, 12, 1, false⟩,
   ⟨4797, 4833, 1024, 44, 12, 1, false⟩, ⟨4833, 4869, 1024, 44, 12, 1, false⟩,
   ⟨4869, 4905, 1024, 44, 13, 1, false⟩, ⟨4905, 4941, 1024, 44, 14, 1, false⟩,
   ⟨4941, 4959, 1024, 44, 11, 1, false⟩, ⟨4959, 4977, 1024, 44, 11, 1, false⟩,
   ⟨4977, 4995, 1024, 44, 11, 1, false⟩, ⟨4995, 5013, 1024, 44, 11, 1, false⟩,
   ⟨5013, 5031, 1024, 44, 11, 1, false⟩, ⟨5031, 5049, 1024, 44, 11, 1, false⟩,
   ⟨5049, 5067, 1024, 44, 11, 1, false⟩, ⟨5067, 5085, 1024, 44, 11, 1, false⟩,
   ⟨5085, 5103, 1024, 44, 11, 1, false⟩, ⟨5103, 5121, 1024, 44, 11, 1, false⟩,
   ⟨5121, 5139, 1024, 43, 11, 1, false⟩, ⟨5139, 5157, 1024, 43, 11, 1, false⟩,
   ⟨5157, 5175, 1024, 43, 11, 1, false⟩, ⟨5175, 5193, 1024, 43, 11, 1, false⟩,
   ⟨5193, 5229, 1024, 43, 14, 1, false⟩, ⟨5229, 5265, 1024, 43, 12, 1, false⟩,
   ⟨5265, 5301, 1024, 43, 12, 1, false⟩]
private theorem m7ba_17babab_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7ba_17babab_pPos m7ba_17babab_pNeg m7ba_17babab_pPosCol m7ba_17babab_pNegCol
      4108 4111 10675 10680 8000 3 48 1 5301 1024 4725 1024 m7ba_17babab_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od3_g0_22 <|
  checkOddSegFast_nil (by decide)

private theorem m7ba_17babab_od3_g0 :
    OnRect 4108 4111 10675 10680 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7ba_17babab_alpha 48 1 3
        4725 1024 5301 1024) :=
  m7ba_17babab_gOddSeg 3 4725 1024 (by decide) 5301 1024 (by decide)
    m7ba_17babab_od3_g0_boxes rfl m7ba_17babab_od3_g0_ok

private theorem m7ba_17babab_od4_g0_0 :
    m7ba_17babab_odBoxOk 4
      ⟨6169, 6197, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od4_g0_1 :
    m7ba_17babab_odBoxOk 4
      ⟨6197, 6211, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od4_g0_2 :
    m7ba_17babab_odBoxOk 4
      ⟨6211, 6225, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od4_g0_3 :
    m7ba_17babab_odBoxOk 4
      ⟨6225, 6239, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od4_g0_4 :
    m7ba_17babab_odBoxOk 4
      ⟨6239, 6253, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17babab_od4_g0_5 :
    m7ba_17babab_odBoxOk 4
      ⟨6253, 6281, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private def m7ba_17babab_od4_g0_boxes : List OddFastBox :=
  [⟨6169, 6197, 1024, 42, 13, 1, false⟩, ⟨6197, 6211, 1024, 42, 11, 1, false⟩,
   ⟨6211, 6225, 1024, 42, 11, 1, false⟩, ⟨6225, 6239, 1024, 42, 11, 1, false⟩,
   ⟨6239, 6253, 1024, 42, 11, 1, false⟩, ⟨6253, 6281, 1024, 42, 13, 1, false⟩]
private theorem m7ba_17babab_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7ba_17babab_pPos m7ba_17babab_pNeg m7ba_17babab_pPosCol m7ba_17babab_pNegCol
      4108 4111 10675 10680 8000 4 48 1 6281 1024 6169 1024 m7ba_17babab_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7ba_17babab_od4_g0_5 <|
  checkOddSegFast_nil (by decide)

private theorem m7ba_17babab_od4_g0 :
    OnRect 4108 4111 10675 10680 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7ba_17babab_alpha 48 1 4
        6169 1024 6281 1024) :=
  m7ba_17babab_gOddSeg 4 6169 1024 (by decide) 6281 1024 (by decide)
    m7ba_17babab_od4_g0_boxes rfl m7ba_17babab_od4_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
