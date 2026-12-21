/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B28aCore

/-!
# Tile-level gap boxes for `m8b_28a` (windows the parent `pcp035` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m8b_28a_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m8b_28a_m11 m8b_28a_m12 m8b_28a_m22
      m8b_28a_m11Col m8b_28a_m12Col m8b_28a_m22Col
      m8b_28a_hsI m8b_28a_hσI m8b_28a_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1032 1034 2680 2685 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8b_28a_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m8b_28a_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m8b_28a_m11 m8b_28a_m12 m8b_28a_m22
    m8b_28a_m11Col m8b_28a_m12Col m8b_28a_m22Col
    (by decide) (by decide) (by decide) m8b_28a_mat_ok
    m8b_28a_m11Col_ok m8b_28a_m12Col_ok m8b_28a_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m8b_28a_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m8b_28a_pPos m8b_28a_pNeg
      m8b_28a_pPosCol m8b_28a_pNegCol
      1032 1034 2680 2685 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1032 1034 2680 2685 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_28a_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m8b_28a_δ0I.Mem s35_scale
      (((2680 + 2685 - (1032 + 1034) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m8b_28a_hδI.Mem s35_scale
      (((2685 - 2680 + (1034 - 1032) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m8b_28a_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m8b_28a_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m8b_28a_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m8b_28a_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m8b_28a_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m8b_28a_psi_ok
    m8b_28a_pPosCol_ok m8b_28a_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m8b_28a_ev4_g0_0 :
    m8b_28a_evBoxOk 4
      ⟨5339, 5349, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_28a_ev4_g0_1 :
    m8b_28a_evBoxOk 4
      ⟨5349, 5359, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_28a_ev4_g0_2 :
    m8b_28a_evBoxOk 4
      ⟨5359, 5369, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_28a_ev4_g0_3 :
    m8b_28a_evBoxOk 4
      ⟨5369, 5379, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_28a_ev4_g0_4 :
    m8b_28a_evBoxOk 4
      ⟨5379, 5389, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_28a_ev4_g0_5 :
    m8b_28a_evBoxOk 4
      ⟨5389, 5399, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_28a_ev4_g0_6 :
    m8b_28a_evBoxOk 4
      ⟨5399, 5409, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_28a_ev4_g0_7 :
    m8b_28a_evBoxOk 4
      ⟨5409, 5419, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
private def m8b_28a_ev4_g0_boxes : List EvenFastBox :=
  [⟨5339, 5349, 1024, 22, 7, 1⟩, ⟨5349, 5359, 1024, 22, 7, 1⟩, ⟨5359, 5369, 1024, 22, 7, 1⟩,
   ⟨5369, 5379, 1024, 22, 7, 1⟩, ⟨5379, 5389, 1024, 22, 7, 1⟩, ⟨5389, 5399, 1024, 22, 7, 1⟩,
   ⟨5399, 5409, 1024, 22, 7, 1⟩, ⟨5409, 5419, 1024, 22, 6, 1⟩]
private theorem m8b_28a_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m8b_28a_m11 m8b_28a_m12 m8b_28a_m22
      m8b_28a_m11Col m8b_28a_m12Col m8b_28a_m22Col
      m8b_28a_hsI m8b_28a_hσI m8b_28a_heI
      4 48 1 5419 1024 5339 1024 m8b_28a_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m8b_28a_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_28a_ev4_g0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_28a_ev4_g0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_28a_ev4_g0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_28a_ev4_g0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_28a_ev4_g0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_28a_ev4_g0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_28a_ev4_g0_7 <|
  checkEvenSegFast_nil (by decide)

private theorem m8b_28a_ev4_g0 :
    OnRect 1032 1034 2680 2685 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8b_28a_alpha 48 1 4
        5339 1024 5419 1024) :=
  m8b_28a_gEvenSeg 4 5339 1024 (by decide) 5419 1024 (by decide)
    m8b_28a_ev4_g0_boxes rfl m8b_28a_ev4_g0_ok

private theorem m8b_28a_od0_g0_0 :
    m8b_28a_odBoxOk 0
      ⟨48, 49, 16, 45, 11, 1, false⟩ = true := by
  decide +kernel
private def m8b_28a_od0_g0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 11, 1, false⟩]
private theorem m8b_28a_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_28a_pPos m8b_28a_pNeg m8b_28a_pPosCol m8b_28a_pNegCol
      1032 1034 2680 2685 2000 0 48 1 49 16 48 16 m8b_28a_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_28a_od0_g0 :
    OnRect 1032 1034 2680 2685 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_28a_alpha 48 1 0
        48 16 49 16) :=
  m8b_28a_gOddSeg 0 48 16 (by decide) 49 16 (by decide)
    m8b_28a_od0_g0_boxes rfl m8b_28a_od0_g0_ok

private theorem m8b_28a_od1_g0_0 :
    m8b_28a_odBoxOk 1
      ⟨128, 129, 64, 46, 12, 1, true⟩ = true := by
  decide +kernel
private def m8b_28a_od1_g0_boxes : List OddFastBox :=
  [⟨128, 129, 64, 46, 12, 1, true⟩]
private theorem m8b_28a_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_28a_pPos m8b_28a_pNeg m8b_28a_pPosCol m8b_28a_pNegCol
      1032 1034 2680 2685 2000 1 48 1 129 64 128 64 m8b_28a_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od1_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_28a_od1_g0 :
    OnRect 1032 1034 2680 2685 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_28a_alpha 48 1 1
        128 64 129 64) :=
  m8b_28a_gOddSeg 1 128 64 (by decide) 129 64 (by decide)
    m8b_28a_od1_g0_boxes rfl m8b_28a_od1_g0_ok

private theorem m8b_28a_od2_g0_0 :
    m8b_28a_odBoxOk 2
      ⟨3301, 3365, 1024, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_1 :
    m8b_28a_odBoxOk 2
      ⟨3365, 3429, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_2 :
    m8b_28a_odBoxOk 2
      ⟨3429, 3493, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_3 :
    m8b_28a_odBoxOk 2
      ⟨3493, 3525, 1024, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_4 :
    m8b_28a_odBoxOk 2
      ⟨3525, 3557, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_5 :
    m8b_28a_odBoxOk 2
      ⟨3557, 3589, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_6 :
    m8b_28a_odBoxOk 2
      ⟨3589, 3621, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_7 :
    m8b_28a_odBoxOk 2
      ⟨3621, 3637, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_8 :
    m8b_28a_odBoxOk 2
      ⟨3637, 3653, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_9 :
    m8b_28a_odBoxOk 2
      ⟨3653, 3669, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_10 :
    m8b_28a_odBoxOk 2
      ⟨3669, 3685, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_11 :
    m8b_28a_odBoxOk 2
      ⟨3685, 3701, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_12 :
    m8b_28a_odBoxOk 2
      ⟨3701, 3717, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_13 :
    m8b_28a_odBoxOk 2
      ⟨3717, 3733, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_14 :
    m8b_28a_odBoxOk 2
      ⟨3733, 3749, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_15 :
    m8b_28a_odBoxOk 2
      ⟨3749, 3765, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_16 :
    m8b_28a_odBoxOk 2
      ⟨3765, 3781, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_17 :
    m8b_28a_odBoxOk 2
      ⟨3781, 3797, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_18 :
    m8b_28a_odBoxOk 2
      ⟨3797, 3829, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_19 :
    m8b_28a_odBoxOk 2
      ⟨3829, 3861, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_20 :
    m8b_28a_odBoxOk 2
      ⟨3861, 3893, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_21 :
    m8b_28a_odBoxOk 2
      ⟨3893, 3925, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_22 :
    m8b_28a_odBoxOk 2
      ⟨3925, 3957, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_23 :
    m8b_28a_odBoxOk 2
      ⟨3957, 3989, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_24 :
    m8b_28a_odBoxOk 2
      ⟨3989, 4021, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_25 :
    m8b_28a_odBoxOk 2
      ⟨4021, 4053, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_26 :
    m8b_28a_odBoxOk 2
      ⟨4053, 4085, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_27 :
    m8b_28a_odBoxOk 2
      ⟨4085, 4117, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_28 :
    m8b_28a_odBoxOk 2
      ⟨4117, 4149, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_29 :
    m8b_28a_odBoxOk 2
      ⟨4149, 4181, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_30 :
    m8b_28a_odBoxOk 2
      ⟨4181, 4213, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_31 :
    m8b_28a_odBoxOk 2
      ⟨4213, 4245, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_32 :
    m8b_28a_odBoxOk 2
      ⟨4245, 4277, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_33 :
    m8b_28a_odBoxOk 2
      ⟨4277, 4309, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_34 :
    m8b_28a_odBoxOk 2
      ⟨4309, 4341, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_35 :
    m8b_28a_odBoxOk 2
      ⟨4341, 4373, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_36 :
    m8b_28a_odBoxOk 2
      ⟨4373, 4405, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_37 :
    m8b_28a_odBoxOk 2
      ⟨4405, 4437, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_38 :
    m8b_28a_odBoxOk 2
      ⟨4437, 4469, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_39 :
    m8b_28a_odBoxOk 2
      ⟨4469, 4501, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_40 :
    m8b_28a_odBoxOk 2
      ⟨4501, 4533, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_41 :
    m8b_28a_odBoxOk 2
      ⟨4533, 4565, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_42 :
    m8b_28a_odBoxOk 2
      ⟨4565, 4597, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_43 :
    m8b_28a_odBoxOk 2
      ⟨4597, 4629, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_44 :
    m8b_28a_odBoxOk 2
      ⟨4629, 4661, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_45 :
    m8b_28a_odBoxOk 2
      ⟨4661, 4693, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_46 :
    m8b_28a_odBoxOk 2
      ⟨4693, 4725, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_47 :
    m8b_28a_odBoxOk 2
      ⟨4725, 4757, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_48 :
    m8b_28a_odBoxOk 2
      ⟨4757, 4789, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_49 :
    m8b_28a_odBoxOk 2
      ⟨4789, 4821, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_50 :
    m8b_28a_odBoxOk 2
      ⟨4821, 4853, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_51 :
    m8b_28a_odBoxOk 2
      ⟨4853, 4885, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_52 :
    m8b_28a_odBoxOk 2
      ⟨4885, 4917, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_53 :
    m8b_28a_odBoxOk 2
      ⟨4917, 4949, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_54 :
    m8b_28a_odBoxOk 2
      ⟨4949, 4981, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_55 :
    m8b_28a_odBoxOk 2
      ⟨4981, 5013, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_56 :
    m8b_28a_odBoxOk 2
      ⟨5013, 5045, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_57 :
    m8b_28a_odBoxOk 2
      ⟨5045, 5077, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_58 :
    m8b_28a_odBoxOk 2
      ⟨5077, 5109, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_59 :
    m8b_28a_odBoxOk 2
      ⟨5109, 5141, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_60 :
    m8b_28a_odBoxOk 2
      ⟨5141, 5173, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_61 :
    m8b_28a_odBoxOk 2
      ⟨5173, 5205, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_62 :
    m8b_28a_odBoxOk 2
      ⟨5205, 5237, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_63 :
    m8b_28a_odBoxOk 2
      ⟨5237, 5269, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_64 :
    m8b_28a_odBoxOk 2
      ⟨5269, 5301, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_65 :
    m8b_28a_odBoxOk 2
      ⟨5301, 5333, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_66 :
    m8b_28a_odBoxOk 2
      ⟨5333, 5365, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_67 :
    m8b_28a_odBoxOk 2
      ⟨5365, 5397, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_68 :
    m8b_28a_odBoxOk 2
      ⟨5397, 5429, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_69 :
    m8b_28a_odBoxOk 2
      ⟨5429, 5461, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_70 :
    m8b_28a_odBoxOk 2
      ⟨5461, 5493, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_71 :
    m8b_28a_odBoxOk 2
      ⟨5493, 5525, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_72 :
    m8b_28a_odBoxOk 2
      ⟨5525, 5557, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_73 :
    m8b_28a_odBoxOk 2
      ⟨5557, 5589, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_74 :
    m8b_28a_odBoxOk 2
      ⟨5589, 5621, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_75 :
    m8b_28a_odBoxOk 2
      ⟨5621, 5685, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od2_g0_76 :
    m8b_28a_odBoxOk 2
      ⟨5685, 5749, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private def m8b_28a_od2_g0_boxes : List OddFastBox :=
  [⟨3301, 3365, 1024, 45, 11, 1, true⟩, ⟨3365, 3429, 1024, 45, 12, 1, true⟩,
   ⟨3429, 3493, 1024, 45, 13, 1, true⟩, ⟨3493, 3525, 1024, 45, 11, 1, true⟩,
   ⟨3525, 3557, 1024, 45, 12, 1, true⟩, ⟨3557, 3589, 1024, 45, 12, 1, true⟩,
   ⟨3589, 3621, 1024, 45, 15, 1, false⟩, ⟨3621, 3637, 1024, 45, 12, 1, false⟩,
   ⟨3637, 3653, 1024, 45, 12, 1, false⟩, ⟨3653, 3669, 1024, 45, 12, 1, false⟩,
   ⟨3669, 3685, 1024, 45, 12, 1, false⟩, ⟨3685, 3701, 1024, 45, 12, 1, false⟩,
   ⟨3701, 3717, 1024, 45, 12, 1, false⟩, ⟨3717, 3733, 1024, 45, 12, 1, false⟩,
   ⟨3733, 3749, 1024, 45, 12, 1, false⟩, ⟨3749, 3765, 1024, 45, 12, 1, false⟩,
   ⟨3765, 3781, 1024, 45, 12, 1, false⟩, ⟨3781, 3797, 1024, 45, 12, 1, false⟩,
   ⟨3797, 3829, 1024, 45, 15, 1, false⟩, ⟨3829, 3861, 1024, 45, 14, 1, false⟩,
   ⟨3861, 3893, 1024, 45, 14, 1, false⟩, ⟨3893, 3925, 1024, 45, 13, 1, false⟩,
   ⟨3925, 3957, 1024, 45, 13, 1, false⟩, ⟨3957, 3989, 1024, 45, 13, 1, false⟩,
   ⟨3989, 4021, 1024, 45, 13, 1, false⟩, ⟨4021, 4053, 1024, 45, 13, 1, false⟩,
   ⟨4053, 4085, 1024, 45, 13, 1, false⟩, ⟨4085, 4117, 1024, 45, 13, 1, false⟩,
   ⟨4117, 4149, 1024, 44, 13, 1, false⟩, ⟨4149, 4181, 1024, 44, 13, 1, false⟩,
   ⟨4181, 4213, 1024, 44, 13, 1, false⟩, ⟨4213, 4245, 1024, 44, 13, 1, false⟩,
   ⟨4245, 4277, 1024, 44, 13, 1, false⟩, ⟨4277, 4309, 1024, 44, 13, 1, false⟩,
   ⟨4309, 4341, 1024, 44, 13, 1, false⟩, ⟨4341, 4373, 1024, 44, 13, 1, false⟩,
   ⟨4373, 4405, 1024, 44, 13, 1, false⟩, ⟨4405, 4437, 1024, 44, 13, 1, false⟩,
   ⟨4437, 4469, 1024, 44, 13, 1, false⟩, ⟨4469, 4501, 1024, 44, 13, 1, false⟩,
   ⟨4501, 4533, 1024, 44, 13, 1, false⟩, ⟨4533, 4565, 1024, 44, 13, 1, false⟩,
   ⟨4565, 4597, 1024, 44, 13, 1, false⟩, ⟨4597, 4629, 1024, 44, 13, 1, false⟩,
   ⟨4629, 4661, 1024, 44, 13, 1, false⟩, ⟨4661, 4693, 1024, 44, 13, 1, false⟩,
   ⟨4693, 4725, 1024, 44, 13, 1, false⟩, ⟨4725, 4757, 1024, 44, 13, 1, false⟩,
   ⟨4757, 4789, 1024, 44, 13, 1, false⟩, ⟨4789, 4821, 1024, 44, 13, 1, false⟩,
   ⟨4821, 4853, 1024, 44, 12, 1, false⟩, ⟨4853, 4885, 1024, 44, 12, 1, false⟩,
   ⟨4885, 4917, 1024, 44, 12, 1, false⟩, ⟨4917, 4949, 1024, 44, 12, 1, false⟩,
   ⟨4949, 4981, 1024, 44, 11, 1, false⟩, ⟨4981, 5013, 1024, 44, 11, 1, false⟩,
   ⟨5013, 5045, 1024, 44, 11, 1, false⟩, ⟨5045, 5077, 1024, 44, 11, 1, false⟩,
   ⟨5077, 5109, 1024, 44, 11, 1, false⟩, ⟨5109, 5141, 1024, 44, 11, 1, false⟩,
   ⟨5141, 5173, 1024, 43, 11, 1, false⟩, ⟨5173, 5205, 1024, 43, 11, 1, false⟩,
   ⟨5205, 5237, 1024, 43, 11, 1, false⟩, ⟨5237, 5269, 1024, 43, 11, 1, false⟩,
   ⟨5269, 5301, 1024, 43, 11, 1, false⟩, ⟨5301, 5333, 1024, 43, 11, 1, false⟩,
   ⟨5333, 5365, 1024, 43, 10, 1, false⟩, ⟨5365, 5397, 1024, 43, 10, 1, false⟩,
   ⟨5397, 5429, 1024, 43, 10, 1, false⟩, ⟨5429, 5461, 1024, 43, 10, 1, false⟩,
   ⟨5461, 5493, 1024, 43, 10, 1, false⟩, ⟨5493, 5525, 1024, 43, 9, 1, false⟩,
   ⟨5525, 5557, 1024, 43, 9, 1, false⟩, ⟨5557, 5589, 1024, 43, 9, 1, false⟩,
   ⟨5589, 5621, 1024, 43, 9, 1, false⟩, ⟨5621, 5685, 1024, 43, 13, 1, false⟩,
   ⟨5685, 5749, 1024, 43, 11, 1, false⟩]
private theorem m8b_28a_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_28a_pPos m8b_28a_pNeg m8b_28a_pPosCol m8b_28a_pNegCol
      1032 1034 2680 2685 2000 2 48 1 5749 1024 3301 1024 m8b_28a_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_68 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_69 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_70 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_71 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_72 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_73 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_74 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_75 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od2_g0_76 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_28a_od2_g0 :
    OnRect 1032 1034 2680 2685 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_28a_alpha 48 1 2
        3301 1024 5749 1024) :=
  m8b_28a_gOddSeg 2 3301 1024 (by decide) 5749 1024 (by decide)
    m8b_28a_od2_g0_boxes rfl m8b_28a_od2_g0_ok

private theorem m8b_28a_od3_g0_0 :
    m8b_28a_odBoxOk 3
      ⟨128, 129, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_1 :
    m8b_28a_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_2 :
    m8b_28a_odBoxOk 3
      ⟨130, 131, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_3 :
    m8b_28a_odBoxOk 3
      ⟨131, 132, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_4 :
    m8b_28a_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_5 :
    m8b_28a_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_6 :
    m8b_28a_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_7 :
    m8b_28a_odBoxOk 3
      ⟨135, 136, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_8 :
    m8b_28a_odBoxOk 3
      ⟨136, 137, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_9 :
    m8b_28a_odBoxOk 3
      ⟨137, 138, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_10 :
    m8b_28a_odBoxOk 3
      ⟨138, 139, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_11 :
    m8b_28a_odBoxOk 3
      ⟨139, 140, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_12 :
    m8b_28a_odBoxOk 3
      ⟨140, 141, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_13 :
    m8b_28a_odBoxOk 3
      ⟨141, 142, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_14 :
    m8b_28a_odBoxOk 3
      ⟨142, 143, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_15 :
    m8b_28a_odBoxOk 3
      ⟨143, 144, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_16 :
    m8b_28a_odBoxOk 3
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_17 :
    m8b_28a_odBoxOk 3
      ⟨289, 290, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_18 :
    m8b_28a_odBoxOk 3
      ⟨290, 291, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_19 :
    m8b_28a_odBoxOk 3
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_20 :
    m8b_28a_odBoxOk 3
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_21 :
    m8b_28a_odBoxOk 3
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_22 :
    m8b_28a_odBoxOk 3
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_23 :
    m8b_28a_odBoxOk 3
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_24 :
    m8b_28a_odBoxOk 3
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_25 :
    m8b_28a_odBoxOk 3
      ⟨297, 298, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_26 :
    m8b_28a_odBoxOk 3
      ⟨298, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_27 :
    m8b_28a_odBoxOk 3
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_28 :
    m8b_28a_odBoxOk 3
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_29 :
    m8b_28a_odBoxOk 3
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_30 :
    m8b_28a_odBoxOk 3
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_31 :
    m8b_28a_odBoxOk 3
      ⟨303, 304, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_32 :
    m8b_28a_odBoxOk 3
      ⟨304, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_33 :
    m8b_28a_odBoxOk 3
      ⟨305, 307, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_34 :
    m8b_28a_odBoxOk 3
      ⟨307, 309, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_35 :
    m8b_28a_odBoxOk 3
      ⟨309, 311, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_36 :
    m8b_28a_odBoxOk 3
      ⟨311, 313, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_37 :
    m8b_28a_odBoxOk 3
      ⟨313, 315, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_38 :
    m8b_28a_odBoxOk 3
      ⟨315, 317, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_39 :
    m8b_28a_odBoxOk 3
      ⟨317, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_40 :
    m8b_28a_odBoxOk 3
      ⟨319, 321, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_41 :
    m8b_28a_odBoxOk 3
      ⟨321, 323, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_42 :
    m8b_28a_odBoxOk 3
      ⟨323, 325, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_43 :
    m8b_28a_odBoxOk 3
      ⟨325, 327, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_44 :
    m8b_28a_odBoxOk 3
      ⟨327, 329, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_45 :
    m8b_28a_odBoxOk 3
      ⟨329, 331, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_46 :
    m8b_28a_odBoxOk 3
      ⟨331, 333, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_47 :
    m8b_28a_odBoxOk 3
      ⟨333, 335, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_48 :
    m8b_28a_odBoxOk 3
      ⟨335, 337, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_49 :
    m8b_28a_odBoxOk 3
      ⟨337, 339, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_50 :
    m8b_28a_odBoxOk 3
      ⟨339, 341, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_51 :
    m8b_28a_odBoxOk 3
      ⟨341, 343, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_52 :
    m8b_28a_odBoxOk 3
      ⟨343, 345, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_53 :
    m8b_28a_odBoxOk 3
      ⟨345, 347, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_54 :
    m8b_28a_odBoxOk 3
      ⟨347, 349, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_55 :
    m8b_28a_odBoxOk 3
      ⟨349, 351, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_56 :
    m8b_28a_odBoxOk 3
      ⟨351, 353, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_57 :
    m8b_28a_odBoxOk 3
      ⟨353, 357, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_58 :
    m8b_28a_odBoxOk 3
      ⟨357, 361, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_59 :
    m8b_28a_odBoxOk 3
      ⟨361, 365, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_60 :
    m8b_28a_odBoxOk 3
      ⟨365, 369, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od3_g0_61 :
    m8b_28a_odBoxOk 3
      ⟨369, 374, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private def m8b_28a_od3_g0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 13, 1, true⟩, ⟨129, 130, 32, 44, 13, 1, true⟩,
   ⟨130, 131, 32, 44, 13, 1, true⟩, ⟨131, 132, 32, 44, 13, 1, true⟩,
   ⟨132, 133, 32, 44, 13, 1, true⟩, ⟨133, 134, 32, 44, 13, 1, true⟩,
   ⟨134, 135, 32, 44, 13, 1, true⟩, ⟨135, 136, 32, 44, 14, 1, true⟩,
   ⟨136, 137, 32, 44, 14, 1, true⟩, ⟨137, 138, 32, 44, 14, 1, true⟩,
   ⟨138, 139, 32, 44, 14, 1, true⟩, ⟨139, 140, 32, 44, 14, 1, true⟩,
   ⟨140, 141, 32, 44, 14, 1, true⟩, ⟨141, 142, 32, 44, 14, 1, true⟩,
   ⟨142, 143, 32, 44, 15, 1, true⟩, ⟨143, 144, 32, 44, 15, 1, true⟩,
   ⟨288, 289, 64, 44, 13, 1, false⟩, ⟨289, 290, 64, 44, 13, 1, false⟩,
   ⟨290, 291, 64, 44, 12, 1, false⟩, ⟨291, 292, 64, 44, 12, 1, false⟩,
   ⟨292, 293, 64, 44, 12, 1, false⟩, ⟨293, 294, 64, 44, 12, 1, false⟩,
   ⟨294, 295, 64, 44, 12, 1, false⟩, ⟨295, 296, 64, 44, 12, 1, false⟩,
   ⟨296, 297, 64, 44, 12, 1, false⟩, ⟨297, 298, 64, 44, 12, 1, false⟩,
   ⟨298, 299, 64, 44, 12, 1, false⟩, ⟨299, 300, 64, 44, 12, 1, false⟩,
   ⟨300, 301, 64, 44, 12, 1, false⟩, ⟨301, 302, 64, 44, 12, 1, false⟩,
   ⟨302, 303, 64, 44, 12, 1, false⟩, ⟨303, 304, 64, 44, 12, 1, false⟩,
   ⟨304, 305, 64, 44, 12, 1, false⟩, ⟨305, 307, 64, 44, 15, 1, false⟩,
   ⟨307, 309, 64, 44, 14, 1, false⟩, ⟨309, 311, 64, 44, 14, 1, false⟩,
   ⟨311, 313, 64, 44, 13, 1, false⟩, ⟨313, 315, 64, 44, 13, 1, false⟩,
   ⟨315, 317, 64, 44, 13, 1, false⟩, ⟨317, 319, 64, 44, 12, 1, false⟩,
   ⟨319, 321, 64, 44, 12, 1, false⟩, ⟨321, 323, 64, 43, 12, 1, false⟩,
   ⟨323, 325, 64, 43, 12, 1, false⟩, ⟨325, 327, 64, 43, 12, 1, false⟩,
   ⟨327, 329, 64, 43, 12, 1, false⟩, ⟨329, 331, 64, 43, 12, 1, false⟩,
   ⟨331, 333, 64, 43, 12, 1, false⟩, ⟨333, 335, 64, 43, 11, 1, false⟩,
   ⟨335, 337, 64, 43, 11, 1, false⟩, ⟨337, 339, 64, 43, 11, 1, false⟩,
   ⟨339, 341, 64, 43, 11, 1, false⟩, ⟨341, 343, 64, 43, 11, 1, false⟩,
   ⟨343, 345, 64, 43, 11, 1, false⟩, ⟨345, 347, 64, 43, 10, 1, false⟩,
   ⟨347, 349, 64, 43, 10, 1, false⟩, ⟨349, 351, 64, 43, 10, 1, false⟩,
   ⟨351, 353, 64, 43, 10, 1, false⟩, ⟨353, 357, 64, 43, 13, 1, false⟩,
   ⟨357, 361, 64, 43, 12, 1, false⟩, ⟨361, 365, 64, 43, 11, 1, false⟩,
   ⟨365, 369, 64, 43, 11, 1, false⟩, ⟨369, 374, 64, 43, 12, 1, false⟩]
private theorem m8b_28a_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_28a_pPos m8b_28a_pNeg m8b_28a_pPosCol m8b_28a_pNegCol
      1032 1034 2680 2685 2000 3 48 1 374 64 128 32 m8b_28a_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od3_g0_61 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_28a_od3_g0 :
    OnRect 1032 1034 2680 2685 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_28a_alpha 48 1 3
        128 32 374 64) :=
  m8b_28a_gOddSeg 3 128 32 (by decide) 374 64 (by decide)
    m8b_28a_od3_g0_boxes rfl m8b_28a_od3_g0_ok

private theorem m8b_28a_od4_g0_0 :
    m8b_28a_odBoxOk 4
      ⟨5880, 5925, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od4_g0_1 :
    m8b_28a_odBoxOk 4
      ⟨5925, 5970, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od4_g0_2 :
    m8b_28a_odBoxOk 4
      ⟨11940, 11985, 2048, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od4_g0_3 :
    m8b_28a_odBoxOk 4
      ⟨11985, 12030, 2048, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od4_g0_4 :
    m8b_28a_odBoxOk 4
      ⟨12030, 12075, 2048, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od4_g0_5 :
    m8b_28a_odBoxOk 4
      ⟨12075, 12120, 2048, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od4_g0_6 :
    m8b_28a_odBoxOk 4
      ⟨12120, 12165, 2048, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od4_g0_7 :
    m8b_28a_odBoxOk 4
      ⟨12165, 12210, 2048, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od4_g0_8 :
    m8b_28a_odBoxOk 4
      ⟨12210, 12255, 2048, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od4_g0_9 :
    m8b_28a_odBoxOk 4
      ⟨12255, 12300, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od4_g0_10 :
    m8b_28a_odBoxOk 4
      ⟨24600, 24645, 4096, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od4_g0_11 :
    m8b_28a_odBoxOk 4
      ⟨24645, 24690, 4096, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od4_g0_12 :
    m8b_28a_odBoxOk 4
      ⟨24690, 24735, 4096, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od4_g0_13 :
    m8b_28a_odBoxOk 4
      ⟨24735, 24780, 4096, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od4_g0_14 :
    m8b_28a_odBoxOk 4
      ⟨24780, 24825, 4096, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od4_g0_15 :
    m8b_28a_odBoxOk 4
      ⟨24825, 24870, 4096, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od4_g0_16 :
    m8b_28a_odBoxOk 4
      ⟨24870, 24915, 4096, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od4_g0_17 :
    m8b_28a_odBoxOk 4
      ⟨49830, 49875, 8192, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od4_g0_18 :
    m8b_28a_odBoxOk 4
      ⟨49875, 49920, 8192, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od4_g0_19 :
    m8b_28a_odBoxOk 4
      ⟨49920, 49965, 8192, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od4_g0_20 :
    m8b_28a_odBoxOk 4
      ⟨49965, 50010, 8192, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od4_g0_21 :
    m8b_28a_odBoxOk 4
      ⟨50010, 50055, 8192, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od4_g0_22 :
    m8b_28a_odBoxOk 4
      ⟨50055, 50100, 8192, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od4_g0_23 :
    m8b_28a_odBoxOk 4
      ⟨25050, 25095, 4096, 42, 16, 2, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od4_g0_24 :
    m8b_28a_odBoxOk 4
      ⟨25095, 25140, 4096, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od4_g0_25 :
    m8b_28a_odBoxOk 4
      ⟨25140, 25185, 4096, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od4_g0_26 :
    m8b_28a_odBoxOk 4
      ⟨25185, 25230, 4096, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od4_g0_27 :
    m8b_28a_odBoxOk 4
      ⟨25230, 25275, 4096, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od4_g0_28 :
    m8b_28a_odBoxOk 4
      ⟨25275, 25320, 4096, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od4_g0_29 :
    m8b_28a_odBoxOk 4
      ⟨25320, 25365, 4096, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od4_g0_30 :
    m8b_28a_odBoxOk 4
      ⟨25365, 25455, 4096, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od4_g0_31 :
    m8b_28a_odBoxOk 4
      ⟨25455, 25545, 4096, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od4_g0_32 :
    m8b_28a_odBoxOk 4
      ⟨25545, 25635, 4096, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od4_g0_33 :
    m8b_28a_odBoxOk 4
      ⟨25635, 25725, 4096, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od4_g0_34 :
    m8b_28a_odBoxOk 4
      ⟨25725, 25815, 4096, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od4_g0_35 :
    m8b_28a_odBoxOk 4
      ⟨25815, 25905, 4096, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od4_g0_36 :
    m8b_28a_odBoxOk 4
      ⟨25905, 25995, 4096, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od4_g0_37 :
    m8b_28a_odBoxOk 4
      ⟨25995, 26085, 4096, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od4_g0_38 :
    m8b_28a_odBoxOk 4
      ⟨26085, 26265, 4096, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od4_g0_39 :
    m8b_28a_odBoxOk 4
      ⟨26265, 26400, 4096, 42, 9, 1, false⟩ = true := by
  decide +kernel
private def m8b_28a_od4_g0_boxes : List OddFastBox :=
  [⟨5880, 5925, 1024, 43, 11, 1, false⟩, ⟨5925, 5970, 1024, 43, 11, 1, false⟩,
   ⟨11940, 11985, 2048, 43, 10, 1, false⟩, ⟨11985, 12030, 2048, 43, 10, 1, false⟩,
   ⟨12030, 12075, 2048, 43, 10, 1, false⟩, ⟨12075, 12120, 2048, 43, 11, 1, false⟩,
   ⟨12120, 12165, 2048, 43, 11, 1, false⟩, ⟨12165, 12210, 2048, 43, 11, 1, false⟩,
   ⟨12210, 12255, 2048, 43, 11, 1, false⟩, ⟨12255, 12300, 2048, 43, 12, 1, false⟩,
   ⟨24600, 24645, 4096, 42, 11, 1, false⟩, ⟨24645, 24690, 4096, 42, 11, 1, false⟩,
   ⟨24690, 24735, 4096, 42, 12, 1, false⟩, ⟨24735, 24780, 4096, 42, 12, 1, false⟩,
   ⟨24780, 24825, 4096, 42, 13, 1, false⟩, ⟨24825, 24870, 4096, 42, 13, 1, false⟩,
   ⟨24870, 24915, 4096, 42, 15, 1, false⟩, ⟨49830, 49875, 8192, 48, 13, 1, false⟩,
   ⟨49875, 49920, 8192, 48, 13, 1, false⟩, ⟨49920, 49965, 8192, 48, 13, 1, false⟩,
   ⟨49965, 50010, 8192, 48, 13, 1, false⟩, ⟨50010, 50055, 8192, 48, 13, 1, false⟩,
   ⟨50055, 50100, 8192, 48, 13, 1, false⟩, ⟨25050, 25095, 4096, 42, 16, 2, false⟩,
   ⟨25095, 25140, 4096, 42, 14, 1, false⟩, ⟨25140, 25185, 4096, 42, 13, 1, false⟩,
   ⟨25185, 25230, 4096, 42, 12, 1, false⟩, ⟨25230, 25275, 4096, 42, 12, 1, false⟩,
   ⟨25275, 25320, 4096, 42, 11, 1, false⟩, ⟨25320, 25365, 4096, 42, 11, 1, false⟩,
   ⟨25365, 25455, 4096, 42, 13, 1, false⟩, ⟨25455, 25545, 4096, 42, 11, 1, false⟩,
   ⟨25545, 25635, 4096, 42, 11, 1, false⟩, ⟨25635, 25725, 4096, 42, 11, 1, false⟩,
   ⟨25725, 25815, 4096, 42, 10, 1, false⟩, ⟨25815, 25905, 4096, 42, 10, 1, false⟩,
   ⟨25905, 25995, 4096, 42, 10, 1, false⟩, ⟨25995, 26085, 4096, 42, 9, 1, false⟩,
   ⟨26085, 26265, 4096, 42, 11, 1, false⟩, ⟨26265, 26400, 4096, 42, 9, 1, false⟩]
private theorem m8b_28a_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_28a_pPos m8b_28a_pNeg m8b_28a_pPosCol m8b_28a_pNegCol
      1032 1034 2680 2685 2000 4 48 1 26400 4096 5880 1024 m8b_28a_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od4_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od4_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od4_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od4_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od4_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od4_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od4_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od4_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od4_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od4_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od4_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od4_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od4_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od4_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od4_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od4_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od4_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od4_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od4_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od4_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od4_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od4_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od4_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od4_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od4_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od4_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od4_g0_39 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_28a_od4_g0 :
    OnRect 1032 1034 2680 2685 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_28a_alpha 48 1 4
        5880 1024 26400 4096) :=
  m8b_28a_gOddSeg 4 5880 1024 (by decide) 26400 4096 (by decide)
    m8b_28a_od4_g0_boxes rfl m8b_28a_od4_g0_ok

private theorem m8b_28a_od5_g0_0 :
    m8b_28a_odBoxOk 5
      ⟨201, 202, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od5_g0_1 :
    m8b_28a_odBoxOk 5
      ⟨202, 203, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od5_g0_2 :
    m8b_28a_odBoxOk 5
      ⟨203, 204, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od5_g0_3 :
    m8b_28a_odBoxOk 5
      ⟨204, 205, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od5_g0_4 :
    m8b_28a_odBoxOk 5
      ⟨205, 206, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od5_g0_5 :
    m8b_28a_odBoxOk 5
      ⟨206, 207, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od5_g0_6 :
    m8b_28a_odBoxOk 5
      ⟨207, 208, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od5_g0_7 :
    m8b_28a_odBoxOk 5
      ⟨208, 209, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od5_g0_8 :
    m8b_28a_odBoxOk 5
      ⟨209, 210, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od5_g0_9 :
    m8b_28a_odBoxOk 5
      ⟨210, 211, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od5_g0_10 :
    m8b_28a_odBoxOk 5
      ⟨211, 212, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od5_g0_11 :
    m8b_28a_odBoxOk 5
      ⟨212, 213, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od5_g0_12 :
    m8b_28a_odBoxOk 5
      ⟨213, 214, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od5_g0_13 :
    m8b_28a_odBoxOk 5
      ⟨214, 215, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od5_g0_14 :
    m8b_28a_odBoxOk 5
      ⟨215, 216, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od5_g0_15 :
    m8b_28a_odBoxOk 5
      ⟨216, 217, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od5_g0_16 :
    m8b_28a_odBoxOk 5
      ⟨217, 218, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od5_g0_17 :
    m8b_28a_odBoxOk 5
      ⟨218, 219, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od5_g0_18 :
    m8b_28a_odBoxOk 5
      ⟨219, 220, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od5_g0_19 :
    m8b_28a_odBoxOk 5
      ⟨220, 221, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od5_g0_20 :
    m8b_28a_odBoxOk 5
      ⟨221, 222, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od5_g0_21 :
    m8b_28a_odBoxOk 5
      ⟨222, 223, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od5_g0_22 :
    m8b_28a_odBoxOk 5
      ⟨223, 224, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od5_g0_23 :
    m8b_28a_odBoxOk 5
      ⟨224, 225, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od5_g0_24 :
    m8b_28a_odBoxOk 5
      ⟨225, 226, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od5_g0_25 :
    m8b_28a_odBoxOk 5
      ⟨226, 227, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od5_g0_26 :
    m8b_28a_odBoxOk 5
      ⟨227, 228, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od5_g0_27 :
    m8b_28a_odBoxOk 5
      ⟨228, 229, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od5_g0_28 :
    m8b_28a_odBoxOk 5
      ⟨229, 230, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od5_g0_29 :
    m8b_28a_odBoxOk 5
      ⟨230, 231, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od5_g0_30 :
    m8b_28a_odBoxOk 5
      ⟨231, 232, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od5_g0_31 :
    m8b_28a_odBoxOk 5
      ⟨232, 233, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od5_g0_32 :
    m8b_28a_odBoxOk 5
      ⟨233, 234, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od5_g0_33 :
    m8b_28a_odBoxOk 5
      ⟨234, 235, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od5_g0_34 :
    m8b_28a_odBoxOk 5
      ⟨235, 236, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od5_g0_35 :
    m8b_28a_odBoxOk 5
      ⟨236, 237, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od5_g0_36 :
    m8b_28a_odBoxOk 5
      ⟨474, 477, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private def m8b_28a_od5_g0_boxes : List OddFastBox :=
  [⟨201, 202, 32, 42, 10, 1, true⟩, ⟨202, 203, 32, 42, 10, 1, true⟩,
   ⟨203, 204, 32, 42, 10, 1, true⟩, ⟨204, 205, 32, 42, 10, 1, true⟩,
   ⟨205, 206, 32, 42, 10, 1, true⟩, ⟨206, 207, 32, 42, 10, 1, true⟩,
   ⟨207, 208, 32, 42, 10, 1, true⟩, ⟨208, 209, 32, 42, 11, 1, false⟩,
   ⟨209, 210, 32, 42, 11, 1, false⟩, ⟨210, 211, 32, 42, 11, 1, false⟩,
   ⟨211, 212, 32, 42, 11, 1, false⟩, ⟨212, 213, 32, 42, 11, 1, false⟩,
   ⟨213, 214, 32, 42, 11, 1, false⟩, ⟨214, 215, 32, 42, 10, 1, false⟩,
   ⟨215, 216, 32, 42, 10, 1, false⟩, ⟨216, 217, 32, 42, 10, 1, false⟩,
   ⟨217, 218, 32, 42, 10, 1, false⟩, ⟨218, 219, 32, 42, 10, 1, false⟩,
   ⟨219, 220, 32, 42, 10, 1, false⟩, ⟨220, 221, 32, 42, 10, 1, false⟩,
   ⟨221, 222, 32, 42, 10, 1, false⟩, ⟨222, 223, 32, 42, 10, 1, false⟩,
   ⟨223, 224, 32, 42, 10, 1, false⟩, ⟨224, 225, 32, 41, 10, 1, false⟩,
   ⟨225, 226, 32, 41, 10, 1, false⟩, ⟨226, 227, 32, 41, 10, 1, false⟩,
   ⟨227, 228, 32, 41, 10, 1, false⟩, ⟨228, 229, 32, 41, 10, 1, false⟩,
   ⟨229, 230, 32, 41, 10, 1, false⟩, ⟨230, 231, 32, 41, 10, 1, false⟩,
   ⟨231, 232, 32, 41, 10, 1, false⟩, ⟨232, 233, 32, 41, 10, 1, false⟩,
   ⟨233, 234, 32, 41, 10, 1, false⟩, ⟨234, 235, 32, 41, 10, 1, false⟩,
   ⟨235, 236, 32, 41, 10, 1, false⟩, ⟨236, 237, 32, 41, 9, 1, false⟩,
   ⟨474, 477, 64, 41, 10, 1, false⟩]
private theorem m8b_28a_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_28a_pPos m8b_28a_pNeg m8b_28a_pPosCol m8b_28a_pNegCol
      1032 1034 2680 2685 2000 5 48 1 477 64 201 32 m8b_28a_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od5_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od5_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od5_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od5_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od5_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od5_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od5_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od5_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od5_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od5_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od5_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od5_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od5_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od5_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od5_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od5_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od5_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od5_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od5_g0_36 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_28a_od5_g0 :
    OnRect 1032 1034 2680 2685 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_28a_alpha 48 1 5
        201 32 477 64) :=
  m8b_28a_gOddSeg 5 201 32 (by decide) 477 64 (by decide)
    m8b_28a_od5_g0_boxes rfl m8b_28a_od5_g0_ok

private theorem m8b_28a_od6_g0_0 :
    m8b_28a_odBoxOk 6
      ⟨949, 952, 128, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_g0_1 :
    m8b_28a_odBoxOk 6
      ⟨952, 955, 128, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_g0_2 :
    m8b_28a_odBoxOk 6
      ⟨955, 958, 128, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_g0_3 :
    m8b_28a_odBoxOk 6
      ⟨958, 961, 128, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_g0_4 :
    m8b_28a_odBoxOk 6
      ⟨961, 964, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_g0_5 :
    m8b_28a_odBoxOk 6
      ⟨964, 967, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_g0_6 :
    m8b_28a_odBoxOk 6
      ⟨967, 970, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_g0_7 :
    m8b_28a_odBoxOk 6
      ⟨970, 973, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_g0_8 :
    m8b_28a_odBoxOk 6
      ⟨973, 976, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_g0_9 :
    m8b_28a_odBoxOk 6
      ⟨976, 979, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_g0_10 :
    m8b_28a_odBoxOk 6
      ⟨979, 982, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_g0_11 :
    m8b_28a_odBoxOk 6
      ⟨982, 985, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_g0_12 :
    m8b_28a_odBoxOk 6
      ⟨985, 988, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_g0_13 :
    m8b_28a_odBoxOk 6
      ⟨988, 991, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_g0_14 :
    m8b_28a_odBoxOk 6
      ⟨991, 994, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_g0_15 :
    m8b_28a_odBoxOk 6
      ⟨994, 997, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private def m8b_28a_od6_g0_boxes : List OddFastBox :=
  [⟨949, 952, 128, 41, 10, 1, true⟩, ⟨952, 955, 128, 41, 10, 1, true⟩,
   ⟨955, 958, 128, 41, 10, 1, true⟩, ⟨958, 961, 128, 41, 10, 1, true⟩,
   ⟨961, 964, 128, 41, 11, 1, false⟩, ⟨964, 967, 128, 41, 11, 1, false⟩,
   ⟨967, 970, 128, 41, 11, 1, false⟩, ⟨970, 973, 128, 41, 11, 1, false⟩,
   ⟨973, 976, 128, 41, 11, 1, false⟩, ⟨976, 979, 128, 41, 11, 1, false⟩,
   ⟨979, 982, 128, 41, 11, 1, false⟩, ⟨982, 985, 128, 41, 11, 1, false⟩,
   ⟨985, 988, 128, 41, 10, 1, false⟩, ⟨988, 991, 128, 41, 10, 1, false⟩,
   ⟨991, 994, 128, 41, 10, 1, false⟩, ⟨994, 997, 128, 41, 10, 1, false⟩]
private theorem m8b_28a_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_28a_pPos m8b_28a_pNeg m8b_28a_pPosCol m8b_28a_pNegCol
      1032 1034 2680 2685 2000 6 48 1 997 128 949 128 m8b_28a_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od6_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od6_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od6_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od6_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od6_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od6_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od6_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od6_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od6_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_28a_od6_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_28a_od6_g0 :
    OnRect 1032 1034 2680 2685 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_28a_alpha 48 1 6
        949 128 997 128) :=
  m8b_28a_gOddSeg 6 949 128 (by decide) 997 128 (by decide)
    m8b_28a_od6_g0_boxes rfl m8b_28a_od6_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
