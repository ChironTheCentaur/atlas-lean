/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A23abbbCore

/-!
# Tile-level gap boxes for `m7a_23abbb` (windows the parent `pcp025` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7a_23abbb_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7a_23abbb_m11 m7a_23abbb_m12 m7a_23abbb_m22
      m7a_23abbb_m11Col m7a_23abbb_m12Col m7a_23abbb_m22Col
      m7a_23abbb_hsI m7a_23abbb_hσI m7a_23abbb_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4117 4120 9810 9820 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7a_23abbb_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_23abbb_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7a_23abbb_m11 m7a_23abbb_m12 m7a_23abbb_m22
    m7a_23abbb_m11Col m7a_23abbb_m12Col m7a_23abbb_m22Col
    (by decide) (by decide) (by decide) m7a_23abbb_mat_ok
    m7a_23abbb_m11Col_ok m7a_23abbb_m12Col_ok m7a_23abbb_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7a_23abbb_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7a_23abbb_pPos m7a_23abbb_pNeg
      m7a_23abbb_pPosCol m7a_23abbb_pNegCol
      4117 4120 9810 9820 8000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4117 4120 9810 9820 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_23abbb_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7a_23abbb_δ0I.Mem s35_scale
      (((9810 + 9820 - (4117 + 4120) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7a_23abbb_hδI.Mem s35_scale
      (((9820 - 9810 + (4120 - 4117) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_23abbb_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_23abbb_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7a_23abbb_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7a_23abbb_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_23abbb_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7a_23abbb_psi_ok
    m7a_23abbb_pPosCol_ok m7a_23abbb_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7a_23abbb_od0_g0_0 :
    m7a_23abbb_odBoxOk 0
      ⟨192, 193, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private def m7a_23abbb_od0_g0_boxes : List OddFastBox :=
  [⟨192, 193, 64, 45, 9, 1, false⟩]
private theorem m7a_23abbb_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_23abbb_pPos m7a_23abbb_pNeg m7a_23abbb_pPosCol m7a_23abbb_pNegCol
      4117 4120 9810 9820 8000 0 48 1 193 64 192 64 m7a_23abbb_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_23abbb_od0_g0 :
    OnRect 4117 4120 9810 9820 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_23abbb_alpha 48 1 0
        192 64 193 64) :=
  m7a_23abbb_gOddSeg 0 192 64 (by decide) 193 64 (by decide)
    m7a_23abbb_od0_g0_boxes rfl m7a_23abbb_od0_g0_ok

private theorem m7a_23abbb_od1_g0_0 :
    m7a_23abbb_odBoxOk 1
      ⟨128, 129, 64, 46, 12, 1, true⟩ = true := by
  decide +kernel
private def m7a_23abbb_od1_g0_boxes : List OddFastBox :=
  [⟨128, 129, 64, 46, 12, 1, true⟩]
private theorem m7a_23abbb_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_23abbb_pPos m7a_23abbb_pNeg m7a_23abbb_pPosCol m7a_23abbb_pNegCol
      4117 4120 9810 9820 8000 1 48 1 129 64 128 64 m7a_23abbb_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od1_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_23abbb_od1_g0 :
    OnRect 4117 4120 9810 9820 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_23abbb_alpha 48 1 1
        128 64 129 64) :=
  m7a_23abbb_gOddSeg 1 128 64 (by decide) 129 64 (by decide)
    m7a_23abbb_od1_g0_boxes rfl m7a_23abbb_od1_g0_ok

private theorem m7a_23abbb_od2_g0_0 :
    m7a_23abbb_odBoxOk 2
      ⟨3327, 3359, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_1 :
    m7a_23abbb_odBoxOk 2
      ⟨3359, 3391, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_2 :
    m7a_23abbb_odBoxOk 2
      ⟨3391, 3423, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_3 :
    m7a_23abbb_odBoxOk 2
      ⟨3423, 3455, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_4 :
    m7a_23abbb_odBoxOk 2
      ⟨3455, 3471, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_5 :
    m7a_23abbb_odBoxOk 2
      ⟨3471, 3487, 1024, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_6 :
    m7a_23abbb_odBoxOk 2
      ⟨3487, 3503, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_7 :
    m7a_23abbb_odBoxOk 2
      ⟨3503, 3511, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_8 :
    m7a_23abbb_odBoxOk 2
      ⟨3511, 3519, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_9 :
    m7a_23abbb_odBoxOk 2
      ⟨3519, 3527, 1024, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_10 :
    m7a_23abbb_odBoxOk 2
      ⟨3527, 3531, 1024, 51, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_11 :
    m7a_23abbb_odBoxOk 2
      ⟨3531, 3535, 1024, 51, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_12 :
    m7a_23abbb_odBoxOk 2
      ⟨3535, 3539, 1024, 51, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_13 :
    m7a_23abbb_odBoxOk 2
      ⟨3539, 3543, 1024, 51, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_14 :
    m7a_23abbb_odBoxOk 2
      ⟨3543, 3547, 1024, 51, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_15 :
    m7a_23abbb_odBoxOk 2
      ⟨3547, 3551, 1024, 51, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_16 :
    m7a_23abbb_odBoxOk 2
      ⟨3551, 3559, 1024, 45, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_17 :
    m7a_23abbb_odBoxOk 2
      ⟨3559, 3567, 1024, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_18 :
    m7a_23abbb_odBoxOk 2
      ⟨3567, 3575, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_19 :
    m7a_23abbb_odBoxOk 2
      ⟨3575, 3591, 1024, 45, 18, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_20 :
    m7a_23abbb_odBoxOk 2
      ⟨3591, 3599, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_21 :
    m7a_23abbb_odBoxOk 2
      ⟨3599, 3607, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_22 :
    m7a_23abbb_odBoxOk 2
      ⟨3607, 3615, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_23 :
    m7a_23abbb_odBoxOk 2
      ⟨3615, 3631, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_24 :
    m7a_23abbb_odBoxOk 2
      ⟨3631, 3647, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_25 :
    m7a_23abbb_odBoxOk 2
      ⟨3647, 3663, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_26 :
    m7a_23abbb_odBoxOk 2
      ⟨3663, 3679, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_27 :
    m7a_23abbb_odBoxOk 2
      ⟨3679, 3695, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_28 :
    m7a_23abbb_odBoxOk 2
      ⟨3695, 3711, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_29 :
    m7a_23abbb_odBoxOk 2
      ⟨3711, 3727, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_30 :
    m7a_23abbb_odBoxOk 2
      ⟨3727, 3743, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_31 :
    m7a_23abbb_odBoxOk 2
      ⟨3743, 3775, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_32 :
    m7a_23abbb_odBoxOk 2
      ⟨3775, 3807, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_33 :
    m7a_23abbb_odBoxOk 2
      ⟨3807, 3839, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_34 :
    m7a_23abbb_odBoxOk 2
      ⟨3839, 3871, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_35 :
    m7a_23abbb_odBoxOk 2
      ⟨3871, 3903, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_36 :
    m7a_23abbb_odBoxOk 2
      ⟨3903, 3935, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_37 :
    m7a_23abbb_odBoxOk 2
      ⟨3935, 3967, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_38 :
    m7a_23abbb_odBoxOk 2
      ⟨3967, 3999, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_39 :
    m7a_23abbb_odBoxOk 2
      ⟨3999, 4031, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_40 :
    m7a_23abbb_odBoxOk 2
      ⟨4031, 4063, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_41 :
    m7a_23abbb_odBoxOk 2
      ⟨4063, 4095, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_42 :
    m7a_23abbb_odBoxOk 2
      ⟨4095, 4127, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_43 :
    m7a_23abbb_odBoxOk 2
      ⟨4127, 4159, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_44 :
    m7a_23abbb_odBoxOk 2
      ⟨4159, 4191, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_45 :
    m7a_23abbb_odBoxOk 2
      ⟨4191, 4223, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_46 :
    m7a_23abbb_odBoxOk 2
      ⟨4223, 4255, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_47 :
    m7a_23abbb_odBoxOk 2
      ⟨4255, 4287, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_48 :
    m7a_23abbb_odBoxOk 2
      ⟨4287, 4319, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_49 :
    m7a_23abbb_odBoxOk 2
      ⟨4319, 4351, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_50 :
    m7a_23abbb_odBoxOk 2
      ⟨4351, 4383, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_51 :
    m7a_23abbb_odBoxOk 2
      ⟨4383, 4415, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_52 :
    m7a_23abbb_odBoxOk 2
      ⟨4415, 4447, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_53 :
    m7a_23abbb_odBoxOk 2
      ⟨4447, 4479, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_54 :
    m7a_23abbb_odBoxOk 2
      ⟨4479, 4511, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_55 :
    m7a_23abbb_odBoxOk 2
      ⟨4511, 4543, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_56 :
    m7a_23abbb_odBoxOk 2
      ⟨4543, 4575, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_57 :
    m7a_23abbb_odBoxOk 2
      ⟨4575, 4607, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_58 :
    m7a_23abbb_odBoxOk 2
      ⟨4607, 4639, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_59 :
    m7a_23abbb_odBoxOk 2
      ⟨4639, 4671, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_60 :
    m7a_23abbb_odBoxOk 2
      ⟨4671, 4703, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_61 :
    m7a_23abbb_odBoxOk 2
      ⟨4703, 4735, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od2_g0_62 :
    m7a_23abbb_odBoxOk 2
      ⟨4735, 4767, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private def m7a_23abbb_od2_g0_boxes : List OddFastBox :=
  [⟨3327, 3359, 1024, 45, 12, 1, true⟩, ⟨3359, 3391, 1024, 45, 12, 1, true⟩,
   ⟨3391, 3423, 1024, 45, 13, 1, true⟩, ⟨3423, 3455, 1024, 45, 15, 1, true⟩,
   ⟨3455, 3471, 1024, 45, 13, 1, true⟩, ⟨3471, 3487, 1024, 45, 14, 1, true⟩,
   ⟨3487, 3503, 1024, 45, 15, 1, true⟩, ⟨3503, 3511, 1024, 45, 15, 1, true⟩,
   ⟨3511, 3519, 1024, 45, 15, 1, true⟩, ⟨3519, 3527, 1024, 45, 17, 1, true⟩,
   ⟨3527, 3531, 1024, 51, 17, 1, true⟩, ⟨3531, 3535, 1024, 51, 16, 4, true⟩,
   ⟨3535, 3539, 1024, 51, 17, 4, true⟩, ⟨3539, 3543, 1024, 51, 17, 4, true⟩,
   ⟨3543, 3547, 1024, 51, 17, 4, true⟩, ⟨3547, 3551, 1024, 51, 16, 4, true⟩,
   ⟨3551, 3559, 1024, 45, 17, 4, true⟩, ⟨3559, 3567, 1024, 45, 17, 1, true⟩,
   ⟨3567, 3575, 1024, 45, 15, 1, true⟩, ⟨3575, 3591, 1024, 45, 18, 1, true⟩,
   ⟨3591, 3599, 1024, 45, 14, 1, false⟩, ⟨3599, 3607, 1024, 45, 13, 1, false⟩,
   ⟨3607, 3615, 1024, 45, 13, 1, false⟩, ⟨3615, 3631, 1024, 45, 15, 1, false⟩,
   ⟨3631, 3647, 1024, 45, 14, 1, false⟩, ⟨3647, 3663, 1024, 45, 13, 1, false⟩,
   ⟨3663, 3679, 1024, 45, 13, 1, false⟩, ⟨3679, 3695, 1024, 45, 12, 1, false⟩,
   ⟨3695, 3711, 1024, 45, 12, 1, false⟩, ⟨3711, 3727, 1024, 45, 12, 1, false⟩,
   ⟨3727, 3743, 1024, 45, 12, 1, false⟩, ⟨3743, 3775, 1024, 45, 14, 1, false⟩,
   ⟨3775, 3807, 1024, 45, 13, 1, false⟩, ⟨3807, 3839, 1024, 45, 12, 1, false⟩,
   ⟨3839, 3871, 1024, 45, 12, 1, false⟩, ⟨3871, 3903, 1024, 45, 12, 1, false⟩,
   ⟨3903, 3935, 1024, 45, 11, 1, false⟩, ⟨3935, 3967, 1024, 45, 11, 1, false⟩,
   ⟨3967, 3999, 1024, 45, 11, 1, false⟩, ⟨3999, 4031, 1024, 45, 11, 1, false⟩,
   ⟨4031, 4063, 1024, 45, 11, 1, false⟩, ⟨4063, 4095, 1024, 45, 11, 1, false⟩,
   ⟨4095, 4127, 1024, 45, 11, 1, false⟩, ⟨4127, 4159, 1024, 44, 11, 1, false⟩,
   ⟨4159, 4191, 1024, 44, 11, 1, false⟩, ⟨4191, 4223, 1024, 44, 11, 1, false⟩,
   ⟨4223, 4255, 1024, 44, 11, 1, false⟩, ⟨4255, 4287, 1024, 44, 11, 1, false⟩,
   ⟨4287, 4319, 1024, 44, 11, 1, false⟩, ⟨4319, 4351, 1024, 44, 11, 1, false⟩,
   ⟨4351, 4383, 1024, 44, 11, 1, false⟩, ⟨4383, 4415, 1024, 44, 11, 1, false⟩,
   ⟨4415, 4447, 1024, 44, 11, 1, false⟩, ⟨4447, 4479, 1024, 44, 11, 1, false⟩,
   ⟨4479, 4511, 1024, 44, 11, 1, false⟩, ⟨4511, 4543, 1024, 44, 11, 1, false⟩,
   ⟨4543, 4575, 1024, 44, 11, 1, false⟩, ⟨4575, 4607, 1024, 44, 11, 1, false⟩,
   ⟨4607, 4639, 1024, 44, 11, 1, false⟩, ⟨4639, 4671, 1024, 44, 11, 1, false⟩,
   ⟨4671, 4703, 1024, 44, 11, 1, false⟩, ⟨4703, 4735, 1024, 44, 10, 1, false⟩,
   ⟨4735, 4767, 1024, 44, 10, 1, false⟩]
private theorem m7a_23abbb_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_23abbb_pPos m7a_23abbb_pNeg m7a_23abbb_pPosCol m7a_23abbb_pNegCol
      4117 4120 9810 9820 8000 2 48 1 4767 1024 3327 1024 m7a_23abbb_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od2_g0_62 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_23abbb_od2_g0 :
    OnRect 4117 4120 9810 9820 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_23abbb_alpha 48 1 2
        3327 1024 4767 1024) :=
  m7a_23abbb_gOddSeg 2 3327 1024 (by decide) 4767 1024 (by decide)
    m7a_23abbb_od2_g0_boxes rfl m7a_23abbb_od2_g0_ok

private theorem m7a_23abbb_od3_g0_0 :
    m7a_23abbb_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od3_g0_1 :
    m7a_23abbb_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od3_g0_2 :
    m7a_23abbb_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od3_g0_3 :
    m7a_23abbb_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od3_g0_4 :
    m7a_23abbb_odBoxOk 3
      ⟨139, 140, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od3_g0_5 :
    m7a_23abbb_odBoxOk 3
      ⟨140, 141, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od3_g0_6 :
    m7a_23abbb_odBoxOk 3
      ⟨141, 142, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od3_g0_7 :
    m7a_23abbb_odBoxOk 3
      ⟨142, 143, 32, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od3_g0_8 :
    m7a_23abbb_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od3_g0_9 :
    m7a_23abbb_odBoxOk 3
      ⟨287, 288, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od3_g0_10 :
    m7a_23abbb_odBoxOk 3
      ⟨288, 289, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od3_g0_11 :
    m7a_23abbb_odBoxOk 3
      ⟨289, 290, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od3_g0_12 :
    m7a_23abbb_odBoxOk 3
      ⟨290, 291, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od3_g0_13 :
    m7a_23abbb_odBoxOk 3
      ⟨291, 292, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od3_g0_14 :
    m7a_23abbb_odBoxOk 3
      ⟨292, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od3_g0_15 :
    m7a_23abbb_odBoxOk 3
      ⟨293, 294, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od3_g0_16 :
    m7a_23abbb_odBoxOk 3
      ⟨294, 295, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od3_g0_17 :
    m7a_23abbb_odBoxOk 3
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od3_g0_18 :
    m7a_23abbb_odBoxOk 3
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od3_g0_19 :
    m7a_23abbb_odBoxOk 3
      ⟨297, 298, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od3_g0_20 :
    m7a_23abbb_odBoxOk 3
      ⟨298, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od3_g0_21 :
    m7a_23abbb_odBoxOk 3
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od3_g0_22 :
    m7a_23abbb_odBoxOk 3
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od3_g0_23 :
    m7a_23abbb_odBoxOk 3
      ⟨301, 303, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od3_g0_24 :
    m7a_23abbb_odBoxOk 3
      ⟨303, 305, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od3_g0_25 :
    m7a_23abbb_odBoxOk 3
      ⟨305, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od3_g0_26 :
    m7a_23abbb_odBoxOk 3
      ⟨307, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od3_g0_27 :
    m7a_23abbb_odBoxOk 3
      ⟨309, 311, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od3_g0_28 :
    m7a_23abbb_odBoxOk 3
      ⟨311, 313, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od3_g0_29 :
    m7a_23abbb_odBoxOk 3
      ⟨313, 315, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od3_g0_30 :
    m7a_23abbb_odBoxOk 3
      ⟨315, 317, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23abbb_od3_g0_31 :
    m7a_23abbb_odBoxOk 3
      ⟨317, 319, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private def m7a_23abbb_od3_g0_boxes : List OddFastBox :=
  [⟨135, 136, 32, 44, 12, 1, true⟩, ⟨136, 137, 32, 44, 12, 1, true⟩,
   ⟨137, 138, 32, 44, 12, 1, true⟩, ⟨138, 139, 32, 44, 12, 1, true⟩,
   ⟨139, 140, 32, 44, 13, 1, true⟩, ⟨140, 141, 32, 44, 13, 1, true⟩,
   ⟨141, 142, 32, 44, 14, 1, true⟩, ⟨142, 143, 32, 44, 16, 1, true⟩,
   ⟨286, 287, 64, 44, 13, 1, true⟩, ⟨287, 288, 64, 44, 13, 1, true⟩,
   ⟨288, 289, 64, 44, 14, 1, false⟩, ⟨289, 290, 64, 44, 14, 1, false⟩,
   ⟨290, 291, 64, 44, 14, 1, false⟩, ⟨291, 292, 64, 44, 13, 1, false⟩,
   ⟨292, 293, 64, 44, 13, 1, false⟩, ⟨293, 294, 64, 44, 13, 1, false⟩,
   ⟨294, 295, 64, 44, 13, 1, false⟩, ⟨295, 296, 64, 44, 12, 1, false⟩,
   ⟨296, 297, 64, 44, 12, 1, false⟩, ⟨297, 298, 64, 44, 12, 1, false⟩,
   ⟨298, 299, 64, 44, 12, 1, false⟩, ⟨299, 300, 64, 44, 12, 1, false⟩,
   ⟨300, 301, 64, 44, 12, 1, false⟩, ⟨301, 303, 64, 44, 14, 1, false⟩,
   ⟨303, 305, 64, 44, 13, 1, false⟩, ⟨305, 307, 64, 44, 12, 1, false⟩,
   ⟨307, 309, 64, 44, 12, 1, false⟩, ⟨309, 311, 64, 44, 11, 1, false⟩,
   ⟨311, 313, 64, 44, 11, 1, false⟩, ⟨313, 315, 64, 44, 11, 1, false⟩,
   ⟨315, 317, 64, 44, 11, 1, false⟩, ⟨317, 319, 64, 44, 10, 1, false⟩]
private theorem m7a_23abbb_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_23abbb_pPos m7a_23abbb_pNeg m7a_23abbb_pPosCol m7a_23abbb_pNegCol
      4117 4120 9810 9820 8000 3 48 1 319 64 135 32 m7a_23abbb_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23abbb_od3_g0_31 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_23abbb_od3_g0 :
    OnRect 4117 4120 9810 9820 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_23abbb_alpha 48 1 3
        135 32 319 64) :=
  m7a_23abbb_gOddSeg 3 135 32 (by decide) 319 64 (by decide)
    m7a_23abbb_od3_g0_boxes rfl m7a_23abbb_od3_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
