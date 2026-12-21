/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A23bbaaCore

/-!
# Tile-level gap boxes for `m7a_23bbaa` (windows the parent `pcp025` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7a_23bbaa_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7a_23bbaa_m11 m7a_23bbaa_m12 m7a_23bbaa_m22
      m7a_23bbaa_m11Col m7a_23bbaa_m12Col m7a_23bbaa_m22Col
      m7a_23bbaa_hsI m7a_23bbaa_hσI m7a_23bbaa_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4114 4117 9820 9830 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7a_23bbaa_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_23bbaa_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7a_23bbaa_m11 m7a_23bbaa_m12 m7a_23bbaa_m22
    m7a_23bbaa_m11Col m7a_23bbaa_m12Col m7a_23bbaa_m22Col
    (by decide) (by decide) (by decide) m7a_23bbaa_mat_ok
    m7a_23bbaa_m11Col_ok m7a_23bbaa_m12Col_ok m7a_23bbaa_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7a_23bbaa_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7a_23bbaa_pPos m7a_23bbaa_pNeg
      m7a_23bbaa_pPosCol m7a_23bbaa_pNegCol
      4114 4117 9820 9830 8000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4114 4117 9820 9830 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_23bbaa_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7a_23bbaa_δ0I.Mem s35_scale
      (((9820 + 9830 - (4114 + 4117) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7a_23bbaa_hδI.Mem s35_scale
      (((9830 - 9820 + (4117 - 4114) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_23bbaa_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_23bbaa_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7a_23bbaa_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7a_23bbaa_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_23bbaa_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7a_23bbaa_psi_ok
    m7a_23bbaa_pPosCol_ok m7a_23bbaa_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7a_23bbaa_od0_g0_0 :
    m7a_23bbaa_odBoxOk 0
      ⟨192, 193, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private def m7a_23bbaa_od0_g0_boxes : List OddFastBox :=
  [⟨192, 193, 64, 45, 9, 1, false⟩]
private theorem m7a_23bbaa_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_23bbaa_pPos m7a_23bbaa_pNeg m7a_23bbaa_pPosCol m7a_23bbaa_pNegCol
      4114 4117 9820 9830 8000 0 48 1 193 64 192 64 m7a_23bbaa_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_23bbaa_od0_g0 :
    OnRect 4114 4117 9820 9830 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_23bbaa_alpha 48 1 0
        192 64 193 64) :=
  m7a_23bbaa_gOddSeg 0 192 64 (by decide) 193 64 (by decide)
    m7a_23bbaa_od0_g0_boxes rfl m7a_23bbaa_od0_g0_ok

private theorem m7a_23bbaa_od1_g0_0 :
    m7a_23bbaa_odBoxOk 1
      ⟨128, 129, 64, 46, 12, 1, true⟩ = true := by
  decide +kernel
private def m7a_23bbaa_od1_g0_boxes : List OddFastBox :=
  [⟨128, 129, 64, 46, 12, 1, true⟩]
private theorem m7a_23bbaa_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_23bbaa_pPos m7a_23bbaa_pNeg m7a_23bbaa_pPosCol m7a_23bbaa_pNegCol
      4114 4117 9820 9830 8000 1 48 1 129 64 128 64 m7a_23bbaa_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od1_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_23bbaa_od1_g0 :
    OnRect 4114 4117 9820 9830 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_23bbaa_alpha 48 1 1
        128 64 129 64) :=
  m7a_23bbaa_gOddSeg 1 128 64 (by decide) 129 64 (by decide)
    m7a_23bbaa_od1_g0_boxes rfl m7a_23bbaa_od1_g0_ok

private theorem m7a_23bbaa_od2_g0_0 :
    m7a_23bbaa_odBoxOk 2
      ⟨3327, 3359, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_1 :
    m7a_23bbaa_odBoxOk 2
      ⟨3359, 3391, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_2 :
    m7a_23bbaa_odBoxOk 2
      ⟨3391, 3423, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_3 :
    m7a_23bbaa_odBoxOk 2
      ⟨3423, 3455, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_4 :
    m7a_23bbaa_odBoxOk 2
      ⟨3455, 3471, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_5 :
    m7a_23bbaa_odBoxOk 2
      ⟨3471, 3487, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_6 :
    m7a_23bbaa_odBoxOk 2
      ⟨3487, 3503, 1024, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_7 :
    m7a_23bbaa_odBoxOk 2
      ⟨3503, 3519, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_8 :
    m7a_23bbaa_odBoxOk 2
      ⟨3519, 3535, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_9 :
    m7a_23bbaa_odBoxOk 2
      ⟨3535, 3551, 1024, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_10 :
    m7a_23bbaa_odBoxOk 2
      ⟨3551, 3567, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_11 :
    m7a_23bbaa_odBoxOk 2
      ⟨3567, 3583, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_12 :
    m7a_23bbaa_odBoxOk 2
      ⟨3583, 3599, 1024, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_13 :
    m7a_23bbaa_odBoxOk 2
      ⟨3599, 3607, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_14 :
    m7a_23bbaa_odBoxOk 2
      ⟨3607, 3623, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_15 :
    m7a_23bbaa_odBoxOk 2
      ⟨3623, 3639, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_16 :
    m7a_23bbaa_odBoxOk 2
      ⟨3639, 3655, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_17 :
    m7a_23bbaa_odBoxOk 2
      ⟨3655, 3671, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_18 :
    m7a_23bbaa_odBoxOk 2
      ⟨3671, 3687, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_19 :
    m7a_23bbaa_odBoxOk 2
      ⟨3687, 3703, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_20 :
    m7a_23bbaa_odBoxOk 2
      ⟨3703, 3719, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_21 :
    m7a_23bbaa_odBoxOk 2
      ⟨3719, 3735, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_22 :
    m7a_23bbaa_odBoxOk 2
      ⟨3735, 3767, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_23 :
    m7a_23bbaa_odBoxOk 2
      ⟨3767, 3799, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_24 :
    m7a_23bbaa_odBoxOk 2
      ⟨3799, 3831, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_25 :
    m7a_23bbaa_odBoxOk 2
      ⟨3831, 3863, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_26 :
    m7a_23bbaa_odBoxOk 2
      ⟨3863, 3895, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_27 :
    m7a_23bbaa_odBoxOk 2
      ⟨3895, 3927, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_28 :
    m7a_23bbaa_odBoxOk 2
      ⟨3927, 3959, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_29 :
    m7a_23bbaa_odBoxOk 2
      ⟨3959, 3991, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_30 :
    m7a_23bbaa_odBoxOk 2
      ⟨3991, 4023, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_31 :
    m7a_23bbaa_odBoxOk 2
      ⟨4023, 4055, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_32 :
    m7a_23bbaa_odBoxOk 2
      ⟨4055, 4087, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_33 :
    m7a_23bbaa_odBoxOk 2
      ⟨4087, 4119, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_34 :
    m7a_23bbaa_odBoxOk 2
      ⟨4119, 4151, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_35 :
    m7a_23bbaa_odBoxOk 2
      ⟨4151, 4183, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_36 :
    m7a_23bbaa_odBoxOk 2
      ⟨4183, 4215, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_37 :
    m7a_23bbaa_odBoxOk 2
      ⟨4215, 4247, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_38 :
    m7a_23bbaa_odBoxOk 2
      ⟨4247, 4279, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_39 :
    m7a_23bbaa_odBoxOk 2
      ⟨4279, 4311, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_40 :
    m7a_23bbaa_odBoxOk 2
      ⟨4311, 4343, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_41 :
    m7a_23bbaa_odBoxOk 2
      ⟨4343, 4375, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_42 :
    m7a_23bbaa_odBoxOk 2
      ⟨4375, 4407, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_43 :
    m7a_23bbaa_odBoxOk 2
      ⟨4407, 4439, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_44 :
    m7a_23bbaa_odBoxOk 2
      ⟨4439, 4471, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_45 :
    m7a_23bbaa_odBoxOk 2
      ⟨4471, 4503, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_46 :
    m7a_23bbaa_odBoxOk 2
      ⟨4503, 4535, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_47 :
    m7a_23bbaa_odBoxOk 2
      ⟨4535, 4567, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_48 :
    m7a_23bbaa_odBoxOk 2
      ⟨4567, 4599, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_49 :
    m7a_23bbaa_odBoxOk 2
      ⟨4599, 4631, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_50 :
    m7a_23bbaa_odBoxOk 2
      ⟨4631, 4663, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_51 :
    m7a_23bbaa_odBoxOk 2
      ⟨4663, 4695, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_52 :
    m7a_23bbaa_odBoxOk 2
      ⟨4695, 4727, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od2_g0_53 :
    m7a_23bbaa_odBoxOk 2
      ⟨4727, 4767, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def m7a_23bbaa_od2_g0_boxes : List OddFastBox :=
  [⟨3327, 3359, 1024, 45, 12, 1, true⟩, ⟨3359, 3391, 1024, 45, 12, 1, true⟩,
   ⟨3391, 3423, 1024, 45, 13, 1, true⟩, ⟨3423, 3455, 1024, 45, 15, 1, true⟩,
   ⟨3455, 3471, 1024, 45, 13, 1, true⟩, ⟨3471, 3487, 1024, 45, 13, 1, true⟩,
   ⟨3487, 3503, 1024, 45, 14, 1, true⟩, ⟨3503, 3519, 1024, 45, 15, 1, true⟩,
   ⟨3519, 3535, 1024, 45, 15, 1, true⟩, ⟨3535, 3551, 1024, 45, 16, 1, true⟩,
   ⟨3551, 3567, 1024, 45, 15, 1, true⟩, ⟨3567, 3583, 1024, 45, 15, 1, true⟩,
   ⟨3583, 3599, 1024, 45, 14, 1, true⟩, ⟨3599, 3607, 1024, 45, 13, 1, false⟩,
   ⟨3607, 3623, 1024, 45, 15, 1, false⟩, ⟨3623, 3639, 1024, 45, 13, 1, false⟩,
   ⟨3639, 3655, 1024, 45, 13, 1, false⟩, ⟨3655, 3671, 1024, 45, 13, 1, false⟩,
   ⟨3671, 3687, 1024, 45, 12, 1, false⟩, ⟨3687, 3703, 1024, 45, 12, 1, false⟩,
   ⟨3703, 3719, 1024, 45, 12, 1, false⟩, ⟨3719, 3735, 1024, 45, 12, 1, false⟩,
   ⟨3735, 3767, 1024, 45, 14, 1, false⟩, ⟨3767, 3799, 1024, 45, 13, 1, false⟩,
   ⟨3799, 3831, 1024, 45, 12, 1, false⟩, ⟨3831, 3863, 1024, 45, 12, 1, false⟩,
   ⟨3863, 3895, 1024, 45, 12, 1, false⟩, ⟨3895, 3927, 1024, 45, 11, 1, false⟩,
   ⟨3927, 3959, 1024, 45, 11, 1, false⟩, ⟨3959, 3991, 1024, 45, 11, 1, false⟩,
   ⟨3991, 4023, 1024, 45, 11, 1, false⟩, ⟨4023, 4055, 1024, 45, 11, 1, false⟩,
   ⟨4055, 4087, 1024, 45, 11, 1, false⟩, ⟨4087, 4119, 1024, 45, 11, 1, false⟩,
   ⟨4119, 4151, 1024, 44, 11, 1, false⟩, ⟨4151, 4183, 1024, 44, 11, 1, false⟩,
   ⟨4183, 4215, 1024, 44, 11, 1, false⟩, ⟨4215, 4247, 1024, 44, 11, 1, false⟩,
   ⟨4247, 4279, 1024, 44, 11, 1, false⟩, ⟨4279, 4311, 1024, 44, 11, 1, false⟩,
   ⟨4311, 4343, 1024, 44, 11, 1, false⟩, ⟨4343, 4375, 1024, 44, 11, 1, false⟩,
   ⟨4375, 4407, 1024, 44, 11, 1, false⟩, ⟨4407, 4439, 1024, 44, 11, 1, false⟩,
   ⟨4439, 4471, 1024, 44, 11, 1, false⟩, ⟨4471, 4503, 1024, 44, 11, 1, false⟩,
   ⟨4503, 4535, 1024, 44, 11, 1, false⟩, ⟨4535, 4567, 1024, 44, 11, 1, false⟩,
   ⟨4567, 4599, 1024, 44, 11, 1, false⟩, ⟨4599, 4631, 1024, 44, 11, 1, false⟩,
   ⟨4631, 4663, 1024, 44, 11, 1, false⟩, ⟨4663, 4695, 1024, 44, 11, 1, false⟩,
   ⟨4695, 4727, 1024, 44, 10, 1, false⟩, ⟨4727, 4767, 1024, 44, 11, 1, false⟩]
private theorem m7a_23bbaa_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_23bbaa_pPos m7a_23bbaa_pNeg m7a_23bbaa_pPosCol m7a_23bbaa_pNegCol
      4114 4117 9820 9830 8000 2 48 1 4767 1024 3327 1024 m7a_23bbaa_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od2_g0_53 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_23bbaa_od2_g0 :
    OnRect 4114 4117 9820 9830 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_23bbaa_alpha 48 1 2
        3327 1024 4767 1024) :=
  m7a_23bbaa_gOddSeg 2 3327 1024 (by decide) 4767 1024 (by decide)
    m7a_23bbaa_od2_g0_boxes rfl m7a_23bbaa_od2_g0_ok

private theorem m7a_23bbaa_od3_g0_0 :
    m7a_23bbaa_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od3_g0_1 :
    m7a_23bbaa_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od3_g0_2 :
    m7a_23bbaa_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od3_g0_3 :
    m7a_23bbaa_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od3_g0_4 :
    m7a_23bbaa_odBoxOk 3
      ⟨139, 140, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od3_g0_5 :
    m7a_23bbaa_odBoxOk 3
      ⟨140, 141, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od3_g0_6 :
    m7a_23bbaa_odBoxOk 3
      ⟨141, 142, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od3_g0_7 :
    m7a_23bbaa_odBoxOk 3
      ⟨142, 143, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od3_g0_8 :
    m7a_23bbaa_odBoxOk 3
      ⟨143, 144, 32, 44, 18, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od3_g0_9 :
    m7a_23bbaa_odBoxOk 3
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od3_g0_10 :
    m7a_23bbaa_odBoxOk 3
      ⟨289, 290, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od3_g0_11 :
    m7a_23bbaa_odBoxOk 3
      ⟨290, 291, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od3_g0_12 :
    m7a_23bbaa_odBoxOk 3
      ⟨291, 292, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od3_g0_13 :
    m7a_23bbaa_odBoxOk 3
      ⟨292, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od3_g0_14 :
    m7a_23bbaa_odBoxOk 3
      ⟨293, 294, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od3_g0_15 :
    m7a_23bbaa_odBoxOk 3
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od3_g0_16 :
    m7a_23bbaa_odBoxOk 3
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od3_g0_17 :
    m7a_23bbaa_odBoxOk 3
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od3_g0_18 :
    m7a_23bbaa_odBoxOk 3
      ⟨297, 298, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od3_g0_19 :
    m7a_23bbaa_odBoxOk 3
      ⟨298, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od3_g0_20 :
    m7a_23bbaa_odBoxOk 3
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od3_g0_21 :
    m7a_23bbaa_odBoxOk 3
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od3_g0_22 :
    m7a_23bbaa_odBoxOk 3
      ⟨301, 303, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od3_g0_23 :
    m7a_23bbaa_odBoxOk 3
      ⟨303, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od3_g0_24 :
    m7a_23bbaa_odBoxOk 3
      ⟨305, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od3_g0_25 :
    m7a_23bbaa_odBoxOk 3
      ⟨307, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od3_g0_26 :
    m7a_23bbaa_odBoxOk 3
      ⟨309, 311, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od3_g0_27 :
    m7a_23bbaa_odBoxOk 3
      ⟨311, 313, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od3_g0_28 :
    m7a_23bbaa_odBoxOk 3
      ⟨313, 315, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od3_g0_29 :
    m7a_23bbaa_odBoxOk 3
      ⟨315, 317, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od3_g0_30 :
    m7a_23bbaa_odBoxOk 3
      ⟨317, 319, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private def m7a_23bbaa_od3_g0_boxes : List OddFastBox :=
  [⟨135, 136, 32, 44, 12, 1, true⟩, ⟨136, 137, 32, 44, 12, 1, true⟩,
   ⟨137, 138, 32, 44, 12, 1, true⟩, ⟨138, 139, 32, 44, 12, 1, true⟩,
   ⟨139, 140, 32, 44, 13, 1, true⟩, ⟨140, 141, 32, 44, 13, 1, true⟩,
   ⟨141, 142, 32, 44, 14, 1, true⟩, ⟨142, 143, 32, 44, 14, 1, true⟩,
   ⟨143, 144, 32, 44, 18, 1, true⟩, ⟨288, 289, 64, 44, 13, 1, false⟩,
   ⟨289, 290, 64, 44, 13, 1, false⟩, ⟨290, 291, 64, 44, 13, 1, false⟩,
   ⟨291, 292, 64, 44, 13, 1, false⟩, ⟨292, 293, 64, 44, 13, 1, false⟩,
   ⟨293, 294, 64, 44, 13, 1, false⟩, ⟨294, 295, 64, 44, 12, 1, false⟩,
   ⟨295, 296, 64, 44, 12, 1, false⟩, ⟨296, 297, 64, 44, 12, 1, false⟩,
   ⟨297, 298, 64, 44, 12, 1, false⟩, ⟨298, 299, 64, 44, 12, 1, false⟩,
   ⟨299, 300, 64, 44, 12, 1, false⟩, ⟨300, 301, 64, 44, 12, 1, false⟩,
   ⟨301, 303, 64, 44, 14, 1, false⟩, ⟨303, 305, 64, 44, 12, 1, false⟩,
   ⟨305, 307, 64, 44, 12, 1, false⟩, ⟨307, 309, 64, 44, 12, 1, false⟩,
   ⟨309, 311, 64, 44, 11, 1, false⟩, ⟨311, 313, 64, 44, 11, 1, false⟩,
   ⟨313, 315, 64, 44, 11, 1, false⟩, ⟨315, 317, 64, 44, 11, 1, false⟩,
   ⟨317, 319, 64, 44, 10, 1, false⟩]
private theorem m7a_23bbaa_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_23bbaa_pPos m7a_23bbaa_pNeg m7a_23bbaa_pPosCol m7a_23bbaa_pNegCol
      4114 4117 9820 9830 8000 3 48 1 319 64 135 32 m7a_23bbaa_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_23bbaa_od3_g0_30 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_23bbaa_od3_g0 :
    OnRect 4114 4117 9820 9830 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_23bbaa_alpha 48 1 3
        135 32 319 64) :=
  m7a_23bbaa_gOddSeg 3 135 32 (by decide) 319 64 (by decide)
    m7a_23bbaa_od3_g0_boxes rfl m7a_23bbaa_od3_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
