/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A20aaCore

/-!
# Tile-level gap boxes for `m7a_20aa` (windows the parent `pcp004` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7a_20aa_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7a_20aa_m11 m7a_20aa_m12 m7a_20aa_m22
      m7a_20aa_m11Col m7a_20aa_m12Col m7a_20aa_m22Col
      m7a_20aa_hsI m7a_20aa_hσI m7a_20aa_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2054 2057 4840 4850 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7a_20aa_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_20aa_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7a_20aa_m11 m7a_20aa_m12 m7a_20aa_m22
    m7a_20aa_m11Col m7a_20aa_m12Col m7a_20aa_m22Col
    (by decide) (by decide) (by decide) m7a_20aa_mat_ok
    m7a_20aa_m11Col_ok m7a_20aa_m12Col_ok m7a_20aa_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7a_20aa_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7a_20aa_pPos m7a_20aa_pNeg
      m7a_20aa_pPosCol m7a_20aa_pNegCol
      2054 2057 4840 4850 4000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2054 2057 4840 4850 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_20aa_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7a_20aa_δ0I.Mem s35_scale
      (((4840 + 4850 - (2054 + 2057) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7a_20aa_hδI.Mem s35_scale
      (((4850 - 4840 + (2057 - 2054) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_20aa_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_20aa_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7a_20aa_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7a_20aa_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_20aa_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7a_20aa_psi_ok
    m7a_20aa_pPosCol_ok m7a_20aa_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7a_20aa_od0_g0_0 :
    m7a_20aa_odBoxOk 0
      ⟨192, 193, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private def m7a_20aa_od0_g0_boxes : List OddFastBox :=
  [⟨192, 193, 64, 45, 9, 1, false⟩]
private theorem m7a_20aa_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_20aa_pPos m7a_20aa_pNeg m7a_20aa_pPosCol m7a_20aa_pNegCol
      2054 2057 4840 4850 4000 0 48 1 193 64 192 64 m7a_20aa_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_20aa_od0_g0 :
    OnRect 2054 2057 4840 4850 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_20aa_alpha 48 1 0
        192 64 193 64) :=
  m7a_20aa_gOddSeg 0 192 64 (by decide) 193 64 (by decide)
    m7a_20aa_od0_g0_boxes rfl m7a_20aa_od0_g0_ok

private theorem m7a_20aa_od1_g0_0 :
    m7a_20aa_odBoxOk 1
      ⟨128, 129, 64, 46, 12, 1, true⟩ = true := by
  decide +kernel
private def m7a_20aa_od1_g0_boxes : List OddFastBox :=
  [⟨128, 129, 64, 46, 12, 1, true⟩]
private theorem m7a_20aa_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_20aa_pPos m7a_20aa_pNeg m7a_20aa_pPosCol m7a_20aa_pNegCol
      2054 2057 4840 4850 4000 1 48 1 129 64 128 64 m7a_20aa_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od1_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_20aa_od1_g0 :
    OnRect 2054 2057 4840 4850 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_20aa_alpha 48 1 1
        128 64 129 64) :=
  m7a_20aa_gOddSeg 1 128 64 (by decide) 129 64 (by decide)
    m7a_20aa_od1_g0_boxes rfl m7a_20aa_od1_g0_ok

private theorem m7a_20aa_od2_g0_0 :
    m7a_20aa_odBoxOk 2
      ⟨3327, 3359, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_1 :
    m7a_20aa_odBoxOk 2
      ⟨3359, 3391, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_2 :
    m7a_20aa_odBoxOk 2
      ⟨3391, 3423, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_3 :
    m7a_20aa_odBoxOk 2
      ⟨3423, 3455, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_4 :
    m7a_20aa_odBoxOk 2
      ⟨3455, 3471, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_5 :
    m7a_20aa_odBoxOk 2
      ⟨3471, 3487, 1024, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_6 :
    m7a_20aa_odBoxOk 2
      ⟨3487, 3503, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_7 :
    m7a_20aa_odBoxOk 2
      ⟨3503, 3519, 1024, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_8 :
    m7a_20aa_odBoxOk 2
      ⟨3519, 3535, 1024, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_9 :
    m7a_20aa_odBoxOk 2
      ⟨3535, 3551, 1024, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_10 :
    m7a_20aa_odBoxOk 2
      ⟨3551, 3567, 1024, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_11 :
    m7a_20aa_odBoxOk 2
      ⟨3567, 3583, 1024, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_12 :
    m7a_20aa_odBoxOk 2
      ⟨3583, 3599, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_13 :
    m7a_20aa_odBoxOk 2
      ⟨3599, 3607, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_14 :
    m7a_20aa_odBoxOk 2
      ⟨3607, 3623, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_15 :
    m7a_20aa_odBoxOk 2
      ⟨3623, 3639, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_16 :
    m7a_20aa_odBoxOk 2
      ⟨3639, 3655, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_17 :
    m7a_20aa_odBoxOk 2
      ⟨3655, 3671, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_18 :
    m7a_20aa_odBoxOk 2
      ⟨3671, 3687, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_19 :
    m7a_20aa_odBoxOk 2
      ⟨3687, 3703, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_20 :
    m7a_20aa_odBoxOk 2
      ⟨3703, 3719, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_21 :
    m7a_20aa_odBoxOk 2
      ⟨3719, 3735, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_22 :
    m7a_20aa_odBoxOk 2
      ⟨3735, 3767, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_23 :
    m7a_20aa_odBoxOk 2
      ⟨3767, 3799, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_24 :
    m7a_20aa_odBoxOk 2
      ⟨3799, 3831, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_25 :
    m7a_20aa_odBoxOk 2
      ⟨3831, 3863, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_26 :
    m7a_20aa_odBoxOk 2
      ⟨3863, 3895, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_27 :
    m7a_20aa_odBoxOk 2
      ⟨3895, 3927, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_28 :
    m7a_20aa_odBoxOk 2
      ⟨3927, 3959, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_29 :
    m7a_20aa_odBoxOk 2
      ⟨3959, 3991, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_30 :
    m7a_20aa_odBoxOk 2
      ⟨3991, 4023, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_31 :
    m7a_20aa_odBoxOk 2
      ⟨4023, 4055, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_32 :
    m7a_20aa_odBoxOk 2
      ⟨4055, 4087, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_33 :
    m7a_20aa_odBoxOk 2
      ⟨4087, 4119, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_34 :
    m7a_20aa_odBoxOk 2
      ⟨4119, 4151, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_35 :
    m7a_20aa_odBoxOk 2
      ⟨4151, 4183, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_36 :
    m7a_20aa_odBoxOk 2
      ⟨4183, 4215, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_37 :
    m7a_20aa_odBoxOk 2
      ⟨4215, 4247, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_38 :
    m7a_20aa_odBoxOk 2
      ⟨4247, 4279, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_39 :
    m7a_20aa_odBoxOk 2
      ⟨4279, 4311, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_40 :
    m7a_20aa_odBoxOk 2
      ⟨4311, 4343, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_41 :
    m7a_20aa_odBoxOk 2
      ⟨4343, 4375, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_42 :
    m7a_20aa_odBoxOk 2
      ⟨4375, 4407, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_43 :
    m7a_20aa_odBoxOk 2
      ⟨4407, 4439, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_44 :
    m7a_20aa_odBoxOk 2
      ⟨4439, 4471, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_45 :
    m7a_20aa_odBoxOk 2
      ⟨4471, 4503, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_46 :
    m7a_20aa_odBoxOk 2
      ⟨4503, 4535, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_47 :
    m7a_20aa_odBoxOk 2
      ⟨4535, 4567, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_48 :
    m7a_20aa_odBoxOk 2
      ⟨4567, 4599, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_49 :
    m7a_20aa_odBoxOk 2
      ⟨4599, 4663, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od2_g0_50 :
    m7a_20aa_odBoxOk 2
      ⟨4663, 4719, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def m7a_20aa_od2_g0_boxes : List OddFastBox :=
  [⟨3327, 3359, 1024, 45, 12, 1, true⟩, ⟨3359, 3391, 1024, 45, 13, 1, true⟩,
   ⟨3391, 3423, 1024, 45, 13, 1, true⟩, ⟨3423, 3455, 1024, 45, 15, 1, true⟩,
   ⟨3455, 3471, 1024, 45, 13, 1, true⟩, ⟨3471, 3487, 1024, 45, 14, 1, true⟩,
   ⟨3487, 3503, 1024, 45, 15, 1, true⟩, ⟨3503, 3519, 1024, 45, 16, 1, true⟩,
   ⟨3519, 3535, 1024, 45, 15, 4, true⟩, ⟨3535, 3551, 1024, 45, 15, 4, true⟩,
   ⟨3551, 3567, 1024, 45, 15, 4, true⟩, ⟨3567, 3583, 1024, 45, 16, 1, true⟩,
   ⟨3583, 3599, 1024, 45, 15, 1, true⟩, ⟨3599, 3607, 1024, 45, 13, 1, false⟩,
   ⟨3607, 3623, 1024, 45, 15, 1, false⟩, ⟨3623, 3639, 1024, 45, 14, 1, false⟩,
   ⟨3639, 3655, 1024, 45, 13, 1, false⟩, ⟨3655, 3671, 1024, 45, 13, 1, false⟩,
   ⟨3671, 3687, 1024, 45, 13, 1, false⟩, ⟨3687, 3703, 1024, 45, 12, 1, false⟩,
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
   ⟨4567, 4599, 1024, 44, 11, 1, false⟩, ⟨4599, 4663, 1024, 44, 13, 1, false⟩,
   ⟨4663, 4719, 1024, 44, 11, 1, false⟩]
private theorem m7a_20aa_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_20aa_pPos m7a_20aa_pNeg m7a_20aa_pPosCol m7a_20aa_pNegCol
      2054 2057 4840 4850 4000 2 48 1 4719 1024 3327 1024 m7a_20aa_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od2_g0_50 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_20aa_od2_g0 :
    OnRect 2054 2057 4840 4850 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_20aa_alpha 48 1 2
        3327 1024 4719 1024) :=
  m7a_20aa_gOddSeg 2 3327 1024 (by decide) 4719 1024 (by decide)
    m7a_20aa_od2_g0_boxes rfl m7a_20aa_od2_g0_ok

private theorem m7a_20aa_od3_g0_0 :
    m7a_20aa_odBoxOk 3
      ⟨4331, 4363, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od3_g0_1 :
    m7a_20aa_odBoxOk 3
      ⟨4363, 4395, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od3_g0_2 :
    m7a_20aa_odBoxOk 3
      ⟨4395, 4427, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od3_g0_3 :
    m7a_20aa_odBoxOk 3
      ⟨4427, 4459, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od3_g0_4 :
    m7a_20aa_odBoxOk 3
      ⟨4459, 4491, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od3_g0_5 :
    m7a_20aa_odBoxOk 3
      ⟨4491, 4523, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od3_g0_6 :
    m7a_20aa_odBoxOk 3
      ⟨4523, 4555, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od3_g0_7 :
    m7a_20aa_odBoxOk 3
      ⟨4555, 4571, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od3_g0_8 :
    m7a_20aa_odBoxOk 3
      ⟨4571, 4587, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od3_g0_9 :
    m7a_20aa_odBoxOk 3
      ⟨4587, 4603, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od3_g0_10 :
    m7a_20aa_odBoxOk 3
      ⟨4603, 4619, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od3_g0_11 :
    m7a_20aa_odBoxOk 3
      ⟨4619, 4635, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od3_g0_12 :
    m7a_20aa_odBoxOk 3
      ⟨4635, 4651, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od3_g0_13 :
    m7a_20aa_odBoxOk 3
      ⟨4651, 4667, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od3_g0_14 :
    m7a_20aa_odBoxOk 3
      ⟨4667, 4683, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od3_g0_15 :
    m7a_20aa_odBoxOk 3
      ⟨4683, 4699, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od3_g0_16 :
    m7a_20aa_odBoxOk 3
      ⟨4699, 4715, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od3_g0_17 :
    m7a_20aa_odBoxOk 3
      ⟨4715, 4731, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od3_g0_18 :
    m7a_20aa_odBoxOk 3
      ⟨4731, 4747, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od3_g0_19 :
    m7a_20aa_odBoxOk 3
      ⟨4747, 4763, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od3_g0_20 :
    m7a_20aa_odBoxOk 3
      ⟨4763, 4779, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od3_g0_21 :
    m7a_20aa_odBoxOk 3
      ⟨4779, 4795, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od3_g0_22 :
    m7a_20aa_odBoxOk 3
      ⟨4795, 4811, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od3_g0_23 :
    m7a_20aa_odBoxOk 3
      ⟨4811, 4827, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od3_g0_24 :
    m7a_20aa_odBoxOk 3
      ⟨4827, 4859, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od3_g0_25 :
    m7a_20aa_odBoxOk 3
      ⟨4859, 4891, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od3_g0_26 :
    m7a_20aa_odBoxOk 3
      ⟨4891, 4923, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od3_g0_27 :
    m7a_20aa_odBoxOk 3
      ⟨4923, 4955, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od3_g0_28 :
    m7a_20aa_odBoxOk 3
      ⟨4955, 4987, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od3_g0_29 :
    m7a_20aa_odBoxOk 3
      ⟨4987, 5019, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od3_g0_30 :
    m7a_20aa_odBoxOk 3
      ⟨5019, 5051, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od3_g0_31 :
    m7a_20aa_odBoxOk 3
      ⟨5051, 5083, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od3_g0_32 :
    m7a_20aa_odBoxOk 3
      ⟨5083, 5115, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def m7a_20aa_od3_g0_boxes : List OddFastBox :=
  [⟨4331, 4363, 1024, 44, 12, 1, true⟩, ⟨4363, 4395, 1024, 44, 12, 1, true⟩,
   ⟨4395, 4427, 1024, 44, 12, 1, true⟩, ⟨4427, 4459, 1024, 44, 12, 1, true⟩,
   ⟨4459, 4491, 1024, 44, 13, 1, true⟩, ⟨4491, 4523, 1024, 44, 14, 1, true⟩,
   ⟨4523, 4555, 1024, 44, 14, 1, true⟩, ⟨4555, 4571, 1024, 44, 13, 1, true⟩,
   ⟨4571, 4587, 1024, 44, 13, 1, true⟩, ⟨4587, 4603, 1024, 44, 13, 1, true⟩,
   ⟨4603, 4619, 1024, 44, 13, 1, true⟩, ⟨4619, 4635, 1024, 44, 14, 1, false⟩,
   ⟨4635, 4651, 1024, 44, 14, 1, false⟩, ⟨4651, 4667, 1024, 44, 14, 1, false⟩,
   ⟨4667, 4683, 1024, 44, 14, 1, false⟩, ⟨4683, 4699, 1024, 44, 14, 1, false⟩,
   ⟨4699, 4715, 1024, 44, 14, 1, false⟩, ⟨4715, 4731, 1024, 44, 13, 1, false⟩,
   ⟨4731, 4747, 1024, 44, 13, 1, false⟩, ⟨4747, 4763, 1024, 44, 13, 1, false⟩,
   ⟨4763, 4779, 1024, 44, 12, 1, false⟩, ⟨4779, 4795, 1024, 44, 12, 1, false⟩,
   ⟨4795, 4811, 1024, 44, 12, 1, false⟩, ⟨4811, 4827, 1024, 44, 12, 1, false⟩,
   ⟨4827, 4859, 1024, 44, 14, 1, false⟩, ⟨4859, 4891, 1024, 44, 13, 1, false⟩,
   ⟨4891, 4923, 1024, 44, 12, 1, false⟩, ⟨4923, 4955, 1024, 44, 12, 1, false⟩,
   ⟨4955, 4987, 1024, 44, 12, 1, false⟩, ⟨4987, 5019, 1024, 44, 11, 1, false⟩,
   ⟨5019, 5051, 1024, 44, 11, 1, false⟩, ⟨5051, 5083, 1024, 44, 11, 1, false⟩,
   ⟨5083, 5115, 1024, 44, 11, 1, false⟩]
private theorem m7a_20aa_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_20aa_pPos m7a_20aa_pNeg m7a_20aa_pPosCol m7a_20aa_pNegCol
      2054 2057 4840 4850 4000 3 48 1 5115 1024 4331 1024 m7a_20aa_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od3_g0_32 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_20aa_od3_g0 :
    OnRect 2054 2057 4840 4850 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_20aa_alpha 48 1 3
        4331 1024 5115 1024) :=
  m7a_20aa_gOddSeg 3 4331 1024 (by decide) 5115 1024 (by decide)
    m7a_20aa_od3_g0_boxes rfl m7a_20aa_od3_g0_ok

private theorem m7a_20aa_od5_g0_0 :
    m7a_20aa_odBoxOk 5
      ⟨6569, 6605, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od5_g0_1 :
    m7a_20aa_odBoxOk 5
      ⟨6605, 6641, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od5_g0_2 :
    m7a_20aa_odBoxOk 5
      ⟨6641, 6677, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_20aa_od5_g0_3 :
    m7a_20aa_odBoxOk 5
      ⟨6677, 6713, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private def m7a_20aa_od5_g0_boxes : List OddFastBox :=
  [⟨6569, 6605, 1024, 42, 12, 1, true⟩, ⟨6605, 6641, 1024, 42, 12, 1, true⟩,
   ⟨6641, 6677, 1024, 42, 12, 1, true⟩, ⟨6677, 6713, 1024, 42, 13, 1, false⟩]
private theorem m7a_20aa_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_20aa_pPos m7a_20aa_pNeg m7a_20aa_pPosCol m7a_20aa_pNegCol
      2054 2057 4840 4850 4000 5 48 1 6713 1024 6569 1024 m7a_20aa_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_20aa_od5_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_20aa_od5_g0 :
    OnRect 2054 2057 4840 4850 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_20aa_alpha 48 1 5
        6569 1024 6713 1024) :=
  m7a_20aa_gOddSeg 5 6569 1024 (by decide) 6713 1024 (by decide)
    m7a_20aa_od5_g0_boxes rfl m7a_20aa_od5_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
