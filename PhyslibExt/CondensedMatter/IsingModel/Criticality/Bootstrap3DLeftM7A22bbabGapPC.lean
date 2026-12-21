/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A22bbabCore

/-!
# Tile-level gap boxes for `m7a_22bbab` (windows the parent `pcp025` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7a_22bbab_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7a_22bbab_m11 m7a_22bbab_m12 m7a_22bbab_m22
      m7a_22bbab_m11Col m7a_22bbab_m12Col m7a_22bbab_m22Col
      m7a_22bbab_hsI m7a_22bbab_hσI m7a_22bbab_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4117 4120 9780 9790 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7a_22bbab_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_22bbab_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7a_22bbab_m11 m7a_22bbab_m12 m7a_22bbab_m22
    m7a_22bbab_m11Col m7a_22bbab_m12Col m7a_22bbab_m22Col
    (by decide) (by decide) (by decide) m7a_22bbab_mat_ok
    m7a_22bbab_m11Col_ok m7a_22bbab_m12Col_ok m7a_22bbab_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7a_22bbab_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7a_22bbab_pPos m7a_22bbab_pNeg
      m7a_22bbab_pPosCol m7a_22bbab_pNegCol
      4117 4120 9780 9790 8000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4117 4120 9780 9790 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_22bbab_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7a_22bbab_δ0I.Mem s35_scale
      (((9780 + 9790 - (4117 + 4120) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7a_22bbab_hδI.Mem s35_scale
      (((9790 - 9780 + (4120 - 4117) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_22bbab_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_22bbab_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7a_22bbab_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7a_22bbab_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_22bbab_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7a_22bbab_psi_ok
    m7a_22bbab_pPosCol_ok m7a_22bbab_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7a_22bbab_od0_g0_0 :
    m7a_22bbab_odBoxOk 0
      ⟨192, 193, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private def m7a_22bbab_od0_g0_boxes : List OddFastBox :=
  [⟨192, 193, 64, 45, 9, 1, false⟩]
private theorem m7a_22bbab_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_22bbab_pPos m7a_22bbab_pNeg m7a_22bbab_pPosCol m7a_22bbab_pNegCol
      4117 4120 9780 9790 8000 0 48 1 193 64 192 64 m7a_22bbab_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_22bbab_od0_g0 :
    OnRect 4117 4120 9780 9790 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_22bbab_alpha 48 1 0
        192 64 193 64) :=
  m7a_22bbab_gOddSeg 0 192 64 (by decide) 193 64 (by decide)
    m7a_22bbab_od0_g0_boxes rfl m7a_22bbab_od0_g0_ok

private theorem m7a_22bbab_od1_g0_0 :
    m7a_22bbab_odBoxOk 1
      ⟨128, 129, 64, 46, 12, 1, true⟩ = true := by
  decide +kernel
private def m7a_22bbab_od1_g0_boxes : List OddFastBox :=
  [⟨128, 129, 64, 46, 12, 1, true⟩]
private theorem m7a_22bbab_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_22bbab_pPos m7a_22bbab_pNeg m7a_22bbab_pPosCol m7a_22bbab_pNegCol
      4117 4120 9780 9790 8000 1 48 1 129 64 128 64 m7a_22bbab_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od1_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_22bbab_od1_g0 :
    OnRect 4117 4120 9780 9790 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_22bbab_alpha 48 1 1
        128 64 129 64) :=
  m7a_22bbab_gOddSeg 1 128 64 (by decide) 129 64 (by decide)
    m7a_22bbab_od1_g0_boxes rfl m7a_22bbab_od1_g0_ok

private theorem m7a_22bbab_od2_g0_0 :
    m7a_22bbab_odBoxOk 2
      ⟨3327, 3359, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_1 :
    m7a_22bbab_odBoxOk 2
      ⟨3359, 3391, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_2 :
    m7a_22bbab_odBoxOk 2
      ⟨3391, 3423, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_3 :
    m7a_22bbab_odBoxOk 2
      ⟨3423, 3455, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_4 :
    m7a_22bbab_odBoxOk 2
      ⟨3455, 3471, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_5 :
    m7a_22bbab_odBoxOk 2
      ⟨3471, 3487, 1024, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_6 :
    m7a_22bbab_odBoxOk 2
      ⟨3487, 3503, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_7 :
    m7a_22bbab_odBoxOk 2
      ⟨3503, 3511, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_8 :
    m7a_22bbab_odBoxOk 2
      ⟨3511, 3519, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_9 :
    m7a_22bbab_odBoxOk 2
      ⟨3519, 3527, 1024, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_10 :
    m7a_22bbab_odBoxOk 2
      ⟨3527, 3535, 1024, 45, 19, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_11 :
    m7a_22bbab_odBoxOk 2
      ⟨3535, 3539, 1024, 51, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_12 :
    m7a_22bbab_odBoxOk 2
      ⟨3539, 3543, 1024, 51, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_13 :
    m7a_22bbab_odBoxOk 2
      ⟨3543, 3547, 1024, 51, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_14 :
    m7a_22bbab_odBoxOk 2
      ⟨3547, 3555, 1024, 45, 19, 5, true⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_15 :
    m7a_22bbab_odBoxOk 2
      ⟨3555, 3563, 1024, 45, 19, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_16 :
    m7a_22bbab_odBoxOk 2
      ⟨3563, 3571, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_17 :
    m7a_22bbab_odBoxOk 2
      ⟨3571, 3587, 1024, 45, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_18 :
    m7a_22bbab_odBoxOk 2
      ⟨3587, 3595, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_19 :
    m7a_22bbab_odBoxOk 2
      ⟨3595, 3603, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_20 :
    m7a_22bbab_odBoxOk 2
      ⟨3603, 3611, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_21 :
    m7a_22bbab_odBoxOk 2
      ⟨3611, 3619, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_22 :
    m7a_22bbab_odBoxOk 2
      ⟨3619, 3635, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_23 :
    m7a_22bbab_odBoxOk 2
      ⟨3635, 3651, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_24 :
    m7a_22bbab_odBoxOk 2
      ⟨3651, 3667, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_25 :
    m7a_22bbab_odBoxOk 2
      ⟨3667, 3683, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_26 :
    m7a_22bbab_odBoxOk 2
      ⟨3683, 3699, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_27 :
    m7a_22bbab_odBoxOk 2
      ⟨3699, 3715, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_28 :
    m7a_22bbab_odBoxOk 2
      ⟨3715, 3731, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_29 :
    m7a_22bbab_odBoxOk 2
      ⟨3731, 3747, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_30 :
    m7a_22bbab_odBoxOk 2
      ⟨3747, 3779, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_31 :
    m7a_22bbab_odBoxOk 2
      ⟨3779, 3811, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_32 :
    m7a_22bbab_odBoxOk 2
      ⟨3811, 3843, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_33 :
    m7a_22bbab_odBoxOk 2
      ⟨3843, 3875, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_34 :
    m7a_22bbab_odBoxOk 2
      ⟨3875, 3907, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_35 :
    m7a_22bbab_odBoxOk 2
      ⟨3907, 3939, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_36 :
    m7a_22bbab_odBoxOk 2
      ⟨3939, 3971, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_37 :
    m7a_22bbab_odBoxOk 2
      ⟨3971, 4003, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_38 :
    m7a_22bbab_odBoxOk 2
      ⟨4003, 4035, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_39 :
    m7a_22bbab_odBoxOk 2
      ⟨4035, 4067, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_40 :
    m7a_22bbab_odBoxOk 2
      ⟨4067, 4099, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_41 :
    m7a_22bbab_odBoxOk 2
      ⟨4099, 4131, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_42 :
    m7a_22bbab_odBoxOk 2
      ⟨4131, 4163, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_43 :
    m7a_22bbab_odBoxOk 2
      ⟨4163, 4195, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_44 :
    m7a_22bbab_odBoxOk 2
      ⟨4195, 4227, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_45 :
    m7a_22bbab_odBoxOk 2
      ⟨4227, 4259, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_46 :
    m7a_22bbab_odBoxOk 2
      ⟨4259, 4291, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_47 :
    m7a_22bbab_odBoxOk 2
      ⟨4291, 4323, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_48 :
    m7a_22bbab_odBoxOk 2
      ⟨4323, 4355, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_49 :
    m7a_22bbab_odBoxOk 2
      ⟨4355, 4387, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_50 :
    m7a_22bbab_odBoxOk 2
      ⟨4387, 4419, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_51 :
    m7a_22bbab_odBoxOk 2
      ⟨4419, 4451, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_52 :
    m7a_22bbab_odBoxOk 2
      ⟨4451, 4483, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_53 :
    m7a_22bbab_odBoxOk 2
      ⟨4483, 4515, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_54 :
    m7a_22bbab_odBoxOk 2
      ⟨4515, 4547, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_55 :
    m7a_22bbab_odBoxOk 2
      ⟨4547, 4579, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_56 :
    m7a_22bbab_odBoxOk 2
      ⟨4579, 4611, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_57 :
    m7a_22bbab_odBoxOk 2
      ⟨4611, 4643, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_58 :
    m7a_22bbab_odBoxOk 2
      ⟨4643, 4675, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_59 :
    m7a_22bbab_odBoxOk 2
      ⟨4675, 4707, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od2_g0_60 :
    m7a_22bbab_odBoxOk 2
      ⟨4707, 4767, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m7a_22bbab_od2_g0_boxes : List OddFastBox :=
  [⟨3327, 3359, 1024, 45, 12, 1, true⟩, ⟨3359, 3391, 1024, 45, 13, 1, true⟩,
   ⟨3391, 3423, 1024, 45, 13, 1, true⟩, ⟨3423, 3455, 1024, 45, 15, 1, true⟩,
   ⟨3455, 3471, 1024, 45, 13, 1, true⟩, ⟨3471, 3487, 1024, 45, 14, 1, true⟩,
   ⟨3487, 3503, 1024, 45, 15, 1, true⟩, ⟨3503, 3511, 1024, 45, 15, 1, true⟩,
   ⟨3511, 3519, 1024, 45, 15, 1, true⟩, ⟨3519, 3527, 1024, 45, 17, 1, true⟩,
   ⟨3527, 3535, 1024, 45, 19, 4, true⟩, ⟨3535, 3539, 1024, 51, 16, 4, true⟩,
   ⟨3539, 3543, 1024, 51, 17, 4, true⟩, ⟨3543, 3547, 1024, 51, 16, 4, true⟩,
   ⟨3547, 3555, 1024, 45, 19, 5, true⟩, ⟨3555, 3563, 1024, 45, 19, 1, true⟩,
   ⟨3563, 3571, 1024, 45, 15, 1, true⟩, ⟨3571, 3587, 1024, 45, 16, 4, true⟩,
   ⟨3587, 3595, 1024, 45, 14, 1, false⟩, ⟨3595, 3603, 1024, 45, 13, 1, false⟩,
   ⟨3603, 3611, 1024, 45, 13, 1, false⟩, ⟨3611, 3619, 1024, 45, 13, 1, false⟩,
   ⟨3619, 3635, 1024, 45, 15, 1, false⟩, ⟨3635, 3651, 1024, 45, 13, 1, false⟩,
   ⟨3651, 3667, 1024, 45, 13, 1, false⟩, ⟨3667, 3683, 1024, 45, 13, 1, false⟩,
   ⟨3683, 3699, 1024, 45, 12, 1, false⟩, ⟨3699, 3715, 1024, 45, 12, 1, false⟩,
   ⟨3715, 3731, 1024, 45, 12, 1, false⟩, ⟨3731, 3747, 1024, 45, 12, 1, false⟩,
   ⟨3747, 3779, 1024, 45, 13, 1, false⟩, ⟨3779, 3811, 1024, 45, 13, 1, false⟩,
   ⟨3811, 3843, 1024, 45, 12, 1, false⟩, ⟨3843, 3875, 1024, 45, 12, 1, false⟩,
   ⟨3875, 3907, 1024, 45, 11, 1, false⟩, ⟨3907, 3939, 1024, 45, 11, 1, false⟩,
   ⟨3939, 3971, 1024, 45, 11, 1, false⟩, ⟨3971, 4003, 1024, 45, 11, 1, false⟩,
   ⟨4003, 4035, 1024, 45, 11, 1, false⟩, ⟨4035, 4067, 1024, 45, 11, 1, false⟩,
   ⟨4067, 4099, 1024, 45, 11, 1, false⟩, ⟨4099, 4131, 1024, 44, 11, 1, false⟩,
   ⟨4131, 4163, 1024, 44, 11, 1, false⟩, ⟨4163, 4195, 1024, 44, 11, 1, false⟩,
   ⟨4195, 4227, 1024, 44, 11, 1, false⟩, ⟨4227, 4259, 1024, 44, 11, 1, false⟩,
   ⟨4259, 4291, 1024, 44, 11, 1, false⟩, ⟨4291, 4323, 1024, 44, 11, 1, false⟩,
   ⟨4323, 4355, 1024, 44, 11, 1, false⟩, ⟨4355, 4387, 1024, 44, 11, 1, false⟩,
   ⟨4387, 4419, 1024, 44, 11, 1, false⟩, ⟨4419, 4451, 1024, 44, 11, 1, false⟩,
   ⟨4451, 4483, 1024, 44, 11, 1, false⟩, ⟨4483, 4515, 1024, 44, 11, 1, false⟩,
   ⟨4515, 4547, 1024, 44, 11, 1, false⟩, ⟨4547, 4579, 1024, 44, 11, 1, false⟩,
   ⟨4579, 4611, 1024, 44, 11, 1, false⟩, ⟨4611, 4643, 1024, 44, 11, 1, false⟩,
   ⟨4643, 4675, 1024, 44, 11, 1, false⟩, ⟨4675, 4707, 1024, 44, 10, 1, false⟩,
   ⟨4707, 4767, 1024, 44, 12, 1, false⟩]
private theorem m7a_22bbab_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_22bbab_pPos m7a_22bbab_pNeg m7a_22bbab_pPosCol m7a_22bbab_pNegCol
      4117 4120 9780 9790 8000 2 48 1 4767 1024 3327 1024 m7a_22bbab_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od2_g0_60 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_22bbab_od2_g0 :
    OnRect 4117 4120 9780 9790 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_22bbab_alpha 48 1 2
        3327 1024 4767 1024) :=
  m7a_22bbab_gOddSeg 2 3327 1024 (by decide) 4767 1024 (by decide)
    m7a_22bbab_od2_g0_boxes rfl m7a_22bbab_od2_g0_ok

private theorem m7a_22bbab_od3_g0_0 :
    m7a_22bbab_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od3_g0_1 :
    m7a_22bbab_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od3_g0_2 :
    m7a_22bbab_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od3_g0_3 :
    m7a_22bbab_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od3_g0_4 :
    m7a_22bbab_odBoxOk 3
      ⟨139, 140, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od3_g0_5 :
    m7a_22bbab_odBoxOk 3
      ⟨140, 141, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od3_g0_6 :
    m7a_22bbab_odBoxOk 3
      ⟨141, 142, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od3_g0_7 :
    m7a_22bbab_odBoxOk 3
      ⟨142, 143, 32, 44, 18, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od3_g0_8 :
    m7a_22bbab_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od3_g0_9 :
    m7a_22bbab_odBoxOk 3
      ⟨287, 288, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od3_g0_10 :
    m7a_22bbab_odBoxOk 3
      ⟨288, 289, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od3_g0_11 :
    m7a_22bbab_odBoxOk 3
      ⟨289, 290, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od3_g0_12 :
    m7a_22bbab_odBoxOk 3
      ⟨290, 291, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od3_g0_13 :
    m7a_22bbab_odBoxOk 3
      ⟨291, 292, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od3_g0_14 :
    m7a_22bbab_odBoxOk 3
      ⟨292, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od3_g0_15 :
    m7a_22bbab_odBoxOk 3
      ⟨293, 294, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od3_g0_16 :
    m7a_22bbab_odBoxOk 3
      ⟨294, 295, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od3_g0_17 :
    m7a_22bbab_odBoxOk 3
      ⟨295, 296, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od3_g0_18 :
    m7a_22bbab_odBoxOk 3
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od3_g0_19 :
    m7a_22bbab_odBoxOk 3
      ⟨297, 298, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od3_g0_20 :
    m7a_22bbab_odBoxOk 3
      ⟨298, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od3_g0_21 :
    m7a_22bbab_odBoxOk 3
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od3_g0_22 :
    m7a_22bbab_odBoxOk 3
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od3_g0_23 :
    m7a_22bbab_odBoxOk 3
      ⟨301, 303, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od3_g0_24 :
    m7a_22bbab_odBoxOk 3
      ⟨303, 305, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od3_g0_25 :
    m7a_22bbab_odBoxOk 3
      ⟨305, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od3_g0_26 :
    m7a_22bbab_odBoxOk 3
      ⟨307, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od3_g0_27 :
    m7a_22bbab_odBoxOk 3
      ⟨309, 311, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od3_g0_28 :
    m7a_22bbab_odBoxOk 3
      ⟨311, 313, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od3_g0_29 :
    m7a_22bbab_odBoxOk 3
      ⟨313, 315, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od3_g0_30 :
    m7a_22bbab_odBoxOk 3
      ⟨315, 317, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_22bbab_od3_g0_31 :
    m7a_22bbab_odBoxOk 3
      ⟨317, 319, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private def m7a_22bbab_od3_g0_boxes : List OddFastBox :=
  [⟨135, 136, 32, 44, 12, 1, true⟩, ⟨136, 137, 32, 44, 12, 1, true⟩,
   ⟨137, 138, 32, 44, 12, 1, true⟩, ⟨138, 139, 32, 44, 12, 1, true⟩,
   ⟨139, 140, 32, 44, 13, 1, true⟩, ⟨140, 141, 32, 44, 13, 1, true⟩,
   ⟨141, 142, 32, 44, 14, 1, true⟩, ⟨142, 143, 32, 44, 18, 1, true⟩,
   ⟨286, 287, 64, 44, 13, 1, true⟩, ⟨287, 288, 64, 44, 13, 1, true⟩,
   ⟨288, 289, 64, 44, 14, 1, false⟩, ⟨289, 290, 64, 44, 14, 1, false⟩,
   ⟨290, 291, 64, 44, 14, 1, false⟩, ⟨291, 292, 64, 44, 14, 1, false⟩,
   ⟨292, 293, 64, 44, 13, 1, false⟩, ⟨293, 294, 64, 44, 13, 1, false⟩,
   ⟨294, 295, 64, 44, 13, 1, false⟩, ⟨295, 296, 64, 44, 13, 1, false⟩,
   ⟨296, 297, 64, 44, 12, 1, false⟩, ⟨297, 298, 64, 44, 12, 1, false⟩,
   ⟨298, 299, 64, 44, 12, 1, false⟩, ⟨299, 300, 64, 44, 12, 1, false⟩,
   ⟨300, 301, 64, 44, 12, 1, false⟩, ⟨301, 303, 64, 44, 14, 1, false⟩,
   ⟨303, 305, 64, 44, 13, 1, false⟩, ⟨305, 307, 64, 44, 12, 1, false⟩,
   ⟨307, 309, 64, 44, 12, 1, false⟩, ⟨309, 311, 64, 44, 11, 1, false⟩,
   ⟨311, 313, 64, 44, 11, 1, false⟩, ⟨313, 315, 64, 44, 11, 1, false⟩,
   ⟨315, 317, 64, 44, 11, 1, false⟩, ⟨317, 319, 64, 44, 10, 1, false⟩]
private theorem m7a_22bbab_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_22bbab_pPos m7a_22bbab_pNeg m7a_22bbab_pPosCol m7a_22bbab_pNegCol
      4117 4120 9780 9790 8000 3 48 1 319 64 135 32 m7a_22bbab_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_22bbab_od3_g0_31 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_22bbab_od3_g0 :
    OnRect 4117 4120 9780 9790 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_22bbab_alpha 48 1 3
        135 32 319 64) :=
  m7a_22bbab_gOddSeg 3 135 32 (by decide) 319 64 (by decide)
    m7a_22bbab_od3_g0_boxes rfl m7a_22bbab_od3_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
