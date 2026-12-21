/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A27ababCore

/-!
# Tile-level gap boxes for `m7a_27abab` (windows the parent `pcp008` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7a_27abab_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7a_27abab_m11 m7a_27abab_m12 m7a_27abab_m22
      m7a_27abab_m11Col m7a_27abab_m12Col m7a_27abab_m22Col
      m7a_27abab_hsI m7a_27abab_hσI m7a_27abab_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4117 4120 9960 9970 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7a_27abab_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_27abab_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7a_27abab_m11 m7a_27abab_m12 m7a_27abab_m22
    m7a_27abab_m11Col m7a_27abab_m12Col m7a_27abab_m22Col
    (by decide) (by decide) (by decide) m7a_27abab_mat_ok
    m7a_27abab_m11Col_ok m7a_27abab_m12Col_ok m7a_27abab_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7a_27abab_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7a_27abab_pPos m7a_27abab_pNeg
      m7a_27abab_pPosCol m7a_27abab_pNegCol
      4117 4120 9960 9970 8000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4117 4120 9960 9970 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_27abab_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7a_27abab_δ0I.Mem s35_scale
      (((9960 + 9970 - (4117 + 4120) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7a_27abab_hδI.Mem s35_scale
      (((9970 - 9960 + (4120 - 4117) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_27abab_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_27abab_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7a_27abab_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7a_27abab_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_27abab_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7a_27abab_psi_ok
    m7a_27abab_pPosCol_ok m7a_27abab_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7a_27abab_od0_g0_0 :
    m7a_27abab_odBoxOk 0
      ⟨96, 97, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private def m7a_27abab_od0_g0_boxes : List OddFastBox :=
  [⟨96, 97, 32, 45, 11, 1, false⟩]
private theorem m7a_27abab_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_27abab_pPos m7a_27abab_pNeg m7a_27abab_pPosCol m7a_27abab_pNegCol
      4117 4120 9960 9970 8000 0 48 1 97 32 96 32 m7a_27abab_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_27abab_od0_g0 :
    OnRect 4117 4120 9960 9970 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_27abab_alpha 48 1 0
        96 32 97 32) :=
  m7a_27abab_gOddSeg 0 96 32 (by decide) 97 32 (by decide)
    m7a_27abab_od0_g0_boxes rfl m7a_27abab_od0_g0_ok

private theorem m7a_27abab_od1_g0_0 :
    m7a_27abab_odBoxOk 1
      ⟨128, 131, 64, 46, 15, 4, true⟩ = true := by
  decide +kernel
private def m7a_27abab_od1_g0_boxes : List OddFastBox :=
  [⟨128, 131, 64, 46, 15, 4, true⟩]
private theorem m7a_27abab_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_27abab_pPos m7a_27abab_pNeg m7a_27abab_pPosCol m7a_27abab_pNegCol
      4117 4120 9960 9970 8000 1 48 1 131 64 128 64 m7a_27abab_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od1_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_27abab_od1_g0 :
    OnRect 4117 4120 9960 9970 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_27abab_alpha 48 1 1
        128 64 131 64) :=
  m7a_27abab_gOddSeg 1 128 64 (by decide) 131 64 (by decide)
    m7a_27abab_od1_g0_boxes rfl m7a_27abab_od1_g0_ok

private theorem m7a_27abab_od2_g0_0 :
    m7a_27abab_odBoxOk 2
      ⟨3329, 3361, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_1 :
    m7a_27abab_odBoxOk 2
      ⟨3361, 3393, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_2 :
    m7a_27abab_odBoxOk 2
      ⟨3393, 3425, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_3 :
    m7a_27abab_odBoxOk 2
      ⟨3425, 3457, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_4 :
    m7a_27abab_odBoxOk 2
      ⟨3457, 3473, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_5 :
    m7a_27abab_odBoxOk 2
      ⟨3473, 3489, 1024, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_6 :
    m7a_27abab_odBoxOk 2
      ⟨3489, 3505, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_7 :
    m7a_27abab_odBoxOk 2
      ⟨3505, 3513, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_8 :
    m7a_27abab_odBoxOk 2
      ⟨3513, 3521, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_9 :
    m7a_27abab_odBoxOk 2
      ⟨3521, 3529, 1024, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_10 :
    m7a_27abab_odBoxOk 2
      ⟨3529, 3537, 1024, 45, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_11 :
    m7a_27abab_odBoxOk 2
      ⟨3537, 3541, 1024, 51, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_12 :
    m7a_27abab_odBoxOk 2
      ⟨3541, 3545, 1024, 51, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_13 :
    m7a_27abab_odBoxOk 2
      ⟨3545, 3549, 1024, 51, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_14 :
    m7a_27abab_odBoxOk 2
      ⟨3549, 3557, 1024, 45, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_15 :
    m7a_27abab_odBoxOk 2
      ⟨3557, 3565, 1024, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_16 :
    m7a_27abab_odBoxOk 2
      ⟨3565, 3573, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_17 :
    m7a_27abab_odBoxOk 2
      ⟨3573, 3589, 1024, 45, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_18 :
    m7a_27abab_odBoxOk 2
      ⟨3589, 3597, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_19 :
    m7a_27abab_odBoxOk 2
      ⟨3597, 3605, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_20 :
    m7a_27abab_odBoxOk 2
      ⟨3605, 3613, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_21 :
    m7a_27abab_odBoxOk 2
      ⟨3613, 3621, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_22 :
    m7a_27abab_odBoxOk 2
      ⟨3621, 3637, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_23 :
    m7a_27abab_odBoxOk 2
      ⟨3637, 3653, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_24 :
    m7a_27abab_odBoxOk 2
      ⟨3653, 3669, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_25 :
    m7a_27abab_odBoxOk 2
      ⟨3669, 3685, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_26 :
    m7a_27abab_odBoxOk 2
      ⟨3685, 3701, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_27 :
    m7a_27abab_odBoxOk 2
      ⟨3701, 3717, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_28 :
    m7a_27abab_odBoxOk 2
      ⟨3717, 3733, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_29 :
    m7a_27abab_odBoxOk 2
      ⟨3733, 3749, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_30 :
    m7a_27abab_odBoxOk 2
      ⟨3749, 3781, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_31 :
    m7a_27abab_odBoxOk 2
      ⟨3781, 3813, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_32 :
    m7a_27abab_odBoxOk 2
      ⟨3813, 3845, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_33 :
    m7a_27abab_odBoxOk 2
      ⟨3845, 3877, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_34 :
    m7a_27abab_odBoxOk 2
      ⟨3877, 3909, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_35 :
    m7a_27abab_odBoxOk 2
      ⟨3909, 3941, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_36 :
    m7a_27abab_odBoxOk 2
      ⟨3941, 3973, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_37 :
    m7a_27abab_odBoxOk 2
      ⟨3973, 4005, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_38 :
    m7a_27abab_odBoxOk 2
      ⟨4005, 4037, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_39 :
    m7a_27abab_odBoxOk 2
      ⟨4037, 4069, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_40 :
    m7a_27abab_odBoxOk 2
      ⟨4069, 4101, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_41 :
    m7a_27abab_odBoxOk 2
      ⟨4101, 4133, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_42 :
    m7a_27abab_odBoxOk 2
      ⟨4133, 4165, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_43 :
    m7a_27abab_odBoxOk 2
      ⟨4165, 4197, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_44 :
    m7a_27abab_odBoxOk 2
      ⟨4197, 4229, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_45 :
    m7a_27abab_odBoxOk 2
      ⟨4229, 4261, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_46 :
    m7a_27abab_odBoxOk 2
      ⟨4261, 4293, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_47 :
    m7a_27abab_odBoxOk 2
      ⟨4293, 4325, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_48 :
    m7a_27abab_odBoxOk 2
      ⟨4325, 4357, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_49 :
    m7a_27abab_odBoxOk 2
      ⟨4357, 4389, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_50 :
    m7a_27abab_odBoxOk 2
      ⟨4389, 4421, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_51 :
    m7a_27abab_odBoxOk 2
      ⟨4421, 4453, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_52 :
    m7a_27abab_odBoxOk 2
      ⟨4453, 4485, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_53 :
    m7a_27abab_odBoxOk 2
      ⟨4485, 4517, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_54 :
    m7a_27abab_odBoxOk 2
      ⟨4517, 4549, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_55 :
    m7a_27abab_odBoxOk 2
      ⟨4549, 4581, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_56 :
    m7a_27abab_odBoxOk 2
      ⟨4581, 4613, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_57 :
    m7a_27abab_odBoxOk 2
      ⟨4613, 4645, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_58 :
    m7a_27abab_odBoxOk 2
      ⟨4645, 4677, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_59 :
    m7a_27abab_odBoxOk 2
      ⟨4677, 4709, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_60 :
    m7a_27abab_odBoxOk 2
      ⟨4709, 4741, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_61 :
    m7a_27abab_odBoxOk 2
      ⟨4741, 4773, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_62 :
    m7a_27abab_odBoxOk 2
      ⟨4773, 4805, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_63 :
    m7a_27abab_odBoxOk 2
      ⟨4805, 4837, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od2_g0_64 :
    m7a_27abab_odBoxOk 2
      ⟨4837, 4881, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def m7a_27abab_od2_g0_boxes : List OddFastBox :=
  [⟨3329, 3361, 1024, 45, 12, 1, true⟩, ⟨3361, 3393, 1024, 45, 12, 1, true⟩,
   ⟨3393, 3425, 1024, 45, 13, 1, true⟩, ⟨3425, 3457, 1024, 45, 15, 1, true⟩,
   ⟨3457, 3473, 1024, 45, 13, 1, true⟩, ⟨3473, 3489, 1024, 45, 14, 1, true⟩,
   ⟨3489, 3505, 1024, 45, 15, 1, true⟩, ⟨3505, 3513, 1024, 45, 15, 1, true⟩,
   ⟨3513, 3521, 1024, 45, 15, 1, true⟩, ⟨3521, 3529, 1024, 45, 17, 1, true⟩,
   ⟨3529, 3537, 1024, 45, 17, 4, true⟩, ⟨3537, 3541, 1024, 51, 16, 4, true⟩,
   ⟨3541, 3545, 1024, 51, 16, 4, true⟩, ⟨3545, 3549, 1024, 51, 16, 4, true⟩,
   ⟨3549, 3557, 1024, 45, 17, 4, true⟩, ⟨3557, 3565, 1024, 45, 17, 1, true⟩,
   ⟨3565, 3573, 1024, 45, 15, 1, true⟩, ⟨3573, 3589, 1024, 45, 16, 4, true⟩,
   ⟨3589, 3597, 1024, 45, 14, 1, false⟩, ⟨3597, 3605, 1024, 45, 13, 1, false⟩,
   ⟨3605, 3613, 1024, 45, 13, 1, false⟩, ⟨3613, 3621, 1024, 45, 13, 1, false⟩,
   ⟨3621, 3637, 1024, 45, 15, 1, false⟩, ⟨3637, 3653, 1024, 45, 13, 1, false⟩,
   ⟨3653, 3669, 1024, 45, 13, 1, false⟩, ⟨3669, 3685, 1024, 45, 13, 1, false⟩,
   ⟨3685, 3701, 1024, 45, 12, 1, false⟩, ⟨3701, 3717, 1024, 45, 12, 1, false⟩,
   ⟨3717, 3733, 1024, 45, 12, 1, false⟩, ⟨3733, 3749, 1024, 45, 12, 1, false⟩,
   ⟨3749, 3781, 1024, 45, 14, 1, false⟩, ⟨3781, 3813, 1024, 45, 13, 1, false⟩,
   ⟨3813, 3845, 1024, 45, 12, 1, false⟩, ⟨3845, 3877, 1024, 45, 12, 1, false⟩,
   ⟨3877, 3909, 1024, 45, 12, 1, false⟩, ⟨3909, 3941, 1024, 45, 11, 1, false⟩,
   ⟨3941, 3973, 1024, 45, 11, 1, false⟩, ⟨3973, 4005, 1024, 45, 11, 1, false⟩,
   ⟨4005, 4037, 1024, 45, 11, 1, false⟩, ⟨4037, 4069, 1024, 45, 11, 1, false⟩,
   ⟨4069, 4101, 1024, 45, 11, 1, false⟩, ⟨4101, 4133, 1024, 44, 11, 1, false⟩,
   ⟨4133, 4165, 1024, 44, 11, 1, false⟩, ⟨4165, 4197, 1024, 44, 11, 1, false⟩,
   ⟨4197, 4229, 1024, 44, 11, 1, false⟩, ⟨4229, 4261, 1024, 44, 11, 1, false⟩,
   ⟨4261, 4293, 1024, 44, 11, 1, false⟩, ⟨4293, 4325, 1024, 44, 11, 1, false⟩,
   ⟨4325, 4357, 1024, 44, 11, 1, false⟩, ⟨4357, 4389, 1024, 44, 11, 1, false⟩,
   ⟨4389, 4421, 1024, 44, 11, 1, false⟩, ⟨4421, 4453, 1024, 44, 11, 1, false⟩,
   ⟨4453, 4485, 1024, 44, 11, 1, false⟩, ⟨4485, 4517, 1024, 44, 11, 1, false⟩,
   ⟨4517, 4549, 1024, 44, 11, 1, false⟩, ⟨4549, 4581, 1024, 44, 11, 1, false⟩,
   ⟨4581, 4613, 1024, 44, 11, 1, false⟩, ⟨4613, 4645, 1024, 44, 11, 1, false⟩,
   ⟨4645, 4677, 1024, 44, 11, 1, false⟩, ⟨4677, 4709, 1024, 44, 11, 1, false⟩,
   ⟨4709, 4741, 1024, 44, 11, 1, false⟩, ⟨4741, 4773, 1024, 44, 11, 1, false⟩,
   ⟨4773, 4805, 1024, 44, 11, 1, false⟩, ⟨4805, 4837, 1024, 44, 10, 1, false⟩,
   ⟨4837, 4881, 1024, 44, 11, 1, false⟩]
private theorem m7a_27abab_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_27abab_pPos m7a_27abab_pNeg m7a_27abab_pPosCol m7a_27abab_pNegCol
      4117 4120 9960 9970 8000 2 48 1 4881 1024 3329 1024 m7a_27abab_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od2_g0_64 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_27abab_od2_g0 :
    OnRect 4117 4120 9960 9970 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_27abab_alpha 48 1 2
        3329 1024 4881 1024) :=
  m7a_27abab_gOddSeg 2 3329 1024 (by decide) 4881 1024 (by decide)
    m7a_27abab_od2_g0_boxes rfl m7a_27abab_od2_g0_ok

private theorem m7a_27abab_od3_g0_0 :
    m7a_27abab_odBoxOk 3
      ⟨4293, 4325, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od3_g0_1 :
    m7a_27abab_odBoxOk 3
      ⟨4325, 4357, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od3_g0_2 :
    m7a_27abab_odBoxOk 3
      ⟨4357, 4389, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od3_g0_3 :
    m7a_27abab_odBoxOk 3
      ⟨4389, 4421, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od3_g0_4 :
    m7a_27abab_odBoxOk 3
      ⟨4421, 4453, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od3_g0_5 :
    m7a_27abab_odBoxOk 3
      ⟨4453, 4485, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od3_g0_6 :
    m7a_27abab_odBoxOk 3
      ⟨4485, 4517, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od3_g0_7 :
    m7a_27abab_odBoxOk 3
      ⟨4517, 4549, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od3_g0_8 :
    m7a_27abab_odBoxOk 3
      ⟨4549, 4581, 1024, 44, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od3_g0_9 :
    m7a_27abab_odBoxOk 3
      ⟨4581, 4597, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od3_g0_10 :
    m7a_27abab_odBoxOk 3
      ⟨4597, 4613, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od3_g0_11 :
    m7a_27abab_odBoxOk 3
      ⟨4613, 4629, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od3_g0_12 :
    m7a_27abab_odBoxOk 3
      ⟨4629, 4645, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od3_g0_13 :
    m7a_27abab_odBoxOk 3
      ⟨4645, 4661, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od3_g0_14 :
    m7a_27abab_odBoxOk 3
      ⟨4661, 4677, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od3_g0_15 :
    m7a_27abab_odBoxOk 3
      ⟨4677, 4693, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od3_g0_16 :
    m7a_27abab_odBoxOk 3
      ⟨4693, 4709, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od3_g0_17 :
    m7a_27abab_odBoxOk 3
      ⟨4709, 4725, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od3_g0_18 :
    m7a_27abab_odBoxOk 3
      ⟨4725, 4741, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od3_g0_19 :
    m7a_27abab_odBoxOk 3
      ⟨4741, 4757, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od3_g0_20 :
    m7a_27abab_odBoxOk 3
      ⟨4757, 4773, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od3_g0_21 :
    m7a_27abab_odBoxOk 3
      ⟨4773, 4789, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od3_g0_22 :
    m7a_27abab_odBoxOk 3
      ⟨4789, 4805, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od3_g0_23 :
    m7a_27abab_odBoxOk 3
      ⟨4805, 4837, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od3_g0_24 :
    m7a_27abab_odBoxOk 3
      ⟨4837, 4869, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od3_g0_25 :
    m7a_27abab_odBoxOk 3
      ⟨4869, 4901, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od3_g0_26 :
    m7a_27abab_odBoxOk 3
      ⟨4901, 4933, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od3_g0_27 :
    m7a_27abab_odBoxOk 3
      ⟨4933, 4965, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od3_g0_28 :
    m7a_27abab_odBoxOk 3
      ⟨4965, 4997, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od3_g0_29 :
    m7a_27abab_odBoxOk 3
      ⟨4997, 5029, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abab_od3_g0_30 :
    m7a_27abab_odBoxOk 3
      ⟨5029, 5077, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m7a_27abab_od3_g0_boxes : List OddFastBox :=
  [⟨4293, 4325, 1024, 44, 12, 1, true⟩, ⟨4325, 4357, 1024, 44, 12, 1, true⟩,
   ⟨4357, 4389, 1024, 44, 12, 1, true⟩, ⟨4389, 4421, 1024, 44, 12, 1, true⟩,
   ⟨4421, 4453, 1024, 44, 13, 1, true⟩, ⟨4453, 4485, 1024, 44, 13, 1, true⟩,
   ⟨4485, 4517, 1024, 44, 14, 1, true⟩, ⟨4517, 4549, 1024, 44, 14, 1, true⟩,
   ⟨4549, 4581, 1024, 44, 17, 1, true⟩, ⟨4581, 4597, 1024, 44, 13, 1, true⟩,
   ⟨4597, 4613, 1024, 44, 13, 1, true⟩, ⟨4613, 4629, 1024, 44, 14, 1, false⟩,
   ⟨4629, 4645, 1024, 44, 13, 1, false⟩, ⟨4645, 4661, 1024, 44, 13, 1, false⟩,
   ⟨4661, 4677, 1024, 44, 13, 1, false⟩, ⟨4677, 4693, 1024, 44, 13, 1, false⟩,
   ⟨4693, 4709, 1024, 44, 13, 1, false⟩, ⟨4709, 4725, 1024, 44, 12, 1, false⟩,
   ⟨4725, 4741, 1024, 44, 12, 1, false⟩, ⟨4741, 4757, 1024, 44, 12, 1, false⟩,
   ⟨4757, 4773, 1024, 44, 12, 1, false⟩, ⟨4773, 4789, 1024, 44, 12, 1, false⟩,
   ⟨4789, 4805, 1024, 44, 12, 1, false⟩, ⟨4805, 4837, 1024, 44, 14, 1, false⟩,
   ⟨4837, 4869, 1024, 44, 13, 1, false⟩, ⟨4869, 4901, 1024, 44, 12, 1, false⟩,
   ⟨4901, 4933, 1024, 44, 12, 1, false⟩, ⟨4933, 4965, 1024, 44, 11, 1, false⟩,
   ⟨4965, 4997, 1024, 44, 11, 1, false⟩, ⟨4997, 5029, 1024, 44, 11, 1, false⟩,
   ⟨5029, 5077, 1024, 44, 12, 1, false⟩]
private theorem m7a_27abab_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_27abab_pPos m7a_27abab_pNeg m7a_27abab_pPosCol m7a_27abab_pNegCol
      4117 4120 9960 9970 8000 3 48 1 5077 1024 4293 1024 m7a_27abab_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_27abab_od3_g0_30 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_27abab_od3_g0 :
    OnRect 4117 4120 9960 9970 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_27abab_alpha 48 1 3
        4293 1024 5077 1024) :=
  m7a_27abab_gOddSeg 3 4293 1024 (by decide) 5077 1024 (by decide)
    m7a_27abab_od3_g0_boxes rfl m7a_27abab_od3_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
