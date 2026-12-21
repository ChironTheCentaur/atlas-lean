/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B23bCore

/-!
# Tile-level gap boxes for `m8b_23b` (windows the parent `pcp058` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m8b_23b_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m8b_23b_m11 m8b_23b_m12 m8b_23b_m22
      m8b_23b_m11Col m8b_23b_m12Col m8b_23b_m22Col
      m8b_23b_hsI m8b_23b_hσI m8b_23b_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1032 1034 2635 2640 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8b_23b_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m8b_23b_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m8b_23b_m11 m8b_23b_m12 m8b_23b_m22
    m8b_23b_m11Col m8b_23b_m12Col m8b_23b_m22Col
    (by decide) (by decide) (by decide) m8b_23b_mat_ok
    m8b_23b_m11Col_ok m8b_23b_m12Col_ok m8b_23b_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m8b_23b_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m8b_23b_pPos m8b_23b_pNeg
      m8b_23b_pPosCol m8b_23b_pNegCol
      1032 1034 2635 2640 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1032 1034 2635 2640 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_23b_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m8b_23b_δ0I.Mem s35_scale
      (((2635 + 2640 - (1032 + 1034) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m8b_23b_hδI.Mem s35_scale
      (((2640 - 2635 + (1034 - 1032) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m8b_23b_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m8b_23b_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m8b_23b_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m8b_23b_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m8b_23b_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m8b_23b_psi_ok
    m8b_23b_pPosCol_ok m8b_23b_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m8b_23b_od0_g0_0 :
    m8b_23b_odBoxOk 0
      ⟨192, 195, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private def m8b_23b_od0_g0_boxes : List OddFastBox :=
  [⟨192, 195, 64, 45, 11, 1, false⟩]
private theorem m8b_23b_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_23b_pPos m8b_23b_pNeg m8b_23b_pPosCol m8b_23b_pNegCol
      1032 1034 2635 2640 2000 0 48 1 195 64 192 64 m8b_23b_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_23b_od0_g0 :
    OnRect 1032 1034 2635 2640 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_23b_alpha 48 1 0
        192 64 195 64) :=
  m8b_23b_gOddSeg 0 192 64 (by decide) 195 64 (by decide)
    m8b_23b_od0_g0_boxes rfl m8b_23b_od0_g0_ok

private theorem m8b_23b_od1_g0_0 :
    m8b_23b_odBoxOk 1
      ⟨128, 129, 64, 46, 11, 1, true⟩ = true := by
  decide +kernel
private def m8b_23b_od1_g0_boxes : List OddFastBox :=
  [⟨128, 129, 64, 46, 11, 1, true⟩]
private theorem m8b_23b_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_23b_pPos m8b_23b_pNeg m8b_23b_pPosCol m8b_23b_pNegCol
      1032 1034 2635 2640 2000 1 48 1 129 64 128 64 m8b_23b_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od1_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_23b_od1_g0 :
    OnRect 1032 1034 2635 2640 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_23b_alpha 48 1 1
        128 64 129 64) :=
  m8b_23b_gOddSeg 1 128 64 (by decide) 129 64 (by decide)
    m8b_23b_od1_g0_boxes rfl m8b_23b_od1_g0_ok

private theorem m8b_23b_od2_g0_0 :
    m8b_23b_odBoxOk 2
      ⟨3301, 3365, 1024, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_1 :
    m8b_23b_odBoxOk 2
      ⟨3365, 3429, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_2 :
    m8b_23b_odBoxOk 2
      ⟨3429, 3493, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_3 :
    m8b_23b_odBoxOk 2
      ⟨3493, 3557, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_4 :
    m8b_23b_odBoxOk 2
      ⟨3557, 3621, 1024, 45, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_5 :
    m8b_23b_odBoxOk 2
      ⟨3621, 3653, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_6 :
    m8b_23b_odBoxOk 2
      ⟨3653, 3685, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_7 :
    m8b_23b_odBoxOk 2
      ⟨3685, 3717, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_8 :
    m8b_23b_odBoxOk 2
      ⟨3717, 3749, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_9 :
    m8b_23b_odBoxOk 2
      ⟨3749, 3781, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_10 :
    m8b_23b_odBoxOk 2
      ⟨3781, 3813, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_11 :
    m8b_23b_odBoxOk 2
      ⟨3813, 3845, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_12 :
    m8b_23b_odBoxOk 2
      ⟨3845, 3877, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_13 :
    m8b_23b_odBoxOk 2
      ⟨3877, 3909, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_14 :
    m8b_23b_odBoxOk 2
      ⟨3909, 3941, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_15 :
    m8b_23b_odBoxOk 2
      ⟨3941, 3973, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_16 :
    m8b_23b_odBoxOk 2
      ⟨3973, 4005, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_17 :
    m8b_23b_odBoxOk 2
      ⟨4005, 4037, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_18 :
    m8b_23b_odBoxOk 2
      ⟨4037, 4069, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_19 :
    m8b_23b_odBoxOk 2
      ⟨4069, 4101, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_20 :
    m8b_23b_odBoxOk 2
      ⟨4101, 4133, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_21 :
    m8b_23b_odBoxOk 2
      ⟨4133, 4165, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_22 :
    m8b_23b_odBoxOk 2
      ⟨4165, 4197, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_23 :
    m8b_23b_odBoxOk 2
      ⟨4197, 4229, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_24 :
    m8b_23b_odBoxOk 2
      ⟨4229, 4261, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_25 :
    m8b_23b_odBoxOk 2
      ⟨4261, 4293, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_26 :
    m8b_23b_odBoxOk 2
      ⟨4293, 4325, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_27 :
    m8b_23b_odBoxOk 2
      ⟨4325, 4357, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_28 :
    m8b_23b_odBoxOk 2
      ⟨4357, 4389, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_29 :
    m8b_23b_odBoxOk 2
      ⟨4389, 4421, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_30 :
    m8b_23b_odBoxOk 2
      ⟨4421, 4453, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_31 :
    m8b_23b_odBoxOk 2
      ⟨4453, 4485, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_32 :
    m8b_23b_odBoxOk 2
      ⟨4485, 4517, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_33 :
    m8b_23b_odBoxOk 2
      ⟨4517, 4549, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_34 :
    m8b_23b_odBoxOk 2
      ⟨4549, 4581, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_35 :
    m8b_23b_odBoxOk 2
      ⟨4581, 4613, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_36 :
    m8b_23b_odBoxOk 2
      ⟨4613, 4645, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_37 :
    m8b_23b_odBoxOk 2
      ⟨4645, 4677, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_38 :
    m8b_23b_odBoxOk 2
      ⟨4677, 4709, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_39 :
    m8b_23b_odBoxOk 2
      ⟨4709, 4741, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_40 :
    m8b_23b_odBoxOk 2
      ⟨4741, 4773, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_41 :
    m8b_23b_odBoxOk 2
      ⟨4773, 4805, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_42 :
    m8b_23b_odBoxOk 2
      ⟨4805, 4837, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_43 :
    m8b_23b_odBoxOk 2
      ⟨4837, 4869, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_44 :
    m8b_23b_odBoxOk 2
      ⟨4869, 4901, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_45 :
    m8b_23b_odBoxOk 2
      ⟨4901, 4933, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_46 :
    m8b_23b_odBoxOk 2
      ⟨4933, 4965, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_47 :
    m8b_23b_odBoxOk 2
      ⟨4965, 4997, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_48 :
    m8b_23b_odBoxOk 2
      ⟨4997, 5029, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_49 :
    m8b_23b_odBoxOk 2
      ⟨5029, 5061, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_50 :
    m8b_23b_odBoxOk 2
      ⟨5061, 5093, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_51 :
    m8b_23b_odBoxOk 2
      ⟨5093, 5125, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_52 :
    m8b_23b_odBoxOk 2
      ⟨5125, 5157, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_53 :
    m8b_23b_odBoxOk 2
      ⟨5157, 5189, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_54 :
    m8b_23b_odBoxOk 2
      ⟨5189, 5221, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_55 :
    m8b_23b_odBoxOk 2
      ⟨5221, 5253, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_56 :
    m8b_23b_odBoxOk 2
      ⟨5253, 5285, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_57 :
    m8b_23b_odBoxOk 2
      ⟨5285, 5317, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_58 :
    m8b_23b_odBoxOk 2
      ⟨5317, 5349, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_59 :
    m8b_23b_odBoxOk 2
      ⟨5349, 5381, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_60 :
    m8b_23b_odBoxOk 2
      ⟨5381, 5413, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_61 :
    m8b_23b_odBoxOk 2
      ⟨5413, 5445, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_62 :
    m8b_23b_odBoxOk 2
      ⟨5445, 5477, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_63 :
    m8b_23b_odBoxOk 2
      ⟨5477, 5541, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_64 :
    m8b_23b_odBoxOk 2
      ⟨5541, 5605, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od2_g0_65 :
    m8b_23b_odBoxOk 2
      ⟨5605, 5669, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private def m8b_23b_od2_g0_boxes : List OddFastBox :=
  [⟨3301, 3365, 1024, 45, 11, 1, true⟩, ⟨3365, 3429, 1024, 45, 12, 1, true⟩,
   ⟨3429, 3493, 1024, 45, 13, 1, true⟩, ⟨3493, 3557, 1024, 45, 13, 1, true⟩,
   ⟨3557, 3621, 1024, 45, 14, 4, true⟩, ⟨3621, 3653, 1024, 45, 12, 1, false⟩,
   ⟨3653, 3685, 1024, 45, 12, 1, false⟩, ⟨3685, 3717, 1024, 45, 12, 1, false⟩,
   ⟨3717, 3749, 1024, 45, 12, 1, false⟩, ⟨3749, 3781, 1024, 45, 12, 1, false⟩,
   ⟨3781, 3813, 1024, 45, 12, 1, false⟩, ⟨3813, 3845, 1024, 45, 11, 1, false⟩,
   ⟨3845, 3877, 1024, 45, 11, 1, false⟩, ⟨3877, 3909, 1024, 45, 11, 1, false⟩,
   ⟨3909, 3941, 1024, 45, 11, 1, false⟩, ⟨3941, 3973, 1024, 45, 11, 1, false⟩,
   ⟨3973, 4005, 1024, 45, 11, 1, false⟩, ⟨4005, 4037, 1024, 45, 11, 1, false⟩,
   ⟨4037, 4069, 1024, 45, 11, 1, false⟩, ⟨4069, 4101, 1024, 45, 11, 1, false⟩,
   ⟨4101, 4133, 1024, 44, 11, 1, false⟩, ⟨4133, 4165, 1024, 44, 11, 1, false⟩,
   ⟨4165, 4197, 1024, 44, 11, 1, false⟩, ⟨4197, 4229, 1024, 44, 11, 1, false⟩,
   ⟨4229, 4261, 1024, 44, 11, 1, false⟩, ⟨4261, 4293, 1024, 44, 11, 1, false⟩,
   ⟨4293, 4325, 1024, 44, 11, 1, false⟩, ⟨4325, 4357, 1024, 44, 11, 1, false⟩,
   ⟨4357, 4389, 1024, 44, 11, 1, false⟩, ⟨4389, 4421, 1024, 44, 11, 1, false⟩,
   ⟨4421, 4453, 1024, 44, 11, 1, false⟩, ⟨4453, 4485, 1024, 44, 11, 1, false⟩,
   ⟨4485, 4517, 1024, 44, 11, 1, false⟩, ⟨4517, 4549, 1024, 44, 11, 1, false⟩,
   ⟨4549, 4581, 1024, 44, 11, 1, false⟩, ⟨4581, 4613, 1024, 44, 11, 1, false⟩,
   ⟨4613, 4645, 1024, 44, 11, 1, false⟩, ⟨4645, 4677, 1024, 44, 11, 1, false⟩,
   ⟨4677, 4709, 1024, 44, 11, 1, false⟩, ⟨4709, 4741, 1024, 44, 11, 1, false⟩,
   ⟨4741, 4773, 1024, 44, 11, 1, false⟩, ⟨4773, 4805, 1024, 44, 11, 1, false⟩,
   ⟨4805, 4837, 1024, 44, 11, 1, false⟩, ⟨4837, 4869, 1024, 44, 11, 1, false⟩,
   ⟨4869, 4901, 1024, 44, 11, 1, false⟩, ⟨4901, 4933, 1024, 44, 11, 1, false⟩,
   ⟨4933, 4965, 1024, 44, 11, 1, false⟩, ⟨4965, 4997, 1024, 44, 11, 1, false⟩,
   ⟨4997, 5029, 1024, 44, 11, 1, false⟩, ⟨5029, 5061, 1024, 44, 11, 1, false⟩,
   ⟨5061, 5093, 1024, 44, 11, 1, false⟩, ⟨5093, 5125, 1024, 44, 11, 1, false⟩,
   ⟨5125, 5157, 1024, 43, 11, 1, false⟩, ⟨5157, 5189, 1024, 43, 10, 1, false⟩,
   ⟨5189, 5221, 1024, 43, 10, 1, false⟩, ⟨5221, 5253, 1024, 43, 10, 1, false⟩,
   ⟨5253, 5285, 1024, 43, 10, 1, false⟩, ⟨5285, 5317, 1024, 43, 10, 1, false⟩,
   ⟨5317, 5349, 1024, 43, 10, 1, false⟩, ⟨5349, 5381, 1024, 43, 10, 1, false⟩,
   ⟨5381, 5413, 1024, 43, 9, 1, false⟩, ⟨5413, 5445, 1024, 43, 9, 1, false⟩,
   ⟨5445, 5477, 1024, 43, 9, 1, false⟩, ⟨5477, 5541, 1024, 43, 13, 1, false⟩,
   ⟨5541, 5605, 1024, 43, 12, 1, false⟩, ⟨5605, 5669, 1024, 43, 11, 1, false⟩]
private theorem m8b_23b_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_23b_pPos m8b_23b_pNeg m8b_23b_pPosCol m8b_23b_pNegCol
      1032 1034 2635 2640 2000 2 48 1 5669 1024 3301 1024 m8b_23b_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od2_g0_65 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_23b_od2_g0 :
    OnRect 1032 1034 2635 2640 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_23b_alpha 48 1 2
        3301 1024 5669 1024) :=
  m8b_23b_gOddSeg 2 3301 1024 (by decide) 5669 1024 (by decide)
    m8b_23b_od2_g0_boxes rfl m8b_23b_od2_g0_ok

private theorem m8b_23b_od3_g0_0 :
    m8b_23b_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_1 :
    m8b_23b_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_2 :
    m8b_23b_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_3 :
    m8b_23b_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_4 :
    m8b_23b_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_5 :
    m8b_23b_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_6 :
    m8b_23b_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_7 :
    m8b_23b_odBoxOk 3
      ⟨135, 136, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_8 :
    m8b_23b_odBoxOk 3
      ⟨136, 137, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_9 :
    m8b_23b_odBoxOk 3
      ⟨137, 138, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_10 :
    m8b_23b_odBoxOk 3
      ⟨276, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_11 :
    m8b_23b_odBoxOk 3
      ⟨277, 278, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_12 :
    m8b_23b_odBoxOk 3
      ⟨278, 279, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_13 :
    m8b_23b_odBoxOk 3
      ⟨279, 280, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_14 :
    m8b_23b_odBoxOk 3
      ⟨280, 281, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_15 :
    m8b_23b_odBoxOk 3
      ⟨281, 282, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_16 :
    m8b_23b_odBoxOk 3
      ⟨282, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_17 :
    m8b_23b_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_18 :
    m8b_23b_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_19 :
    m8b_23b_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_20 :
    m8b_23b_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_21 :
    m8b_23b_odBoxOk 3
      ⟨287, 288, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_22 :
    m8b_23b_odBoxOk 3
      ⟨288, 289, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_23 :
    m8b_23b_odBoxOk 3
      ⟨289, 290, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_24 :
    m8b_23b_odBoxOk 3
      ⟨290, 291, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_25 :
    m8b_23b_odBoxOk 3
      ⟨291, 292, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_26 :
    m8b_23b_odBoxOk 3
      ⟨292, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_27 :
    m8b_23b_odBoxOk 3
      ⟨293, 294, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_28 :
    m8b_23b_odBoxOk 3
      ⟨294, 295, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_29 :
    m8b_23b_odBoxOk 3
      ⟨295, 296, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_30 :
    m8b_23b_odBoxOk 3
      ⟨296, 297, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_31 :
    m8b_23b_odBoxOk 3
      ⟨297, 298, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_32 :
    m8b_23b_odBoxOk 3
      ⟨298, 299, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_33 :
    m8b_23b_odBoxOk 3
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_34 :
    m8b_23b_odBoxOk 3
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_35 :
    m8b_23b_odBoxOk 3
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_36 :
    m8b_23b_odBoxOk 3
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_37 :
    m8b_23b_odBoxOk 3
      ⟨303, 304, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_38 :
    m8b_23b_odBoxOk 3
      ⟨304, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_39 :
    m8b_23b_odBoxOk 3
      ⟨305, 306, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_40 :
    m8b_23b_odBoxOk 3
      ⟨306, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_41 :
    m8b_23b_odBoxOk 3
      ⟨307, 308, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_42 :
    m8b_23b_odBoxOk 3
      ⟨154, 155, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_43 :
    m8b_23b_odBoxOk 3
      ⟨155, 156, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_44 :
    m8b_23b_odBoxOk 3
      ⟨156, 157, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_45 :
    m8b_23b_odBoxOk 3
      ⟨157, 158, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_46 :
    m8b_23b_odBoxOk 3
      ⟨158, 159, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_47 :
    m8b_23b_odBoxOk 3
      ⟨159, 160, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_48 :
    m8b_23b_odBoxOk 3
      ⟨160, 161, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_49 :
    m8b_23b_odBoxOk 3
      ⟨161, 162, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_50 :
    m8b_23b_odBoxOk 3
      ⟨162, 163, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_51 :
    m8b_23b_odBoxOk 3
      ⟨163, 164, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_52 :
    m8b_23b_odBoxOk 3
      ⟨164, 165, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_53 :
    m8b_23b_odBoxOk 3
      ⟨165, 166, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_54 :
    m8b_23b_odBoxOk 3
      ⟨166, 167, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_55 :
    m8b_23b_odBoxOk 3
      ⟨167, 168, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_56 :
    m8b_23b_odBoxOk 3
      ⟨168, 169, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_57 :
    m8b_23b_odBoxOk 3
      ⟨169, 170, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_58 :
    m8b_23b_odBoxOk 3
      ⟨170, 171, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_59 :
    m8b_23b_odBoxOk 3
      ⟨171, 172, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_60 :
    m8b_23b_odBoxOk 3
      ⟨172, 173, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_61 :
    m8b_23b_odBoxOk 3
      ⟨173, 174, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_62 :
    m8b_23b_odBoxOk 3
      ⟨87, 88, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_63 :
    m8b_23b_odBoxOk 3
      ⟨88, 89, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_64 :
    m8b_23b_odBoxOk 3
      ⟨89, 90, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_65 :
    m8b_23b_odBoxOk 3
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_66 :
    m8b_23b_odBoxOk 3
      ⟨728, 735, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od3_g0_67 :
    m8b_23b_odBoxOk 3
      ⟨735, 742, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private def m8b_23b_od3_g0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 12, 1, true⟩, ⟨129, 130, 32, 44, 12, 1, true⟩,
   ⟨130, 131, 32, 44, 12, 1, true⟩, ⟨131, 132, 32, 44, 12, 1, true⟩,
   ⟨132, 133, 32, 44, 13, 1, true⟩, ⟨133, 134, 32, 44, 13, 1, true⟩,
   ⟨134, 135, 32, 44, 13, 1, true⟩, ⟨135, 136, 32, 44, 14, 1, true⟩,
   ⟨136, 137, 32, 44, 14, 1, true⟩, ⟨137, 138, 32, 44, 14, 4, true⟩,
   ⟨276, 277, 64, 44, 13, 1, true⟩, ⟨277, 278, 64, 44, 13, 1, true⟩,
   ⟨278, 279, 64, 44, 13, 1, true⟩, ⟨279, 280, 64, 44, 13, 1, true⟩,
   ⟨280, 281, 64, 44, 13, 1, true⟩, ⟨281, 282, 64, 44, 13, 1, true⟩,
   ⟨282, 283, 64, 44, 13, 1, true⟩, ⟨283, 284, 64, 44, 13, 1, true⟩,
   ⟨284, 285, 64, 44, 13, 1, true⟩, ⟨285, 286, 64, 44, 13, 1, true⟩,
   ⟨286, 287, 64, 44, 13, 1, true⟩, ⟨287, 288, 64, 44, 13, 1, true⟩,
   ⟨288, 289, 64, 44, 14, 1, false⟩, ⟨289, 290, 64, 44, 14, 1, false⟩,
   ⟨290, 291, 64, 44, 14, 1, false⟩, ⟨291, 292, 64, 44, 14, 1, false⟩,
   ⟨292, 293, 64, 44, 13, 1, false⟩, ⟨293, 294, 64, 44, 13, 1, false⟩,
   ⟨294, 295, 64, 44, 13, 1, false⟩, ⟨295, 296, 64, 44, 13, 1, false⟩,
   ⟨296, 297, 64, 44, 13, 1, false⟩, ⟨297, 298, 64, 44, 13, 1, false⟩,
   ⟨298, 299, 64, 44, 13, 1, false⟩, ⟨299, 300, 64, 44, 12, 1, false⟩,
   ⟨300, 301, 64, 44, 12, 1, false⟩, ⟨301, 302, 64, 44, 12, 1, false⟩,
   ⟨302, 303, 64, 44, 12, 1, false⟩, ⟨303, 304, 64, 44, 12, 1, false⟩,
   ⟨304, 305, 64, 44, 12, 1, false⟩, ⟨305, 306, 64, 44, 12, 1, false⟩,
   ⟨306, 307, 64, 44, 12, 1, false⟩, ⟨307, 308, 64, 44, 12, 1, false⟩,
   ⟨154, 155, 32, 44, 14, 1, false⟩, ⟨155, 156, 32, 44, 14, 1, false⟩,
   ⟨156, 157, 32, 44, 13, 1, false⟩, ⟨157, 158, 32, 44, 13, 1, false⟩,
   ⟨158, 159, 32, 44, 12, 1, false⟩, ⟨159, 160, 32, 44, 12, 1, false⟩,
   ⟨160, 161, 32, 43, 12, 1, false⟩, ⟨161, 162, 32, 43, 12, 1, false⟩,
   ⟨162, 163, 32, 43, 12, 1, false⟩, ⟨163, 164, 32, 43, 12, 1, false⟩,
   ⟨164, 165, 32, 43, 11, 1, false⟩, ⟨165, 166, 32, 43, 11, 1, false⟩,
   ⟨166, 167, 32, 43, 11, 1, false⟩, ⟨167, 168, 32, 43, 11, 1, false⟩,
   ⟨168, 169, 32, 43, 11, 1, false⟩, ⟨169, 170, 32, 43, 11, 1, false⟩,
   ⟨170, 171, 32, 43, 10, 1, false⟩, ⟨171, 172, 32, 43, 10, 1, false⟩,
   ⟨172, 173, 32, 43, 10, 1, false⟩, ⟨173, 174, 32, 43, 10, 1, false⟩,
   ⟨87, 88, 16, 43, 13, 1, false⟩, ⟨88, 89, 16, 43, 12, 1, false⟩, ⟨89, 90, 16, 43, 11, 1, false⟩,
   ⟨90, 91, 16, 43, 11, 1, false⟩, ⟨728, 735, 128, 43, 10, 1, false⟩,
   ⟨735, 742, 128, 43, 10, 1, false⟩]
private theorem m8b_23b_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_23b_pPos m8b_23b_pNeg m8b_23b_pPosCol m8b_23b_pNegCol
      1032 1034 2635 2640 2000 3 48 1 742 128 128 32 m8b_23b_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od3_g0_67 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_23b_od3_g0 :
    OnRect 1032 1034 2635 2640 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_23b_alpha 48 1 3
        128 32 742 128) :=
  m8b_23b_gOddSeg 3 128 32 (by decide) 742 128 (by decide)
    m8b_23b_od3_g0_boxes rfl m8b_23b_od3_g0_ok

private theorem m8b_23b_od4_g0_0 :
    m8b_23b_odBoxOk 4
      ⟨5876, 5919, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od4_g0_1 :
    m8b_23b_odBoxOk 4
      ⟨5919, 5962, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od4_g0_2 :
    m8b_23b_odBoxOk 4
      ⟨5962, 6005, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od4_g0_3 :
    m8b_23b_odBoxOk 4
      ⟨12010, 12053, 2048, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od4_g0_4 :
    m8b_23b_odBoxOk 4
      ⟨12053, 12096, 2048, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od4_g0_5 :
    m8b_23b_odBoxOk 4
      ⟨12096, 12139, 2048, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od4_g0_6 :
    m8b_23b_odBoxOk 4
      ⟨12139, 12182, 2048, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od4_g0_7 :
    m8b_23b_odBoxOk 4
      ⟨12182, 12225, 2048, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od4_g0_8 :
    m8b_23b_odBoxOk 4
      ⟨12225, 12268, 2048, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od4_g0_9 :
    m8b_23b_odBoxOk 4
      ⟨12268, 12311, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od4_g0_10 :
    m8b_23b_odBoxOk 4
      ⟨12311, 12354, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od4_g0_11 :
    m8b_23b_odBoxOk 4
      ⟨24708, 24751, 4096, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od4_g0_12 :
    m8b_23b_odBoxOk 4
      ⟨24751, 24794, 4096, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od4_g0_13 :
    m8b_23b_odBoxOk 4
      ⟨24794, 24837, 4096, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od4_g0_14 :
    m8b_23b_odBoxOk 4
      ⟨24837, 24880, 4096, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od4_g0_15 :
    m8b_23b_odBoxOk 4
      ⟨24880, 24923, 4096, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od4_g0_16 :
    m8b_23b_odBoxOk 4
      ⟨24923, 24966, 4096, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od4_g0_17 :
    m8b_23b_odBoxOk 4
      ⟨24966, 25009, 4096, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od4_g0_18 :
    m8b_23b_odBoxOk 4
      ⟨25009, 25052, 4096, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od4_g0_19 :
    m8b_23b_odBoxOk 4
      ⟨25052, 25095, 4096, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od4_g0_20 :
    m8b_23b_odBoxOk 4
      ⟨25095, 25181, 4096, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od4_g0_21 :
    m8b_23b_odBoxOk 4
      ⟨25181, 25267, 4096, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od4_g0_22 :
    m8b_23b_odBoxOk 4
      ⟨25267, 25353, 4096, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od4_g0_23 :
    m8b_23b_odBoxOk 4
      ⟨25353, 25439, 4096, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od4_g0_24 :
    m8b_23b_odBoxOk 4
      ⟨25439, 25525, 4096, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od4_g0_25 :
    m8b_23b_odBoxOk 4
      ⟨25525, 25611, 4096, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od4_g0_26 :
    m8b_23b_odBoxOk 4
      ⟨25611, 25697, 4096, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od4_g0_27 :
    m8b_23b_odBoxOk 4
      ⟨25697, 25783, 4096, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od4_g0_28 :
    m8b_23b_odBoxOk 4
      ⟨25783, 25869, 4096, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od4_g0_29 :
    m8b_23b_odBoxOk 4
      ⟨25869, 26041, 4096, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od4_g0_30 :
    m8b_23b_odBoxOk 4
      ⟨52082, 52297, 8192, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od4_g0_31 :
    m8b_23b_odBoxOk 4
      ⟨52297, 52512, 8192, 42, 9, 1, false⟩ = true := by
  decide +kernel
private def m8b_23b_od4_g0_boxes : List OddFastBox :=
  [⟨5876, 5919, 1024, 43, 11, 1, false⟩, ⟨5919, 5962, 1024, 43, 11, 1, false⟩,
   ⟨5962, 6005, 1024, 43, 12, 1, false⟩, ⟨12010, 12053, 2048, 43, 10, 1, false⟩,
   ⟨12053, 12096, 2048, 43, 10, 1, false⟩, ⟨12096, 12139, 2048, 43, 11, 1, false⟩,
   ⟨12139, 12182, 2048, 43, 11, 1, false⟩, ⟨12182, 12225, 2048, 43, 11, 1, false⟩,
   ⟨12225, 12268, 2048, 43, 11, 1, false⟩, ⟨12268, 12311, 2048, 43, 12, 1, false⟩,
   ⟨12311, 12354, 2048, 42, 13, 1, false⟩, ⟨24708, 24751, 4096, 42, 11, 1, false⟩,
   ⟨24751, 24794, 4096, 42, 11, 1, false⟩, ⟨24794, 24837, 4096, 42, 11, 1, false⟩,
   ⟨24837, 24880, 4096, 42, 11, 1, false⟩, ⟨24880, 24923, 4096, 42, 11, 1, false⟩,
   ⟨24923, 24966, 4096, 42, 11, 1, false⟩, ⟨24966, 25009, 4096, 42, 11, 1, false⟩,
   ⟨25009, 25052, 4096, 42, 11, 1, false⟩, ⟨25052, 25095, 4096, 42, 11, 1, false⟩,
   ⟨25095, 25181, 4096, 42, 13, 1, false⟩, ⟨25181, 25267, 4096, 42, 12, 1, false⟩,
   ⟨25267, 25353, 4096, 42, 11, 1, false⟩, ⟨25353, 25439, 4096, 42, 11, 1, false⟩,
   ⟨25439, 25525, 4096, 42, 11, 1, false⟩, ⟨25525, 25611, 4096, 42, 11, 1, false⟩,
   ⟨25611, 25697, 4096, 42, 10, 1, false⟩, ⟨25697, 25783, 4096, 42, 10, 1, false⟩,
   ⟨25783, 25869, 4096, 42, 9, 1, false⟩, ⟨25869, 26041, 4096, 42, 12, 1, false⟩,
   ⟨52082, 52297, 8192, 42, 9, 1, false⟩, ⟨52297, 52512, 8192, 42, 9, 1, false⟩]
private theorem m8b_23b_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_23b_pPos m8b_23b_pNeg m8b_23b_pPosCol m8b_23b_pNegCol
      1032 1034 2635 2640 2000 4 48 1 52512 8192 5876 1024 m8b_23b_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od4_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od4_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od4_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od4_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od4_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od4_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od4_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od4_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od4_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od4_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od4_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od4_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od4_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od4_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od4_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od4_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od4_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od4_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od4_g0_31 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_23b_od4_g0 :
    OnRect 1032 1034 2635 2640 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_23b_alpha 48 1 4
        5876 1024 52512 8192) :=
  m8b_23b_gOddSeg 4 5876 1024 (by decide) 52512 8192 (by decide)
    m8b_23b_od4_g0_boxes rfl m8b_23b_od4_g0_ok

private theorem m8b_23b_od5_g0_0 :
    m8b_23b_odBoxOk 5
      ⟨6413, 6445, 1024, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23b_od5_g0_1 :
    m8b_23b_odBoxOk 5
      ⟨6445, 6477, 1024, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23b_od5_g0_2 :
    m8b_23b_odBoxOk 5
      ⟨6477, 6509, 1024, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23b_od5_g0_3 :
    m8b_23b_odBoxOk 5
      ⟨6509, 6541, 1024, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23b_od5_g0_4 :
    m8b_23b_odBoxOk 5
      ⟨6541, 6573, 1024, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23b_od5_g0_5 :
    m8b_23b_odBoxOk 5
      ⟨6573, 6605, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23b_od5_g0_6 :
    m8b_23b_odBoxOk 5
      ⟨6605, 6637, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23b_od5_g0_7 :
    m8b_23b_odBoxOk 5
      ⟨6637, 6669, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23b_od5_g0_8 :
    m8b_23b_odBoxOk 5
      ⟨6669, 6701, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od5_g0_9 :
    m8b_23b_odBoxOk 5
      ⟨6701, 6733, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od5_g0_10 :
    m8b_23b_odBoxOk 5
      ⟨6733, 6765, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od5_g0_11 :
    m8b_23b_odBoxOk 5
      ⟨6765, 6797, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od5_g0_12 :
    m8b_23b_odBoxOk 5
      ⟨6797, 6829, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od5_g0_13 :
    m8b_23b_odBoxOk 5
      ⟨6829, 6861, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od5_g0_14 :
    m8b_23b_odBoxOk 5
      ⟨6861, 6893, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od5_g0_15 :
    m8b_23b_odBoxOk 5
      ⟨6893, 6925, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od5_g0_16 :
    m8b_23b_odBoxOk 5
      ⟨6925, 6957, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od5_g0_17 :
    m8b_23b_odBoxOk 5
      ⟨6957, 6989, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od5_g0_18 :
    m8b_23b_odBoxOk 5
      ⟨6989, 7021, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od5_g0_19 :
    m8b_23b_odBoxOk 5
      ⟨7021, 7053, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od5_g0_20 :
    m8b_23b_odBoxOk 5
      ⟨7053, 7085, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od5_g0_21 :
    m8b_23b_odBoxOk 5
      ⟨7085, 7117, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od5_g0_22 :
    m8b_23b_odBoxOk 5
      ⟨7117, 7149, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od5_g0_23 :
    m8b_23b_odBoxOk 5
      ⟨7149, 7181, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od5_g0_24 :
    m8b_23b_odBoxOk 5
      ⟨7181, 7213, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od5_g0_25 :
    m8b_23b_odBoxOk 5
      ⟨7213, 7245, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od5_g0_26 :
    m8b_23b_odBoxOk 5
      ⟨7245, 7277, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od5_g0_27 :
    m8b_23b_odBoxOk 5
      ⟨7277, 7309, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od5_g0_28 :
    m8b_23b_odBoxOk 5
      ⟨7309, 7341, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od5_g0_29 :
    m8b_23b_odBoxOk 5
      ⟨7341, 7373, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od5_g0_30 :
    m8b_23b_odBoxOk 5
      ⟨7373, 7405, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od5_g0_31 :
    m8b_23b_odBoxOk 5
      ⟨7405, 7437, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od5_g0_32 :
    m8b_23b_odBoxOk 5
      ⟨7437, 7469, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od5_g0_33 :
    m8b_23b_odBoxOk 5
      ⟨7469, 7501, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od5_g0_34 :
    m8b_23b_odBoxOk 5
      ⟨7501, 7533, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od5_g0_35 :
    m8b_23b_odBoxOk 5
      ⟨7533, 7565, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od5_g0_36 :
    m8b_23b_odBoxOk 5
      ⟨7565, 7613, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private def m8b_23b_od5_g0_boxes : List OddFastBox :=
  [⟨6413, 6445, 1024, 42, 10, 1, true⟩, ⟨6445, 6477, 1024, 42, 10, 1, true⟩,
   ⟨6477, 6509, 1024, 42, 10, 1, true⟩, ⟨6509, 6541, 1024, 42, 10, 1, true⟩,
   ⟨6541, 6573, 1024, 42, 10, 1, true⟩, ⟨6573, 6605, 1024, 42, 11, 1, true⟩,
   ⟨6605, 6637, 1024, 42, 11, 1, true⟩, ⟨6637, 6669, 1024, 42, 11, 1, true⟩,
   ⟨6669, 6701, 1024, 42, 11, 1, false⟩, ⟨6701, 6733, 1024, 42, 11, 1, false⟩,
   ⟨6733, 6765, 1024, 42, 11, 1, false⟩, ⟨6765, 6797, 1024, 42, 11, 1, false⟩,
   ⟨6797, 6829, 1024, 42, 11, 1, false⟩, ⟨6829, 6861, 1024, 42, 11, 1, false⟩,
   ⟨6861, 6893, 1024, 42, 11, 1, false⟩, ⟨6893, 6925, 1024, 42, 11, 1, false⟩,
   ⟨6925, 6957, 1024, 42, 11, 1, false⟩, ⟨6957, 6989, 1024, 42, 11, 1, false⟩,
   ⟨6989, 7021, 1024, 42, 11, 1, false⟩, ⟨7021, 7053, 1024, 42, 11, 1, false⟩,
   ⟨7053, 7085, 1024, 42, 11, 1, false⟩, ⟨7085, 7117, 1024, 42, 11, 1, false⟩,
   ⟨7117, 7149, 1024, 42, 10, 1, false⟩, ⟨7149, 7181, 1024, 42, 10, 1, false⟩,
   ⟨7181, 7213, 1024, 41, 10, 1, false⟩, ⟨7213, 7245, 1024, 41, 10, 1, false⟩,
   ⟨7245, 7277, 1024, 41, 10, 1, false⟩, ⟨7277, 7309, 1024, 41, 10, 1, false⟩,
   ⟨7309, 7341, 1024, 41, 10, 1, false⟩, ⟨7341, 7373, 1024, 41, 10, 1, false⟩,
   ⟨7373, 7405, 1024, 41, 10, 1, false⟩, ⟨7405, 7437, 1024, 41, 10, 1, false⟩,
   ⟨7437, 7469, 1024, 41, 10, 1, false⟩, ⟨7469, 7501, 1024, 41, 10, 1, false⟩,
   ⟨7501, 7533, 1024, 41, 10, 1, false⟩, ⟨7533, 7565, 1024, 41, 9, 1, false⟩,
   ⟨7565, 7613, 1024, 41, 10, 1, false⟩]
private theorem m8b_23b_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_23b_pPos m8b_23b_pNeg m8b_23b_pPosCol m8b_23b_pNegCol
      1032 1034 2635 2640 2000 5 48 1 7613 1024 6413 1024 m8b_23b_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od5_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od5_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od5_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od5_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od5_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od5_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od5_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od5_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od5_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od5_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od5_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od5_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od5_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od5_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od5_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od5_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od5_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od5_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od5_g0_36 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_23b_od5_g0 :
    OnRect 1032 1034 2635 2640 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_23b_alpha 48 1 5
        6413 1024 7613 1024) :=
  m8b_23b_gOddSeg 5 6413 1024 (by decide) 7613 1024 (by decide)
    m8b_23b_od5_g0_boxes rfl m8b_23b_od5_g0_ok

private theorem m8b_23b_od6_g0_0 :
    m8b_23b_odBoxOk 6
      ⟨3869, 3883, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od6_g0_1 :
    m8b_23b_odBoxOk 6
      ⟨3883, 3897, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od6_g0_2 :
    m8b_23b_odBoxOk 6
      ⟨3897, 3911, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od6_g0_3 :
    m8b_23b_odBoxOk 6
      ⟨3911, 3925, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
private def m8b_23b_od6_g0_boxes : List OddFastBox :=
  [⟨3869, 3883, 512, 41, 10, 1, false⟩, ⟨3883, 3897, 512, 41, 10, 1, false⟩,
   ⟨3897, 3911, 512, 41, 10, 1, false⟩, ⟨3911, 3925, 512, 41, 10, 1, false⟩]
private theorem m8b_23b_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_23b_pPos m8b_23b_pNeg m8b_23b_pPosCol m8b_23b_pNegCol
      1032 1034 2635 2640 2000 6 48 1 3925 512 3869 512 m8b_23b_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od6_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_23b_od6_g0 :
    OnRect 1032 1034 2635 2640 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_23b_alpha 48 1 6
        3869 512 3925 512) :=
  m8b_23b_gOddSeg 6 3869 512 (by decide) 3925 512 (by decide)
    m8b_23b_od6_g0_boxes rfl m8b_23b_od6_g0_ok

private theorem m8b_23b_od7_g0_0 :
    m8b_23b_odBoxOk 7
      ⟨8693, 8721, 1024, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_23b_od7_g0_1 :
    m8b_23b_odBoxOk 7
      ⟨8721, 8749, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od7_g0_2 :
    m8b_23b_odBoxOk 7
      ⟨8749, 8777, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_23b_od7_g0_3 :
    m8b_23b_odBoxOk 7
      ⟨8777, 8805, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private def m8b_23b_od7_g0_boxes : List OddFastBox :=
  [⟨8693, 8721, 1024, 40, 10, 1, true⟩, ⟨8721, 8749, 1024, 40, 10, 1, false⟩,
   ⟨8749, 8777, 1024, 40, 10, 1, false⟩, ⟨8777, 8805, 1024, 40, 10, 1, false⟩]
private theorem m8b_23b_od7_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_23b_pPos m8b_23b_pNeg m8b_23b_pPosCol m8b_23b_pNegCol
      1032 1034 2635 2640 2000 7 48 1 8805 1024 8693 1024 m8b_23b_od7_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od7_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od7_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od7_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_23b_od7_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_23b_od7_g0 :
    OnRect 1032 1034 2635 2640 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_23b_alpha 48 1 7
        8693 1024 8805 1024) :=
  m8b_23b_gOddSeg 7 8693 1024 (by decide) 8805 1024 (by decide)
    m8b_23b_od7_g0_boxes rfl m8b_23b_od7_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
