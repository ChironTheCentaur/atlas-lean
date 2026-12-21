/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B25bCore

/-!
# Tile-level gap boxes for `m8b_25b` (windows the parent `pcp034` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m8b_25b_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m8b_25b_m11 m8b_25b_m12 m8b_25b_m22
      m8b_25b_m11Col m8b_25b_m12Col m8b_25b_m22Col
      m8b_25b_hsI m8b_25b_hσI m8b_25b_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1032 1034 2655 2660 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8b_25b_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m8b_25b_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m8b_25b_m11 m8b_25b_m12 m8b_25b_m22
    m8b_25b_m11Col m8b_25b_m12Col m8b_25b_m22Col
    (by decide) (by decide) (by decide) m8b_25b_mat_ok
    m8b_25b_m11Col_ok m8b_25b_m12Col_ok m8b_25b_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m8b_25b_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m8b_25b_pPos m8b_25b_pNeg
      m8b_25b_pPosCol m8b_25b_pNegCol
      1032 1034 2655 2660 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1032 1034 2655 2660 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_25b_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m8b_25b_δ0I.Mem s35_scale
      (((2655 + 2660 - (1032 + 1034) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m8b_25b_hδI.Mem s35_scale
      (((2660 - 2655 + (1034 - 1032) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m8b_25b_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m8b_25b_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m8b_25b_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m8b_25b_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m8b_25b_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m8b_25b_psi_ok
    m8b_25b_pPosCol_ok m8b_25b_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m8b_25b_ev4_g0_0 :
    m8b_25b_evBoxOk 4
      ⟨1337, 1339, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_25b_ev4_g0_1 :
    m8b_25b_evBoxOk 4
      ⟨1339, 1341, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private def m8b_25b_ev4_g0_boxes : List EvenFastBox :=
  [⟨1337, 1339, 256, 22, 6, 1⟩, ⟨1339, 1341, 256, 22, 6, 1⟩]
private theorem m8b_25b_ev4_g0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      m8b_25b_m11 m8b_25b_m12 m8b_25b_m22
      m8b_25b_m11Col m8b_25b_m12Col m8b_25b_m22Col
      m8b_25b_hsI m8b_25b_hσI m8b_25b_heI
      4 48 1 1341 256 1337 256 m8b_25b_ev4_g0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) m8b_25b_ev4_g0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) m8b_25b_ev4_g0_1 <|
  checkEvenSegFast_nil (by decide)

private theorem m8b_25b_ev4_g0 :
    OnRect 1032 1034 2655 2660 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8b_25b_alpha 48 1 4
        1337 256 1341 256) :=
  m8b_25b_gEvenSeg 4 1337 256 (by decide) 1341 256 (by decide)
    m8b_25b_ev4_g0_boxes rfl m8b_25b_ev4_g0_ok

private theorem m8b_25b_od0_g0_0 :
    m8b_25b_odBoxOk 0
      ⟨48, 49, 16, 45, 11, 1, false⟩ = true := by
  decide +kernel
private def m8b_25b_od0_g0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 11, 1, false⟩]
private theorem m8b_25b_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_25b_pPos m8b_25b_pNeg m8b_25b_pPosCol m8b_25b_pNegCol
      1032 1034 2655 2660 2000 0 48 1 49 16 48 16 m8b_25b_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_25b_od0_g0 :
    OnRect 1032 1034 2655 2660 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_25b_alpha 48 1 0
        48 16 49 16) :=
  m8b_25b_gOddSeg 0 48 16 (by decide) 49 16 (by decide)
    m8b_25b_od0_g0_boxes rfl m8b_25b_od0_g0_ok

private theorem m8b_25b_od1_g0_0 :
    m8b_25b_odBoxOk 1
      ⟨128, 129, 64, 46, 12, 1, true⟩ = true := by
  decide +kernel
private def m8b_25b_od1_g0_boxes : List OddFastBox :=
  [⟨128, 129, 64, 46, 12, 1, true⟩]
private theorem m8b_25b_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_25b_pPos m8b_25b_pNeg m8b_25b_pPosCol m8b_25b_pNegCol
      1032 1034 2655 2660 2000 1 48 1 129 64 128 64 m8b_25b_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od1_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_25b_od1_g0 :
    OnRect 1032 1034 2655 2660 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_25b_alpha 48 1 1
        128 64 129 64) :=
  m8b_25b_gOddSeg 1 128 64 (by decide) 129 64 (by decide)
    m8b_25b_od1_g0_boxes rfl m8b_25b_od1_g0_ok

private theorem m8b_25b_od2_g0_0 :
    m8b_25b_odBoxOk 2
      ⟨3301, 3365, 1024, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_1 :
    m8b_25b_odBoxOk 2
      ⟨3365, 3429, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_2 :
    m8b_25b_odBoxOk 2
      ⟨3429, 3493, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_3 :
    m8b_25b_odBoxOk 2
      ⟨3493, 3557, 1024, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_4 :
    m8b_25b_odBoxOk 2
      ⟨3557, 3589, 1024, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_5 :
    m8b_25b_odBoxOk 2
      ⟨3589, 3621, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_6 :
    m8b_25b_odBoxOk 2
      ⟨3621, 3653, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_7 :
    m8b_25b_odBoxOk 2
      ⟨3653, 3685, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_8 :
    m8b_25b_odBoxOk 2
      ⟨3685, 3717, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_9 :
    m8b_25b_odBoxOk 2
      ⟨3717, 3749, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_10 :
    m8b_25b_odBoxOk 2
      ⟨3749, 3781, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_11 :
    m8b_25b_odBoxOk 2
      ⟨3781, 3813, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_12 :
    m8b_25b_odBoxOk 2
      ⟨3813, 3845, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_13 :
    m8b_25b_odBoxOk 2
      ⟨3845, 3877, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_14 :
    m8b_25b_odBoxOk 2
      ⟨3877, 3909, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_15 :
    m8b_25b_odBoxOk 2
      ⟨3909, 3941, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_16 :
    m8b_25b_odBoxOk 2
      ⟨3941, 3973, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_17 :
    m8b_25b_odBoxOk 2
      ⟨3973, 4005, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_18 :
    m8b_25b_odBoxOk 2
      ⟨4005, 4037, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_19 :
    m8b_25b_odBoxOk 2
      ⟨4037, 4069, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_20 :
    m8b_25b_odBoxOk 2
      ⟨4069, 4101, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_21 :
    m8b_25b_odBoxOk 2
      ⟨4101, 4133, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_22 :
    m8b_25b_odBoxOk 2
      ⟨4133, 4165, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_23 :
    m8b_25b_odBoxOk 2
      ⟨4165, 4197, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_24 :
    m8b_25b_odBoxOk 2
      ⟨4197, 4229, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_25 :
    m8b_25b_odBoxOk 2
      ⟨4229, 4261, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_26 :
    m8b_25b_odBoxOk 2
      ⟨4261, 4293, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_27 :
    m8b_25b_odBoxOk 2
      ⟨4293, 4325, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_28 :
    m8b_25b_odBoxOk 2
      ⟨4325, 4357, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_29 :
    m8b_25b_odBoxOk 2
      ⟨4357, 4389, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_30 :
    m8b_25b_odBoxOk 2
      ⟨4389, 4421, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_31 :
    m8b_25b_odBoxOk 2
      ⟨4421, 4453, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_32 :
    m8b_25b_odBoxOk 2
      ⟨4453, 4485, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_33 :
    m8b_25b_odBoxOk 2
      ⟨4485, 4517, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_34 :
    m8b_25b_odBoxOk 2
      ⟨4517, 4549, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_35 :
    m8b_25b_odBoxOk 2
      ⟨4549, 4581, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_36 :
    m8b_25b_odBoxOk 2
      ⟨4581, 4613, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_37 :
    m8b_25b_odBoxOk 2
      ⟨4613, 4645, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_38 :
    m8b_25b_odBoxOk 2
      ⟨4645, 4677, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_39 :
    m8b_25b_odBoxOk 2
      ⟨4677, 4709, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_40 :
    m8b_25b_odBoxOk 2
      ⟨4709, 4741, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_41 :
    m8b_25b_odBoxOk 2
      ⟨4741, 4773, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_42 :
    m8b_25b_odBoxOk 2
      ⟨4773, 4805, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_43 :
    m8b_25b_odBoxOk 2
      ⟨4805, 4837, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_44 :
    m8b_25b_odBoxOk 2
      ⟨4837, 4869, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_45 :
    m8b_25b_odBoxOk 2
      ⟨4869, 4901, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_46 :
    m8b_25b_odBoxOk 2
      ⟨4901, 4933, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_47 :
    m8b_25b_odBoxOk 2
      ⟨4933, 4965, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_48 :
    m8b_25b_odBoxOk 2
      ⟨4965, 4997, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_49 :
    m8b_25b_odBoxOk 2
      ⟨4997, 5029, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_50 :
    m8b_25b_odBoxOk 2
      ⟨5029, 5061, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_51 :
    m8b_25b_odBoxOk 2
      ⟨5061, 5093, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_52 :
    m8b_25b_odBoxOk 2
      ⟨5093, 5125, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_53 :
    m8b_25b_odBoxOk 2
      ⟨5125, 5157, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_54 :
    m8b_25b_odBoxOk 2
      ⟨5157, 5189, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_55 :
    m8b_25b_odBoxOk 2
      ⟨5189, 5221, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_56 :
    m8b_25b_odBoxOk 2
      ⟨5221, 5253, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_57 :
    m8b_25b_odBoxOk 2
      ⟨5253, 5285, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_58 :
    m8b_25b_odBoxOk 2
      ⟨5285, 5317, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_59 :
    m8b_25b_odBoxOk 2
      ⟨5317, 5349, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_60 :
    m8b_25b_odBoxOk 2
      ⟨5349, 5381, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_61 :
    m8b_25b_odBoxOk 2
      ⟨5381, 5413, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_62 :
    m8b_25b_odBoxOk 2
      ⟨5413, 5445, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_63 :
    m8b_25b_odBoxOk 2
      ⟨5445, 5477, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_64 :
    m8b_25b_odBoxOk 2
      ⟨5477, 5509, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_65 :
    m8b_25b_odBoxOk 2
      ⟨5509, 5541, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_66 :
    m8b_25b_odBoxOk 2
      ⟨5541, 5605, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_67 :
    m8b_25b_odBoxOk 2
      ⟨5605, 5653, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od2_g0_68 :
    m8b_25b_odBoxOk 2
      ⟨5653, 5701, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private def m8b_25b_od2_g0_boxes : List OddFastBox :=
  [⟨3301, 3365, 1024, 45, 11, 1, true⟩, ⟨3365, 3429, 1024, 45, 12, 1, true⟩,
   ⟨3429, 3493, 1024, 45, 13, 1, true⟩, ⟨3493, 3557, 1024, 45, 16, 1, true⟩,
   ⟨3557, 3589, 1024, 45, 11, 1, true⟩, ⟨3589, 3621, 1024, 45, 13, 1, false⟩,
   ⟨3621, 3653, 1024, 45, 13, 1, false⟩, ⟨3653, 3685, 1024, 45, 13, 1, false⟩,
   ⟨3685, 3717, 1024, 45, 13, 1, false⟩, ⟨3717, 3749, 1024, 45, 13, 1, false⟩,
   ⟨3749, 3781, 1024, 45, 13, 1, false⟩, ⟨3781, 3813, 1024, 45, 12, 1, false⟩,
   ⟨3813, 3845, 1024, 45, 12, 1, false⟩, ⟨3845, 3877, 1024, 45, 12, 1, false⟩,
   ⟨3877, 3909, 1024, 45, 12, 1, false⟩, ⟨3909, 3941, 1024, 45, 12, 1, false⟩,
   ⟨3941, 3973, 1024, 45, 12, 1, false⟩, ⟨3973, 4005, 1024, 45, 12, 1, false⟩,
   ⟨4005, 4037, 1024, 45, 12, 1, false⟩, ⟨4037, 4069, 1024, 45, 11, 1, false⟩,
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
   ⟨4773, 4805, 1024, 44, 11, 1, false⟩, ⟨4805, 4837, 1024, 44, 11, 1, false⟩,
   ⟨4837, 4869, 1024, 44, 11, 1, false⟩, ⟨4869, 4901, 1024, 44, 11, 1, false⟩,
   ⟨4901, 4933, 1024, 44, 11, 1, false⟩, ⟨4933, 4965, 1024, 44, 11, 1, false⟩,
   ⟨4965, 4997, 1024, 44, 11, 1, false⟩, ⟨4997, 5029, 1024, 44, 11, 1, false⟩,
   ⟨5029, 5061, 1024, 44, 11, 1, false⟩, ⟨5061, 5093, 1024, 44, 11, 1, false⟩,
   ⟨5093, 5125, 1024, 44, 11, 1, false⟩, ⟨5125, 5157, 1024, 43, 11, 1, false⟩,
   ⟨5157, 5189, 1024, 43, 11, 1, false⟩, ⟨5189, 5221, 1024, 43, 11, 1, false⟩,
   ⟨5221, 5253, 1024, 43, 10, 1, false⟩, ⟨5253, 5285, 1024, 43, 10, 1, false⟩,
   ⟨5285, 5317, 1024, 43, 10, 1, false⟩, ⟨5317, 5349, 1024, 43, 10, 1, false⟩,
   ⟨5349, 5381, 1024, 43, 10, 1, false⟩, ⟨5381, 5413, 1024, 43, 10, 1, false⟩,
   ⟨5413, 5445, 1024, 43, 10, 1, false⟩, ⟨5445, 5477, 1024, 43, 9, 1, false⟩,
   ⟨5477, 5509, 1024, 43, 9, 1, false⟩, ⟨5509, 5541, 1024, 43, 9, 1, false⟩,
   ⟨5541, 5605, 1024, 43, 13, 1, false⟩, ⟨5605, 5653, 1024, 43, 10, 1, false⟩,
   ⟨5653, 5701, 1024, 43, 10, 1, false⟩]
private theorem m8b_25b_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_25b_pPos m8b_25b_pNeg m8b_25b_pPosCol m8b_25b_pNegCol
      1032 1034 2655 2660 2000 2 48 1 5701 1024 3301 1024 m8b_25b_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_64 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_65 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_66 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_67 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od2_g0_68 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_25b_od2_g0 :
    OnRect 1032 1034 2655 2660 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_25b_alpha 48 1 2
        3301 1024 5701 1024) :=
  m8b_25b_gOddSeg 2 3301 1024 (by decide) 5701 1024 (by decide)
    m8b_25b_od2_g0_boxes rfl m8b_25b_od2_g0_ok

private theorem m8b_25b_od3_g0_0 :
    m8b_25b_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_1 :
    m8b_25b_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_2 :
    m8b_25b_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_3 :
    m8b_25b_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_4 :
    m8b_25b_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_5 :
    m8b_25b_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_6 :
    m8b_25b_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_7 :
    m8b_25b_odBoxOk 3
      ⟨135, 136, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_8 :
    m8b_25b_odBoxOk 3
      ⟨136, 137, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_9 :
    m8b_25b_odBoxOk 3
      ⟨137, 138, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_10 :
    m8b_25b_odBoxOk 3
      ⟨138, 139, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_11 :
    m8b_25b_odBoxOk 3
      ⟨139, 140, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_12 :
    m8b_25b_odBoxOk 3
      ⟨140, 141, 32, 44, 16, 5, true⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_13 :
    m8b_25b_odBoxOk 3
      ⟨282, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_14 :
    m8b_25b_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_15 :
    m8b_25b_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_16 :
    m8b_25b_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_17 :
    m8b_25b_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_18 :
    m8b_25b_odBoxOk 3
      ⟨287, 288, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_19 :
    m8b_25b_odBoxOk 3
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_20 :
    m8b_25b_odBoxOk 3
      ⟨289, 290, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_21 :
    m8b_25b_odBoxOk 3
      ⟨290, 291, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_22 :
    m8b_25b_odBoxOk 3
      ⟨291, 292, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_23 :
    m8b_25b_odBoxOk 3
      ⟨292, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_24 :
    m8b_25b_odBoxOk 3
      ⟨293, 294, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_25 :
    m8b_25b_odBoxOk 3
      ⟨294, 295, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_26 :
    m8b_25b_odBoxOk 3
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_27 :
    m8b_25b_odBoxOk 3
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_28 :
    m8b_25b_odBoxOk 3
      ⟨297, 298, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_29 :
    m8b_25b_odBoxOk 3
      ⟨298, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_30 :
    m8b_25b_odBoxOk 3
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_31 :
    m8b_25b_odBoxOk 3
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_32 :
    m8b_25b_odBoxOk 3
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_33 :
    m8b_25b_odBoxOk 3
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_34 :
    m8b_25b_odBoxOk 3
      ⟨303, 304, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_35 :
    m8b_25b_odBoxOk 3
      ⟨304, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_36 :
    m8b_25b_odBoxOk 3
      ⟨305, 306, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_37 :
    m8b_25b_odBoxOk 3
      ⟨306, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_38 :
    m8b_25b_odBoxOk 3
      ⟨307, 309, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_39 :
    m8b_25b_odBoxOk 3
      ⟨309, 311, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_40 :
    m8b_25b_odBoxOk 3
      ⟨311, 313, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_41 :
    m8b_25b_odBoxOk 3
      ⟨313, 315, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_42 :
    m8b_25b_odBoxOk 3
      ⟨315, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_43 :
    m8b_25b_odBoxOk 3
      ⟨317, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_44 :
    m8b_25b_odBoxOk 3
      ⟨319, 321, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_45 :
    m8b_25b_odBoxOk 3
      ⟨321, 323, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_46 :
    m8b_25b_odBoxOk 3
      ⟨323, 325, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_47 :
    m8b_25b_odBoxOk 3
      ⟨325, 327, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_48 :
    m8b_25b_odBoxOk 3
      ⟨327, 329, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_49 :
    m8b_25b_odBoxOk 3
      ⟨329, 331, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_50 :
    m8b_25b_odBoxOk 3
      ⟨331, 333, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_51 :
    m8b_25b_odBoxOk 3
      ⟨333, 335, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_52 :
    m8b_25b_odBoxOk 3
      ⟨335, 337, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_53 :
    m8b_25b_odBoxOk 3
      ⟨337, 339, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_54 :
    m8b_25b_odBoxOk 3
      ⟨339, 341, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_55 :
    m8b_25b_odBoxOk 3
      ⟨341, 343, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_56 :
    m8b_25b_odBoxOk 3
      ⟨343, 345, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_57 :
    m8b_25b_odBoxOk 3
      ⟨345, 347, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_58 :
    m8b_25b_odBoxOk 3
      ⟨347, 349, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_59 :
    m8b_25b_odBoxOk 3
      ⟨349, 351, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_60 :
    m8b_25b_odBoxOk 3
      ⟨351, 355, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_61 :
    m8b_25b_odBoxOk 3
      ⟨355, 359, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_62 :
    m8b_25b_odBoxOk 3
      ⟨359, 363, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_63 :
    m8b_25b_odBoxOk 3
      ⟨363, 367, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od3_g0_64 :
    m8b_25b_odBoxOk 3
      ⟨367, 372, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private def m8b_25b_od3_g0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 12, 1, true⟩, ⟨129, 130, 32, 44, 12, 1, true⟩,
   ⟨130, 131, 32, 44, 12, 1, true⟩, ⟨131, 132, 32, 44, 12, 1, true⟩,
   ⟨132, 133, 32, 44, 13, 1, true⟩, ⟨133, 134, 32, 44, 13, 1, true⟩,
   ⟨134, 135, 32, 44, 13, 1, true⟩, ⟨135, 136, 32, 44, 14, 1, true⟩,
   ⟨136, 137, 32, 44, 14, 1, true⟩, ⟨137, 138, 32, 44, 14, 1, true⟩,
   ⟨138, 139, 32, 44, 15, 1, true⟩, ⟨139, 140, 32, 44, 15, 4, true⟩,
   ⟨140, 141, 32, 44, 16, 5, true⟩, ⟨282, 283, 64, 44, 13, 1, true⟩,
   ⟨283, 284, 64, 44, 13, 1, true⟩, ⟨284, 285, 64, 44, 13, 1, true⟩,
   ⟨285, 286, 64, 44, 13, 1, true⟩, ⟨286, 287, 64, 44, 13, 1, true⟩,
   ⟨287, 288, 64, 44, 13, 1, true⟩, ⟨288, 289, 64, 44, 13, 1, false⟩,
   ⟨289, 290, 64, 44, 13, 1, false⟩, ⟨290, 291, 64, 44, 13, 1, false⟩,
   ⟨291, 292, 64, 44, 13, 1, false⟩, ⟨292, 293, 64, 44, 13, 1, false⟩,
   ⟨293, 294, 64, 44, 13, 1, false⟩, ⟨294, 295, 64, 44, 13, 1, false⟩,
   ⟨295, 296, 64, 44, 12, 1, false⟩, ⟨296, 297, 64, 44, 12, 1, false⟩,
   ⟨297, 298, 64, 44, 12, 1, false⟩, ⟨298, 299, 64, 44, 12, 1, false⟩,
   ⟨299, 300, 64, 44, 12, 1, false⟩, ⟨300, 301, 64, 44, 12, 1, false⟩,
   ⟨301, 302, 64, 44, 12, 1, false⟩, ⟨302, 303, 64, 44, 12, 1, false⟩,
   ⟨303, 304, 64, 44, 12, 1, false⟩, ⟨304, 305, 64, 44, 12, 1, false⟩,
   ⟨305, 306, 64, 44, 12, 1, false⟩, ⟨306, 307, 64, 44, 12, 1, false⟩,
   ⟨307, 309, 64, 44, 14, 1, false⟩, ⟨309, 311, 64, 44, 14, 1, false⟩,
   ⟨311, 313, 64, 44, 13, 1, false⟩, ⟨313, 315, 64, 44, 13, 1, false⟩,
   ⟨315, 317, 64, 44, 12, 1, false⟩, ⟨317, 319, 64, 44, 12, 1, false⟩,
   ⟨319, 321, 64, 44, 12, 1, false⟩, ⟨321, 323, 64, 43, 12, 1, false⟩,
   ⟨323, 325, 64, 43, 12, 1, false⟩, ⟨325, 327, 64, 43, 12, 1, false⟩,
   ⟨327, 329, 64, 43, 12, 1, false⟩, ⟨329, 331, 64, 43, 12, 1, false⟩,
   ⟨331, 333, 64, 43, 11, 1, false⟩, ⟨333, 335, 64, 43, 11, 1, false⟩,
   ⟨335, 337, 64, 43, 11, 1, false⟩, ⟨337, 339, 64, 43, 11, 1, false⟩,
   ⟨339, 341, 64, 43, 11, 1, false⟩, ⟨341, 343, 64, 43, 11, 1, false⟩,
   ⟨343, 345, 64, 43, 10, 1, false⟩, ⟨345, 347, 64, 43, 10, 1, false⟩,
   ⟨347, 349, 64, 43, 10, 1, false⟩, ⟨349, 351, 64, 43, 10, 1, false⟩,
   ⟨351, 355, 64, 43, 12, 1, false⟩, ⟨355, 359, 64, 43, 12, 1, false⟩,
   ⟨359, 363, 64, 43, 11, 1, false⟩, ⟨363, 367, 64, 43, 11, 1, false⟩,
   ⟨367, 372, 64, 43, 12, 1, false⟩]
private theorem m8b_25b_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_25b_pPos m8b_25b_pNeg m8b_25b_pPosCol m8b_25b_pNegCol
      1032 1034 2655 2660 2000 3 48 1 372 64 128 32 m8b_25b_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_63 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od3_g0_64 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_25b_od3_g0 :
    OnRect 1032 1034 2655 2660 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_25b_alpha 48 1 3
        128 32 372 64) :=
  m8b_25b_gOddSeg 3 128 32 (by decide) 372 64 (by decide)
    m8b_25b_od3_g0_boxes rfl m8b_25b_od3_g0_ok

private theorem m8b_25b_od4_g0_0 :
    m8b_25b_odBoxOk 4
      ⟨2939, 2961, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od4_g0_1 :
    m8b_25b_odBoxOk 4
      ⟨2961, 2983, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od4_g0_2 :
    m8b_25b_odBoxOk 4
      ⟨2983, 3005, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od4_g0_3 :
    m8b_25b_odBoxOk 4
      ⟨3005, 3016, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od4_g0_4 :
    m8b_25b_odBoxOk 4
      ⟨3016, 3027, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od4_g0_5 :
    m8b_25b_odBoxOk 4
      ⟨3027, 3038, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od4_g0_6 :
    m8b_25b_odBoxOk 4
      ⟨3038, 3049, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od4_g0_7 :
    m8b_25b_odBoxOk 4
      ⟨3049, 3060, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od4_g0_8 :
    m8b_25b_odBoxOk 4
      ⟨3060, 3071, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od4_g0_9 :
    m8b_25b_odBoxOk 4
      ⟨3071, 3082, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od4_g0_10 :
    m8b_25b_odBoxOk 4
      ⟨6164, 6175, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od4_g0_11 :
    m8b_25b_odBoxOk 4
      ⟨6175, 6186, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od4_g0_12 :
    m8b_25b_odBoxOk 4
      ⟨6186, 6197, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od4_g0_13 :
    m8b_25b_odBoxOk 4
      ⟨6197, 6208, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od4_g0_14 :
    m8b_25b_odBoxOk 4
      ⟨6208, 6219, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od4_g0_15 :
    m8b_25b_odBoxOk 4
      ⟨6219, 6230, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od4_g0_16 :
    m8b_25b_odBoxOk 4
      ⟨6230, 6241, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od4_g0_17 :
    m8b_25b_odBoxOk 4
      ⟨6241, 6252, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od4_g0_18 :
    m8b_25b_odBoxOk 4
      ⟨6252, 6263, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od4_g0_19 :
    m8b_25b_odBoxOk 4
      ⟨6263, 6274, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od4_g0_20 :
    m8b_25b_odBoxOk 4
      ⟨6274, 6285, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od4_g0_21 :
    m8b_25b_odBoxOk 4
      ⟨6285, 6296, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od4_g0_22 :
    m8b_25b_odBoxOk 4
      ⟨6296, 6307, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od4_g0_23 :
    m8b_25b_odBoxOk 4
      ⟨6307, 6329, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od4_g0_24 :
    m8b_25b_odBoxOk 4
      ⟨6329, 6351, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od4_g0_25 :
    m8b_25b_odBoxOk 4
      ⟨6351, 6373, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od4_g0_26 :
    m8b_25b_odBoxOk 4
      ⟨6373, 6395, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od4_g0_27 :
    m8b_25b_odBoxOk 4
      ⟨6395, 6417, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od4_g0_28 :
    m8b_25b_odBoxOk 4
      ⟨6417, 6439, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od4_g0_29 :
    m8b_25b_odBoxOk 4
      ⟨6439, 6461, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od4_g0_30 :
    m8b_25b_odBoxOk 4
      ⟨6461, 6483, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od4_g0_31 :
    m8b_25b_odBoxOk 4
      ⟨6483, 6527, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od4_g0_32 :
    m8b_25b_odBoxOk 4
      ⟨13054, 13109, 2048, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od4_g0_33 :
    m8b_25b_odBoxOk 4
      ⟨13109, 13164, 2048, 42, 9, 1, false⟩ = true := by
  decide +kernel
private def m8b_25b_od4_g0_boxes : List OddFastBox :=
  [⟨2939, 2961, 512, 43, 11, 1, false⟩, ⟨2961, 2983, 512, 43, 11, 1, false⟩,
   ⟨2983, 3005, 512, 43, 13, 1, false⟩, ⟨3005, 3016, 512, 43, 10, 1, false⟩,
   ⟨3016, 3027, 512, 43, 10, 1, false⟩, ⟨3027, 3038, 512, 43, 11, 1, false⟩,
   ⟨3038, 3049, 512, 43, 11, 1, false⟩, ⟨3049, 3060, 512, 43, 11, 1, false⟩,
   ⟨3060, 3071, 512, 43, 12, 1, false⟩, ⟨3071, 3082, 512, 43, 13, 1, false⟩,
   ⟨6164, 6175, 1024, 42, 11, 1, false⟩, ⟨6175, 6186, 1024, 42, 11, 1, false⟩,
   ⟨6186, 6197, 1024, 42, 12, 1, false⟩, ⟨6197, 6208, 1024, 42, 12, 1, false⟩,
   ⟨6208, 6219, 1024, 42, 12, 1, false⟩, ⟨6219, 6230, 1024, 42, 12, 1, false⟩,
   ⟨6230, 6241, 1024, 42, 12, 1, false⟩, ⟨6241, 6252, 1024, 42, 12, 1, false⟩,
   ⟨6252, 6263, 1024, 42, 12, 1, false⟩, ⟨6263, 6274, 1024, 42, 12, 1, false⟩,
   ⟨6274, 6285, 1024, 42, 12, 1, false⟩, ⟨6285, 6296, 1024, 42, 11, 1, false⟩,
   ⟨6296, 6307, 1024, 42, 11, 1, false⟩, ⟨6307, 6329, 1024, 42, 13, 1, false⟩,
   ⟨6329, 6351, 1024, 42, 12, 1, false⟩, ⟨6351, 6373, 1024, 42, 11, 1, false⟩,
   ⟨6373, 6395, 1024, 42, 11, 1, false⟩, ⟨6395, 6417, 1024, 42, 11, 1, false⟩,
   ⟨6417, 6439, 1024, 42, 10, 1, false⟩, ⟨6439, 6461, 1024, 42, 10, 1, false⟩,
   ⟨6461, 6483, 1024, 42, 10, 1, false⟩, ⟨6483, 6527, 1024, 42, 13, 1, false⟩,
   ⟨13054, 13109, 2048, 42, 9, 1, false⟩, ⟨13109, 13164, 2048, 42, 9, 1, false⟩]
private theorem m8b_25b_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_25b_pPos m8b_25b_pNeg m8b_25b_pPosCol m8b_25b_pNegCol
      1032 1034 2655 2660 2000 4 48 1 13164 2048 2939 512 m8b_25b_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od4_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od4_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od4_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od4_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od4_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od4_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od4_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od4_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od4_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od4_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od4_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od4_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od4_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od4_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od4_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od4_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od4_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od4_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od4_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od4_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od4_g0_33 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_25b_od4_g0 :
    OnRect 1032 1034 2655 2660 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_25b_alpha 48 1 4
        2939 512 13164 2048) :=
  m8b_25b_gOddSeg 4 2939 512 (by decide) 13164 2048 (by decide)
    m8b_25b_od4_g0_boxes rfl m8b_25b_od4_g0_ok

private theorem m8b_25b_od5_g0_0 :
    m8b_25b_odBoxOk 5
      ⟨6421, 6453, 1024, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_25b_od5_g0_1 :
    m8b_25b_odBoxOk 5
      ⟨6453, 6485, 1024, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_25b_od5_g0_2 :
    m8b_25b_odBoxOk 5
      ⟨6485, 6517, 1024, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_25b_od5_g0_3 :
    m8b_25b_odBoxOk 5
      ⟨6517, 6549, 1024, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_25b_od5_g0_4 :
    m8b_25b_odBoxOk 5
      ⟨6549, 6581, 1024, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_25b_od5_g0_5 :
    m8b_25b_odBoxOk 5
      ⟨6581, 6613, 1024, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_25b_od5_g0_6 :
    m8b_25b_odBoxOk 5
      ⟨6613, 6645, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_25b_od5_g0_7 :
    m8b_25b_odBoxOk 5
      ⟨6645, 6677, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_25b_od5_g0_8 :
    m8b_25b_odBoxOk 5
      ⟨6677, 6709, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od5_g0_9 :
    m8b_25b_odBoxOk 5
      ⟨6709, 6741, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od5_g0_10 :
    m8b_25b_odBoxOk 5
      ⟨6741, 6773, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od5_g0_11 :
    m8b_25b_odBoxOk 5
      ⟨6773, 6805, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od5_g0_12 :
    m8b_25b_odBoxOk 5
      ⟨6805, 6837, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od5_g0_13 :
    m8b_25b_odBoxOk 5
      ⟨6837, 6869, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od5_g0_14 :
    m8b_25b_odBoxOk 5
      ⟨6869, 6901, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od5_g0_15 :
    m8b_25b_odBoxOk 5
      ⟨6901, 6933, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od5_g0_16 :
    m8b_25b_odBoxOk 5
      ⟨6933, 6965, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od5_g0_17 :
    m8b_25b_odBoxOk 5
      ⟨6965, 6997, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od5_g0_18 :
    m8b_25b_odBoxOk 5
      ⟨6997, 7029, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od5_g0_19 :
    m8b_25b_odBoxOk 5
      ⟨7029, 7061, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od5_g0_20 :
    m8b_25b_odBoxOk 5
      ⟨7061, 7093, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od5_g0_21 :
    m8b_25b_odBoxOk 5
      ⟨7093, 7125, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od5_g0_22 :
    m8b_25b_odBoxOk 5
      ⟨7125, 7157, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od5_g0_23 :
    m8b_25b_odBoxOk 5
      ⟨7157, 7189, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od5_g0_24 :
    m8b_25b_odBoxOk 5
      ⟨7189, 7221, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od5_g0_25 :
    m8b_25b_odBoxOk 5
      ⟨7221, 7253, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od5_g0_26 :
    m8b_25b_odBoxOk 5
      ⟨7253, 7285, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od5_g0_27 :
    m8b_25b_odBoxOk 5
      ⟨7285, 7317, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od5_g0_28 :
    m8b_25b_odBoxOk 5
      ⟨7317, 7349, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od5_g0_29 :
    m8b_25b_odBoxOk 5
      ⟨7349, 7381, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od5_g0_30 :
    m8b_25b_odBoxOk 5
      ⟨7381, 7413, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od5_g0_31 :
    m8b_25b_odBoxOk 5
      ⟨7413, 7445, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od5_g0_32 :
    m8b_25b_odBoxOk 5
      ⟨7445, 7477, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od5_g0_33 :
    m8b_25b_odBoxOk 5
      ⟨7477, 7509, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od5_g0_34 :
    m8b_25b_odBoxOk 5
      ⟨7509, 7541, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od5_g0_35 :
    m8b_25b_odBoxOk 5
      ⟨7541, 7573, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od5_g0_36 :
    m8b_25b_odBoxOk 5
      ⟨7573, 7621, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private def m8b_25b_od5_g0_boxes : List OddFastBox :=
  [⟨6421, 6453, 1024, 42, 10, 1, true⟩, ⟨6453, 6485, 1024, 42, 10, 1, true⟩,
   ⟨6485, 6517, 1024, 42, 10, 1, true⟩, ⟨6517, 6549, 1024, 42, 10, 1, true⟩,
   ⟨6549, 6581, 1024, 42, 10, 1, true⟩, ⟨6581, 6613, 1024, 42, 10, 1, true⟩,
   ⟨6613, 6645, 1024, 42, 11, 1, true⟩, ⟨6645, 6677, 1024, 42, 11, 1, true⟩,
   ⟨6677, 6709, 1024, 42, 11, 1, false⟩, ⟨6709, 6741, 1024, 42, 11, 1, false⟩,
   ⟨6741, 6773, 1024, 42, 11, 1, false⟩, ⟨6773, 6805, 1024, 42, 11, 1, false⟩,
   ⟨6805, 6837, 1024, 42, 11, 1, false⟩, ⟨6837, 6869, 1024, 42, 11, 1, false⟩,
   ⟨6869, 6901, 1024, 42, 11, 1, false⟩, ⟨6901, 6933, 1024, 42, 11, 1, false⟩,
   ⟨6933, 6965, 1024, 42, 11, 1, false⟩, ⟨6965, 6997, 1024, 42, 11, 1, false⟩,
   ⟨6997, 7029, 1024, 42, 11, 1, false⟩, ⟨7029, 7061, 1024, 42, 10, 1, false⟩,
   ⟨7061, 7093, 1024, 42, 10, 1, false⟩, ⟨7093, 7125, 1024, 42, 10, 1, false⟩,
   ⟨7125, 7157, 1024, 42, 10, 1, false⟩, ⟨7157, 7189, 1024, 42, 10, 1, false⟩,
   ⟨7189, 7221, 1024, 41, 10, 1, false⟩, ⟨7221, 7253, 1024, 41, 10, 1, false⟩,
   ⟨7253, 7285, 1024, 41, 10, 1, false⟩, ⟨7285, 7317, 1024, 41, 10, 1, false⟩,
   ⟨7317, 7349, 1024, 41, 10, 1, false⟩, ⟨7349, 7381, 1024, 41, 10, 1, false⟩,
   ⟨7381, 7413, 1024, 41, 10, 1, false⟩, ⟨7413, 7445, 1024, 41, 10, 1, false⟩,
   ⟨7445, 7477, 1024, 41, 10, 1, false⟩, ⟨7477, 7509, 1024, 41, 10, 1, false⟩,
   ⟨7509, 7541, 1024, 41, 10, 1, false⟩, ⟨7541, 7573, 1024, 41, 9, 1, false⟩,
   ⟨7573, 7621, 1024, 41, 10, 1, false⟩]
private theorem m8b_25b_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_25b_pPos m8b_25b_pNeg m8b_25b_pPosCol m8b_25b_pNegCol
      1032 1034 2655 2660 2000 5 48 1 7621 1024 6421 1024 m8b_25b_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od5_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od5_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od5_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od5_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od5_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od5_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od5_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od5_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od5_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od5_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od5_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od5_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od5_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od5_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od5_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od5_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od5_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od5_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od5_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od5_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od5_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od5_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od5_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od5_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od5_g0_36 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_25b_od5_g0 :
    OnRect 1032 1034 2655 2660 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_25b_alpha 48 1 5
        6421 1024 7621 1024) :=
  m8b_25b_gOddSeg 5 6421 1024 (by decide) 7621 1024 (by decide)
    m8b_25b_od5_g0_boxes rfl m8b_25b_od5_g0_ok

private theorem m8b_25b_od6_g0_0 :
    m8b_25b_odBoxOk 6
      ⟨3829, 3846, 512, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_25b_od6_g0_1 :
    m8b_25b_odBoxOk 6
      ⟨3846, 3863, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od6_g0_2 :
    m8b_25b_odBoxOk 6
      ⟨3863, 3880, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od6_g0_3 :
    m8b_25b_odBoxOk 6
      ⟨3880, 3897, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od6_g0_4 :
    m8b_25b_odBoxOk 6
      ⟨3897, 3914, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od6_g0_5 :
    m8b_25b_odBoxOk 6
      ⟨3914, 3931, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od6_g0_6 :
    m8b_25b_odBoxOk 6
      ⟨3931, 3948, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_25b_od6_g0_7 :
    m8b_25b_odBoxOk 6
      ⟨3948, 3965, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
private def m8b_25b_od6_g0_boxes : List OddFastBox :=
  [⟨3829, 3846, 512, 41, 11, 1, true⟩, ⟨3846, 3863, 512, 41, 11, 1, false⟩,
   ⟨3863, 3880, 512, 41, 12, 1, false⟩, ⟨3880, 3897, 512, 41, 12, 1, false⟩,
   ⟨3897, 3914, 512, 41, 12, 1, false⟩, ⟨3914, 3931, 512, 41, 11, 1, false⟩,
   ⟨3931, 3948, 512, 41, 11, 1, false⟩, ⟨3948, 3965, 512, 41, 11, 1, false⟩]
private theorem m8b_25b_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8b_25b_pPos m8b_25b_pNeg m8b_25b_pPosCol m8b_25b_pNegCol
      1032 1034 2655 2660 2000 6 48 1 3965 512 3829 512 m8b_25b_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od6_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8b_25b_od6_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m8b_25b_od6_g0 :
    OnRect 1032 1034 2655 2660 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8b_25b_alpha 48 1 6
        3829 512 3965 512) :=
  m8b_25b_gOddSeg 6 3829 512 (by decide) 3965 512 (by decide)
    m8b_25b_od6_g0_boxes rfl m8b_25b_od6_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
