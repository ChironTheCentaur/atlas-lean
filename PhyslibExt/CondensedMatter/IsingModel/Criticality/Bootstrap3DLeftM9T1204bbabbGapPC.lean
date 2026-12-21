/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1204bbabbCore

/-!
# Tile-level gap boxes for `m9t12_04bbabb` (windows the parent `pcp030` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m9t12_04bbabb_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m9t12_04bbabb_m11 m9t12_04bbabb_m12
        m9t12_04bbabb_m22
      m9t12_04bbabb_m11Col m9t12_04bbabb_m12Col m9t12_04bbabb_m22Col
      m9t12_04bbabb_hsI m9t12_04bbabb_hσI m9t12_04bbabb_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4135 4136 11249 11250 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t12_04bbabb_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t12_04bbabb_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m9t12_04bbabb_m11 m9t12_04bbabb_m12 m9t12_04bbabb_m22
    m9t12_04bbabb_m11Col m9t12_04bbabb_m12Col m9t12_04bbabb_m22Col
    (by decide) (by decide) (by decide) m9t12_04bbabb_mat_ok
    m9t12_04bbabb_m11Col_ok m9t12_04bbabb_m12Col_ok m9t12_04bbabb_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m9t12_04bbabb_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m9t12_04bbabb_pPos m9t12_04bbabb_pNeg
      m9t12_04bbabb_pPosCol m9t12_04bbabb_pNegCol
      4135 4136 11249 11250 8000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4135 4136 11249 11250 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t12_04bbabb_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m9t12_04bbabb_δ0I.Mem s35_scale
      (((11249 + 11250 - (4135 + 4136) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m9t12_04bbabb_hδI.Mem s35_scale
      (((11250 - 11249 + (4136 - 4135) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t12_04bbabb_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t12_04bbabb_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m9t12_04bbabb_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m9t12_04bbabb_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide)
      m9t12_04bbabb_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m9t12_04bbabb_psi_ok
    m9t12_04bbabb_pPosCol_ok m9t12_04bbabb_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m9t12_04bbabb_od1_g0_0 :
    m9t12_04bbabb_odBoxOk 1
      ⟨1638, 1645, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od1_g0_1 :
    m9t12_04bbabb_odBoxOk 1
      ⟨1645, 1652, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od1_g0_2 :
    m9t12_04bbabb_odBoxOk 1
      ⟨1652, 1659, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od1_g0_3 :
    m9t12_04bbabb_odBoxOk 1
      ⟨1659, 1666, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od1_g0_4 :
    m9t12_04bbabb_odBoxOk 1
      ⟨1666, 1673, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od1_g0_5 :
    m9t12_04bbabb_odBoxOk 1
      ⟨1673, 1680, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od1_g0_6 :
    m9t12_04bbabb_odBoxOk 1
      ⟨1680, 1687, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od1_g0_7 :
    m9t12_04bbabb_odBoxOk 1
      ⟨1687, 1694, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t12_04bbabb_od1_g0_boxes : List OddFastBox :=
  [⟨1638, 1645, 512, 45, 12, 1, false⟩, ⟨1645, 1652, 512, 45, 12, 1, false⟩,
   ⟨1652, 1659, 512, 45, 12, 1, false⟩, ⟨1659, 1666, 512, 45, 12, 1, false⟩,
   ⟨1666, 1673, 512, 45, 12, 1, false⟩, ⟨1673, 1680, 512, 45, 12, 1, false⟩,
   ⟨1680, 1687, 512, 45, 12, 1, false⟩, ⟨1687, 1694, 512, 45, 12, 1, false⟩]
private theorem m9t12_04bbabb_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t12_04bbabb_pPos m9t12_04bbabb_pNeg m9t12_04bbabb_pPosCol m9t12_04bbabb_pNegCol
      4135 4136 11249 11250 8000 1 48 1 1694 512 1638 512 m9t12_04bbabb_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od1_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od1_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od1_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od1_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od1_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od1_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od1_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t12_04bbabb_od1_g0 :
    OnRect 4135 4136 11249 11250 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t12_04bbabb_alpha 48 1 1
        1638 512 1694 512) :=
  m9t12_04bbabb_gOddSeg 1 1638 512 (by decide) 1694 512 (by decide)
    m9t12_04bbabb_od1_g0_boxes rfl m9t12_04bbabb_od1_g0_ok

private theorem m9t12_04bbabb_od2_g0_0 :
    m9t12_04bbabb_odBoxOk 2
      ⟨8146, 8185, 2048, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_1 :
    m9t12_04bbabb_odBoxOk 2
      ⟨8185, 8224, 2048, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_2 :
    m9t12_04bbabb_odBoxOk 2
      ⟨8224, 8263, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_3 :
    m9t12_04bbabb_odBoxOk 2
      ⟨8263, 8302, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_4 :
    m9t12_04bbabb_odBoxOk 2
      ⟨16604, 16643, 4096, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_5 :
    m9t12_04bbabb_odBoxOk 2
      ⟨16643, 16682, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_6 :
    m9t12_04bbabb_odBoxOk 2
      ⟨16682, 16721, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_7 :
    m9t12_04bbabb_odBoxOk 2
      ⟨16721, 16760, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_8 :
    m9t12_04bbabb_odBoxOk 2
      ⟨16760, 16799, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_9 :
    m9t12_04bbabb_odBoxOk 2
      ⟨16799, 16838, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_10 :
    m9t12_04bbabb_odBoxOk 2
      ⟨16838, 16877, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_11 :
    m9t12_04bbabb_odBoxOk 2
      ⟨16877, 16916, 4096, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_12 :
    m9t12_04bbabb_odBoxOk 2
      ⟨16916, 16955, 4096, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_13 :
    m9t12_04bbabb_odBoxOk 2
      ⟨16955, 16994, 4096, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_14 :
    m9t12_04bbabb_odBoxOk 2
      ⟨16994, 17033, 4096, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_15 :
    m9t12_04bbabb_odBoxOk 2
      ⟨17033, 17072, 4096, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_16 :
    m9t12_04bbabb_odBoxOk 2
      ⟨17072, 17111, 4096, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_17 :
    m9t12_04bbabb_odBoxOk 2
      ⟨34222, 34261, 8192, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_18 :
    m9t12_04bbabb_odBoxOk 2
      ⟨34261, 34300, 8192, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_19 :
    m9t12_04bbabb_odBoxOk 2
      ⟨34300, 34339, 8192, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_20 :
    m9t12_04bbabb_odBoxOk 2
      ⟨34339, 34378, 8192, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_21 :
    m9t12_04bbabb_odBoxOk 2
      ⟨34378, 34417, 8192, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_22 :
    m9t12_04bbabb_odBoxOk 2
      ⟨34417, 34456, 8192, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_23 :
    m9t12_04bbabb_odBoxOk 2
      ⟨34456, 34495, 8192, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_24 :
    m9t12_04bbabb_odBoxOk 2
      ⟨34495, 34534, 8192, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_25 :
    m9t12_04bbabb_odBoxOk 2
      ⟨34534, 34573, 8192, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_26 :
    m9t12_04bbabb_odBoxOk 2
      ⟨34573, 34612, 8192, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_27 :
    m9t12_04bbabb_odBoxOk 2
      ⟨34612, 34651, 8192, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_28 :
    m9t12_04bbabb_odBoxOk 2
      ⟨34651, 34690, 8192, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_29 :
    m9t12_04bbabb_odBoxOk 2
      ⟨34690, 34729, 8192, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_30 :
    m9t12_04bbabb_odBoxOk 2
      ⟨34729, 34768, 8192, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_31 :
    m9t12_04bbabb_odBoxOk 2
      ⟨34768, 34807, 8192, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_32 :
    m9t12_04bbabb_odBoxOk 2
      ⟨34807, 34885, 8192, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_33 :
    m9t12_04bbabb_odBoxOk 2
      ⟨34885, 34963, 8192, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_34 :
    m9t12_04bbabb_odBoxOk 2
      ⟨34963, 35041, 8192, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_35 :
    m9t12_04bbabb_odBoxOk 2
      ⟨35041, 35119, 8192, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_36 :
    m9t12_04bbabb_odBoxOk 2
      ⟨35119, 35197, 8192, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_37 :
    m9t12_04bbabb_odBoxOk 2
      ⟨35197, 35275, 8192, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_38 :
    m9t12_04bbabb_odBoxOk 2
      ⟨35275, 35353, 8192, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_39 :
    m9t12_04bbabb_odBoxOk 2
      ⟨35353, 35431, 8192, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_40 :
    m9t12_04bbabb_odBoxOk 2
      ⟨35431, 35509, 8192, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_41 :
    m9t12_04bbabb_odBoxOk 2
      ⟨35509, 35587, 8192, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_42 :
    m9t12_04bbabb_odBoxOk 2
      ⟨35587, 35665, 8192, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_43 :
    m9t12_04bbabb_odBoxOk 2
      ⟨35665, 35743, 8192, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_44 :
    m9t12_04bbabb_odBoxOk 2
      ⟨35743, 35821, 8192, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_45 :
    m9t12_04bbabb_odBoxOk 2
      ⟨35821, 35899, 8192, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_46 :
    m9t12_04bbabb_odBoxOk 2
      ⟨35899, 35977, 8192, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_47 :
    m9t12_04bbabb_odBoxOk 2
      ⟨35977, 36133, 8192, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_48 :
    m9t12_04bbabb_odBoxOk 2
      ⟨36133, 36289, 8192, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_49 :
    m9t12_04bbabb_odBoxOk 2
      ⟨36289, 36445, 8192, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_50 :
    m9t12_04bbabb_odBoxOk 2
      ⟨36445, 36601, 8192, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_51 :
    m9t12_04bbabb_odBoxOk 2
      ⟨36601, 36757, 8192, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_52 :
    m9t12_04bbabb_odBoxOk 2
      ⟨36757, 36913, 8192, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_53 :
    m9t12_04bbabb_odBoxOk 2
      ⟨36913, 37069, 8192, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_54 :
    m9t12_04bbabb_odBoxOk 2
      ⟨37069, 37225, 8192, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_55 :
    m9t12_04bbabb_odBoxOk 2
      ⟨37225, 37381, 8192, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od2_g0_56 :
    m9t12_04bbabb_odBoxOk 2
      ⟨37381, 37576, 8192, 44, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t12_04bbabb_od2_g0_boxes : List OddFastBox :=
  [⟨8146, 8185, 2048, 45, 13, 1, false⟩, ⟨8185, 8224, 2048, 45, 13, 1, false⟩,
   ⟨8224, 8263, 2048, 44, 13, 1, false⟩, ⟨8263, 8302, 2048, 44, 14, 1, false⟩,
   ⟨16604, 16643, 4096, 44, 12, 1, false⟩, ⟨16643, 16682, 4096, 44, 13, 1, false⟩,
   ⟨16682, 16721, 4096, 44, 13, 1, false⟩, ⟨16721, 16760, 4096, 44, 13, 1, false⟩,
   ⟨16760, 16799, 4096, 44, 13, 1, false⟩, ⟨16799, 16838, 4096, 44, 13, 1, false⟩,
   ⟨16838, 16877, 4096, 44, 13, 1, false⟩, ⟨16877, 16916, 4096, 44, 14, 1, false⟩,
   ⟨16916, 16955, 4096, 44, 14, 1, false⟩, ⟨16955, 16994, 4096, 44, 14, 1, false⟩,
   ⟨16994, 17033, 4096, 44, 15, 1, false⟩, ⟨17033, 17072, 4096, 44, 15, 1, false⟩,
   ⟨17072, 17111, 4096, 44, 16, 1, false⟩, ⟨34222, 34261, 8192, 50, 14, 1, false⟩,
   ⟨34261, 34300, 8192, 50, 14, 1, false⟩, ⟨34300, 34339, 8192, 50, 14, 1, false⟩,
   ⟨34339, 34378, 8192, 50, 14, 1, false⟩, ⟨34378, 34417, 8192, 50, 14, 1, false⟩,
   ⟨34417, 34456, 8192, 50, 14, 1, false⟩, ⟨34456, 34495, 8192, 50, 14, 1, false⟩,
   ⟨34495, 34534, 8192, 50, 14, 1, false⟩, ⟨34534, 34573, 8192, 50, 14, 1, false⟩,
   ⟨34573, 34612, 8192, 50, 14, 1, false⟩, ⟨34612, 34651, 8192, 50, 14, 1, false⟩,
   ⟨34651, 34690, 8192, 50, 14, 1, false⟩, ⟨34690, 34729, 8192, 50, 14, 1, false⟩,
   ⟨34729, 34768, 8192, 50, 14, 1, false⟩, ⟨34768, 34807, 8192, 50, 14, 1, false⟩,
   ⟨34807, 34885, 8192, 44, 16, 1, false⟩, ⟨34885, 34963, 8192, 44, 15, 1, false⟩,
   ⟨34963, 35041, 8192, 44, 15, 1, false⟩, ⟨35041, 35119, 8192, 44, 14, 1, false⟩,
   ⟨35119, 35197, 8192, 44, 14, 1, false⟩, ⟨35197, 35275, 8192, 44, 14, 1, false⟩,
   ⟨35275, 35353, 8192, 44, 13, 1, false⟩, ⟨35353, 35431, 8192, 44, 13, 1, false⟩,
   ⟨35431, 35509, 8192, 44, 13, 1, false⟩, ⟨35509, 35587, 8192, 44, 13, 1, false⟩,
   ⟨35587, 35665, 8192, 44, 13, 1, false⟩, ⟨35665, 35743, 8192, 44, 13, 1, false⟩,
   ⟨35743, 35821, 8192, 44, 13, 1, false⟩, ⟨35821, 35899, 8192, 44, 12, 1, false⟩,
   ⟨35899, 35977, 8192, 44, 12, 1, false⟩, ⟨35977, 36133, 8192, 44, 15, 1, false⟩,
   ⟨36133, 36289, 8192, 44, 14, 1, false⟩, ⟨36289, 36445, 8192, 44, 13, 1, false⟩,
   ⟨36445, 36601, 8192, 44, 13, 1, false⟩, ⟨36601, 36757, 8192, 44, 13, 1, false⟩,
   ⟨36757, 36913, 8192, 44, 13, 1, false⟩, ⟨36913, 37069, 8192, 44, 13, 1, false⟩,
   ⟨37069, 37225, 8192, 44, 12, 1, false⟩, ⟨37225, 37381, 8192, 44, 12, 1, false⟩,
   ⟨37381, 37576, 8192, 44, 13, 1, false⟩]
private theorem m9t12_04bbabb_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t12_04bbabb_pPos m9t12_04bbabb_pNeg m9t12_04bbabb_pPosCol m9t12_04bbabb_pNegCol
      4135 4136 11249 11250 8000 2 48 1 37576 8192 8146 2048 m9t12_04bbabb_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od2_g0_56 <|
  checkOddSegFast_nil (by decide)

private theorem m9t12_04bbabb_od2_g0 :
    OnRect 4135 4136 11249 11250 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t12_04bbabb_alpha 48 1 2
        8146 2048 37576 8192) :=
  m9t12_04bbabb_gOddSeg 2 8146 2048 (by decide) 37576 8192 (by decide)
    m9t12_04bbabb_od2_g0_boxes rfl m9t12_04bbabb_od2_g0_ok

private theorem m9t12_04bbabb_od3_g0_0 :
    m9t12_04bbabb_odBoxOk 3
      ⟨4721, 4737, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od3_g0_1 :
    m9t12_04bbabb_odBoxOk 3
      ⟨4737, 4753, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od3_g0_2 :
    m9t12_04bbabb_odBoxOk 3
      ⟨4753, 4769, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od3_g0_3 :
    m9t12_04bbabb_odBoxOk 3
      ⟨4769, 4785, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od3_g0_4 :
    m9t12_04bbabb_odBoxOk 3
      ⟨4785, 4801, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od3_g0_5 :
    m9t12_04bbabb_odBoxOk 3
      ⟨4801, 4817, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od3_g0_6 :
    m9t12_04bbabb_odBoxOk 3
      ⟨4817, 4833, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od3_g0_7 :
    m9t12_04bbabb_odBoxOk 3
      ⟨4833, 4849, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t12_04bbabb_od3_g0_boxes : List OddFastBox :=
  [⟨4721, 4737, 1024, 44, 13, 1, false⟩, ⟨4737, 4753, 1024, 44, 14, 1, false⟩,
   ⟨4753, 4769, 1024, 44, 14, 1, false⟩, ⟨4769, 4785, 1024, 44, 14, 1, false⟩,
   ⟨4785, 4801, 1024, 44, 14, 1, false⟩, ⟨4801, 4817, 1024, 44, 13, 1, false⟩,
   ⟨4817, 4833, 1024, 44, 13, 1, false⟩, ⟨4833, 4849, 1024, 44, 12, 1, false⟩]
private theorem m9t12_04bbabb_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t12_04bbabb_pPos m9t12_04bbabb_pNeg m9t12_04bbabb_pPosCol m9t12_04bbabb_pNegCol
      4135 4136 11249 11250 8000 3 48 1 4849 1024 4721 1024 m9t12_04bbabb_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od3_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t12_04bbabb_od3_g0 :
    OnRect 4135 4136 11249 11250 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t12_04bbabb_alpha 48 1 3
        4721 1024 4849 1024) :=
  m9t12_04bbabb_gOddSeg 3 4721 1024 (by decide) 4849 1024 (by decide)
    m9t12_04bbabb_od3_g0_boxes rfl m9t12_04bbabb_od3_g0_ok

private theorem m9t12_04bbabb_od4_g0_0 :
    m9t12_04bbabb_odBoxOk 4
      ⟨12066, 12089, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od4_g0_1 :
    m9t12_04bbabb_odBoxOk 4
      ⟨12089, 12112, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od4_g0_2 :
    m9t12_04bbabb_odBoxOk 4
      ⟨12112, 12135, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od4_g0_3 :
    m9t12_04bbabb_odBoxOk 4
      ⟨12135, 12158, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od4_g0_4 :
    m9t12_04bbabb_odBoxOk 4
      ⟨12158, 12181, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od4_g0_5 :
    m9t12_04bbabb_odBoxOk 4
      ⟨12181, 12204, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od4_g0_6 :
    m9t12_04bbabb_odBoxOk 4
      ⟨12204, 12227, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od4_g0_7 :
    m9t12_04bbabb_odBoxOk 4
      ⟨12227, 12250, 2048, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od4_g0_8 :
    m9t12_04bbabb_odBoxOk 4
      ⟨12250, 12273, 2048, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od4_g0_9 :
    m9t12_04bbabb_odBoxOk 4
      ⟨12273, 12296, 2048, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od4_g0_10 :
    m9t12_04bbabb_odBoxOk 4
      ⟨12296, 12319, 2048, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od4_g0_11 :
    m9t12_04bbabb_odBoxOk 4
      ⟨12319, 12342, 2048, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od4_g0_12 :
    m9t12_04bbabb_odBoxOk 4
      ⟨12342, 12365, 2048, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od4_g0_13 :
    m9t12_04bbabb_odBoxOk 4
      ⟨12365, 12388, 2048, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od4_g0_14 :
    m9t12_04bbabb_odBoxOk 4
      ⟨12388, 12411, 2048, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od4_g0_15 :
    m9t12_04bbabb_odBoxOk 4
      ⟨12411, 12434, 2048, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od4_g0_16 :
    m9t12_04bbabb_odBoxOk 4
      ⟨12434, 12457, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od4_g0_17 :
    m9t12_04bbabb_odBoxOk 4
      ⟨12457, 12480, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od4_g0_18 :
    m9t12_04bbabb_odBoxOk 4
      ⟨12480, 12503, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od4_g0_19 :
    m9t12_04bbabb_odBoxOk 4
      ⟨12503, 12526, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od4_g0_20 :
    m9t12_04bbabb_odBoxOk 4
      ⟨12526, 12549, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od4_g0_21 :
    m9t12_04bbabb_odBoxOk 4
      ⟨12549, 12572, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od4_g0_22 :
    m9t12_04bbabb_odBoxOk 4
      ⟨12572, 12595, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od4_g0_23 :
    m9t12_04bbabb_odBoxOk 4
      ⟨12595, 12618, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od4_g0_24 :
    m9t12_04bbabb_odBoxOk 4
      ⟨12618, 12641, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od4_g0_25 :
    m9t12_04bbabb_odBoxOk 4
      ⟨12641, 12664, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od4_g0_26 :
    m9t12_04bbabb_odBoxOk 4
      ⟨12664, 12687, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od4_g0_27 :
    m9t12_04bbabb_odBoxOk 4
      ⟨12687, 12710, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od4_g0_28 :
    m9t12_04bbabb_odBoxOk 4
      ⟨12710, 12733, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od4_g0_29 :
    m9t12_04bbabb_odBoxOk 4
      ⟨12733, 12756, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od4_g0_30 :
    m9t12_04bbabb_odBoxOk 4
      ⟨12756, 12779, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od4_g0_31 :
    m9t12_04bbabb_odBoxOk 4
      ⟨12779, 12802, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t12_04bbabb_od4_g0_boxes : List OddFastBox :=
  [⟨12066, 12089, 2048, 43, 12, 1, false⟩, ⟨12089, 12112, 2048, 43, 12, 1, false⟩,
   ⟨12112, 12135, 2048, 43, 12, 1, false⟩, ⟨12135, 12158, 2048, 43, 13, 1, false⟩,
   ⟨12158, 12181, 2048, 43, 13, 1, false⟩, ⟨12181, 12204, 2048, 43, 13, 1, false⟩,
   ⟨12204, 12227, 2048, 43, 13, 1, false⟩, ⟨12227, 12250, 2048, 43, 14, 1, false⟩,
   ⟨12250, 12273, 2048, 43, 14, 1, false⟩, ⟨12273, 12296, 2048, 43, 14, 1, false⟩,
   ⟨12296, 12319, 2048, 42, 14, 1, false⟩, ⟨12319, 12342, 2048, 42, 14, 1, false⟩,
   ⟨12342, 12365, 2048, 42, 14, 1, false⟩, ⟨12365, 12388, 2048, 42, 14, 1, false⟩,
   ⟨12388, 12411, 2048, 42, 14, 1, false⟩, ⟨12411, 12434, 2048, 42, 14, 1, false⟩,
   ⟨12434, 12457, 2048, 42, 13, 1, false⟩, ⟨12457, 12480, 2048, 42, 13, 1, false⟩,
   ⟨12480, 12503, 2048, 42, 13, 1, false⟩, ⟨12503, 12526, 2048, 42, 13, 1, false⟩,
   ⟨12526, 12549, 2048, 42, 13, 1, false⟩, ⟨12549, 12572, 2048, 42, 13, 1, false⟩,
   ⟨12572, 12595, 2048, 42, 13, 1, false⟩, ⟨12595, 12618, 2048, 42, 12, 1, false⟩,
   ⟨12618, 12641, 2048, 42, 12, 1, false⟩, ⟨12641, 12664, 2048, 42, 12, 1, false⟩,
   ⟨12664, 12687, 2048, 42, 12, 1, false⟩, ⟨12687, 12710, 2048, 42, 12, 1, false⟩,
   ⟨12710, 12733, 2048, 42, 12, 1, false⟩, ⟨12733, 12756, 2048, 42, 12, 1, false⟩,
   ⟨12756, 12779, 2048, 42, 12, 1, false⟩, ⟨12779, 12802, 2048, 42, 12, 1, false⟩]
private theorem m9t12_04bbabb_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t12_04bbabb_pPos m9t12_04bbabb_pNeg m9t12_04bbabb_pPosCol m9t12_04bbabb_pNegCol
      4135 4136 11249 11250 8000 4 48 1 12802 2048 12066 2048 m9t12_04bbabb_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od4_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od4_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od4_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od4_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od4_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od4_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od4_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od4_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od4_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od4_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od4_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od4_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od4_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od4_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od4_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od4_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od4_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od4_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od4_g0_31 <|
  checkOddSegFast_nil (by decide)

private theorem m9t12_04bbabb_od4_g0 :
    OnRect 4135 4136 11249 11250 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t12_04bbabb_alpha 48 1 4
        12066 2048 12802 2048) :=
  m9t12_04bbabb_gOddSeg 4 12066 2048 (by decide) 12802 2048 (by decide)
    m9t12_04bbabb_od4_g0_boxes rfl m9t12_04bbabb_od4_g0_ok

private theorem m9t12_04bbabb_od5_g0_0 :
    m9t12_04bbabb_odBoxOk 5
      ⟨1716, 1719, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od5_g0_1 :
    m9t12_04bbabb_odBoxOk 5
      ⟨1719, 1722, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od5_g0_2 :
    m9t12_04bbabb_odBoxOk 5
      ⟨1722, 1725, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od5_g0_3 :
    m9t12_04bbabb_odBoxOk 5
      ⟨1725, 1728, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od5_g0_4 :
    m9t12_04bbabb_odBoxOk 5
      ⟨1728, 1731, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od5_g0_5 :
    m9t12_04bbabb_odBoxOk 5
      ⟨1731, 1734, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od5_g0_6 :
    m9t12_04bbabb_odBoxOk 5
      ⟨1734, 1737, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od5_g0_7 :
    m9t12_04bbabb_odBoxOk 5
      ⟨1737, 1740, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t12_04bbabb_od5_g0_boxes : List OddFastBox :=
  [⟨1716, 1719, 256, 42, 12, 1, false⟩, ⟨1719, 1722, 256, 42, 12, 1, false⟩,
   ⟨1722, 1725, 256, 42, 12, 1, false⟩, ⟨1725, 1728, 256, 42, 12, 1, false⟩,
   ⟨1728, 1731, 256, 42, 12, 1, false⟩, ⟨1731, 1734, 256, 42, 12, 1, false⟩,
   ⟨1734, 1737, 256, 42, 12, 1, false⟩, ⟨1737, 1740, 256, 42, 12, 1, false⟩]
private theorem m9t12_04bbabb_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t12_04bbabb_pPos m9t12_04bbabb_pNeg m9t12_04bbabb_pPosCol m9t12_04bbabb_pNegCol
      4135 4136 11249 11250 8000 5 48 1 1740 256 1716 256 m9t12_04bbabb_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od5_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t12_04bbabb_od5_g0 :
    OnRect 4135 4136 11249 11250 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t12_04bbabb_alpha 48 1 5
        1716 256 1740 256) :=
  m9t12_04bbabb_gOddSeg 5 1716 256 (by decide) 1740 256 (by decide)
    m9t12_04bbabb_od5_g0_boxes rfl m9t12_04bbabb_od5_g0_ok

private theorem m9t12_04bbabb_od6_g0_0 :
    m9t12_04bbabb_odBoxOk 6
      ⟨4185, 4190, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od6_g0_1 :
    m9t12_04bbabb_odBoxOk 6
      ⟨4190, 4195, 512, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od6_g0_2 :
    m9t12_04bbabb_odBoxOk 6
      ⟨4195, 4200, 512, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od6_g0_3 :
    m9t12_04bbabb_odBoxOk 6
      ⟨4200, 4205, 512, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od6_g0_4 :
    m9t12_04bbabb_odBoxOk 6
      ⟨4205, 4210, 512, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od6_g0_5 :
    m9t12_04bbabb_odBoxOk 6
      ⟨4210, 4215, 512, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od6_g0_6 :
    m9t12_04bbabb_odBoxOk 6
      ⟨4215, 4220, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od6_g0_7 :
    m9t12_04bbabb_odBoxOk 6
      ⟨4220, 4225, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t12_04bbabb_od6_g0_boxes : List OddFastBox :=
  [⟨4185, 4190, 512, 40, 12, 1, false⟩, ⟨4190, 4195, 512, 40, 13, 1, false⟩,
   ⟨4195, 4200, 512, 40, 13, 1, false⟩, ⟨4200, 4205, 512, 40, 13, 1, false⟩,
   ⟨4205, 4210, 512, 40, 13, 1, false⟩, ⟨4210, 4215, 512, 40, 13, 1, false⟩,
   ⟨4215, 4220, 512, 40, 12, 1, false⟩, ⟨4220, 4225, 512, 40, 12, 1, false⟩]
private theorem m9t12_04bbabb_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t12_04bbabb_pPos m9t12_04bbabb_pNeg m9t12_04bbabb_pPosCol m9t12_04bbabb_pNegCol
      4135 4136 11249 11250 8000 6 48 1 4225 512 4185 512 m9t12_04bbabb_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od6_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_04bbabb_od6_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t12_04bbabb_od6_g0 :
    OnRect 4135 4136 11249 11250 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t12_04bbabb_alpha 48 1 6
        4185 512 4225 512) :=
  m9t12_04bbabb_gOddSeg 6 4185 512 (by decide) 4225 512 (by decide)
    m9t12_04bbabb_od6_g0_boxes rfl m9t12_04bbabb_od6_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
