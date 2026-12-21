/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1206Core

/-!
# Tile-level gap boxes for `m9t12_06` (windows the parent `pcp030` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m9t12_06_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m9t12_06_m11 m9t12_06_m12 m9t12_06_m22
      m9t12_06_m11Col m9t12_06_m12Col m9t12_06_m22Col
      m9t12_06_hsI m9t12_06_hσI m9t12_06_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1032 1034 2814 2815 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t12_06_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t12_06_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m9t12_06_m11 m9t12_06_m12 m9t12_06_m22
    m9t12_06_m11Col m9t12_06_m12Col m9t12_06_m22Col
    (by decide) (by decide) (by decide) m9t12_06_mat_ok
    m9t12_06_m11Col_ok m9t12_06_m12Col_ok m9t12_06_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m9t12_06_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m9t12_06_pPos m9t12_06_pNeg
      m9t12_06_pPosCol m9t12_06_pNegCol
      1032 1034 2814 2815 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1032 1034 2814 2815 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t12_06_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m9t12_06_δ0I.Mem s35_scale
      (((2814 + 2815 - (1032 + 1034) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m9t12_06_hδI.Mem s35_scale
      (((2815 - 2814 + (1034 - 1032) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t12_06_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t12_06_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m9t12_06_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m9t12_06_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t12_06_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m9t12_06_psi_ok
    m9t12_06_pPosCol_ok m9t12_06_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m9t12_06_od1_g0_0 :
    m9t12_06_odBoxOk 1
      ⟨819, 826, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od1_g0_1 :
    m9t12_06_odBoxOk 1
      ⟨826, 833, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od1_g0_2 :
    m9t12_06_odBoxOk 1
      ⟨833, 840, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od1_g0_3 :
    m9t12_06_odBoxOk 1
      ⟨840, 847, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t12_06_od1_g0_boxes : List OddFastBox :=
  [⟨819, 826, 256, 45, 14, 1, false⟩, ⟨826, 833, 256, 45, 14, 1, false⟩,
   ⟨833, 840, 256, 45, 14, 1, false⟩, ⟨840, 847, 256, 45, 13, 1, false⟩]
private theorem m9t12_06_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t12_06_pPos m9t12_06_pNeg m9t12_06_pPosCol m9t12_06_pNegCol
      1032 1034 2814 2815 2000 1 48 1 847 256 819 256 m9t12_06_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od1_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od1_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od1_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m9t12_06_od1_g0 :
    OnRect 1032 1034 2814 2815 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t12_06_alpha 48 1 1
        819 256 847 256) :=
  m9t12_06_gOddSeg 1 819 256 (by decide) 847 256 (by decide)
    m9t12_06_od1_g0_boxes rfl m9t12_06_od1_g0_ok

private theorem m9t12_06_od2_g0_0 :
    m9t12_06_odBoxOk 2
      ⟨8146, 8185, 2048, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_1 :
    m9t12_06_odBoxOk 2
      ⟨8185, 8224, 2048, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_2 :
    m9t12_06_odBoxOk 2
      ⟨8224, 8263, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_3 :
    m9t12_06_odBoxOk 2
      ⟨8263, 8302, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_4 :
    m9t12_06_odBoxOk 2
      ⟨8302, 8341, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_5 :
    m9t12_06_odBoxOk 2
      ⟨16682, 16721, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_6 :
    m9t12_06_odBoxOk 2
      ⟨16721, 16760, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_7 :
    m9t12_06_odBoxOk 2
      ⟨16760, 16799, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_8 :
    m9t12_06_odBoxOk 2
      ⟨16799, 16838, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_9 :
    m9t12_06_odBoxOk 2
      ⟨16838, 16877, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_10 :
    m9t12_06_odBoxOk 2
      ⟨16877, 16916, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_11 :
    m9t12_06_odBoxOk 2
      ⟨16916, 16955, 4096, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_12 :
    m9t12_06_odBoxOk 2
      ⟨16955, 16994, 4096, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_13 :
    m9t12_06_odBoxOk 2
      ⟨16994, 17033, 4096, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_14 :
    m9t12_06_odBoxOk 2
      ⟨17033, 17072, 4096, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_15 :
    m9t12_06_odBoxOk 2
      ⟨17072, 17111, 4096, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_16 :
    m9t12_06_odBoxOk 2
      ⟨17111, 17150, 4096, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_17 :
    m9t12_06_odBoxOk 2
      ⟨17150, 17189, 4096, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_18 :
    m9t12_06_odBoxOk 2
      ⟨17189, 17228, 4096, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_19 :
    m9t12_06_odBoxOk 2
      ⟨17228, 17267, 4096, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_20 :
    m9t12_06_odBoxOk 2
      ⟨17267, 17306, 4096, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_21 :
    m9t12_06_odBoxOk 2
      ⟨17306, 17345, 4096, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_22 :
    m9t12_06_odBoxOk 2
      ⟨17345, 17384, 4096, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_23 :
    m9t12_06_odBoxOk 2
      ⟨17384, 17423, 4096, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_24 :
    m9t12_06_odBoxOk 2
      ⟨17423, 17462, 4096, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_25 :
    m9t12_06_odBoxOk 2
      ⟨17462, 17501, 4096, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_26 :
    m9t12_06_odBoxOk 2
      ⟨17501, 17540, 4096, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_27 :
    m9t12_06_odBoxOk 2
      ⟨17540, 17579, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_28 :
    m9t12_06_odBoxOk 2
      ⟨17579, 17618, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_29 :
    m9t12_06_odBoxOk 2
      ⟨17618, 17657, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_30 :
    m9t12_06_odBoxOk 2
      ⟨17657, 17696, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_31 :
    m9t12_06_odBoxOk 2
      ⟨17696, 17735, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_32 :
    m9t12_06_odBoxOk 2
      ⟨17735, 17774, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_33 :
    m9t12_06_odBoxOk 2
      ⟨17774, 17813, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_34 :
    m9t12_06_odBoxOk 2
      ⟨17813, 17852, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_35 :
    m9t12_06_odBoxOk 2
      ⟨8926, 8965, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_36 :
    m9t12_06_odBoxOk 2
      ⟨8965, 9004, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_37 :
    m9t12_06_odBoxOk 2
      ⟨9004, 9043, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_38 :
    m9t12_06_odBoxOk 2
      ⟨9043, 9082, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_39 :
    m9t12_06_odBoxOk 2
      ⟨9082, 9121, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_40 :
    m9t12_06_odBoxOk 2
      ⟨9121, 9160, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_41 :
    m9t12_06_odBoxOk 2
      ⟨9160, 9199, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_42 :
    m9t12_06_odBoxOk 2
      ⟨9199, 9238, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_43 :
    m9t12_06_odBoxOk 2
      ⟨9238, 9277, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_44 :
    m9t12_06_odBoxOk 2
      ⟨9277, 9316, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_45 :
    m9t12_06_odBoxOk 2
      ⟨9316, 9355, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od2_g0_46 :
    m9t12_06_odBoxOk 2
      ⟨9355, 9394, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t12_06_od2_g0_boxes : List OddFastBox :=
  [⟨8146, 8185, 2048, 45, 13, 1, false⟩, ⟨8185, 8224, 2048, 45, 13, 1, false⟩,
   ⟨8224, 8263, 2048, 44, 13, 1, false⟩, ⟨8263, 8302, 2048, 44, 14, 1, false⟩,
   ⟨8302, 8341, 2048, 44, 15, 1, false⟩, ⟨16682, 16721, 4096, 44, 13, 1, false⟩,
   ⟨16721, 16760, 4096, 44, 13, 1, false⟩, ⟨16760, 16799, 4096, 44, 13, 1, false⟩,
   ⟨16799, 16838, 4096, 44, 13, 1, false⟩, ⟨16838, 16877, 4096, 44, 13, 1, false⟩,
   ⟨16877, 16916, 4096, 44, 13, 1, false⟩, ⟨16916, 16955, 4096, 44, 14, 1, false⟩,
   ⟨16955, 16994, 4096, 44, 14, 1, false⟩, ⟨16994, 17033, 4096, 44, 14, 1, false⟩,
   ⟨17033, 17072, 4096, 44, 14, 1, false⟩, ⟨17072, 17111, 4096, 44, 14, 1, false⟩,
   ⟨17111, 17150, 4096, 44, 14, 1, false⟩, ⟨17150, 17189, 4096, 44, 14, 1, false⟩,
   ⟨17189, 17228, 4096, 44, 14, 1, false⟩, ⟨17228, 17267, 4096, 44, 14, 1, false⟩,
   ⟨17267, 17306, 4096, 44, 14, 1, false⟩, ⟨17306, 17345, 4096, 44, 14, 1, false⟩,
   ⟨17345, 17384, 4096, 44, 14, 1, false⟩, ⟨17384, 17423, 4096, 44, 14, 1, false⟩,
   ⟨17423, 17462, 4096, 44, 14, 1, false⟩, ⟨17462, 17501, 4096, 44, 14, 1, false⟩,
   ⟨17501, 17540, 4096, 44, 14, 1, false⟩, ⟨17540, 17579, 4096, 44, 13, 1, false⟩,
   ⟨17579, 17618, 4096, 44, 13, 1, false⟩, ⟨17618, 17657, 4096, 44, 13, 1, false⟩,
   ⟨17657, 17696, 4096, 44, 13, 1, false⟩, ⟨17696, 17735, 4096, 44, 13, 1, false⟩,
   ⟨17735, 17774, 4096, 44, 13, 1, false⟩, ⟨17774, 17813, 4096, 44, 13, 1, false⟩,
   ⟨17813, 17852, 4096, 44, 13, 1, false⟩, ⟨8926, 8965, 2048, 44, 15, 1, false⟩,
   ⟨8965, 9004, 2048, 44, 14, 1, false⟩, ⟨9004, 9043, 2048, 44, 14, 1, false⟩,
   ⟨9043, 9082, 2048, 44, 13, 1, false⟩, ⟨9082, 9121, 2048, 44, 13, 1, false⟩,
   ⟨9121, 9160, 2048, 44, 13, 1, false⟩, ⟨9160, 9199, 2048, 44, 13, 1, false⟩,
   ⟨9199, 9238, 2048, 44, 13, 1, false⟩, ⟨9238, 9277, 2048, 44, 12, 1, false⟩,
   ⟨9277, 9316, 2048, 44, 12, 1, false⟩, ⟨9316, 9355, 2048, 44, 12, 1, false⟩,
   ⟨9355, 9394, 2048, 44, 12, 1, false⟩]
private theorem m9t12_06_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t12_06_pPos m9t12_06_pNeg m9t12_06_pPosCol m9t12_06_pNegCol
      1032 1034 2814 2815 2000 2 48 1 9394 2048 8146 2048 m9t12_06_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od2_g0_46 <|
  checkOddSegFast_nil (by decide)

private theorem m9t12_06_od2_g0 :
    OnRect 1032 1034 2814 2815 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t12_06_alpha 48 1 2
        8146 2048 9394 2048) :=
  m9t12_06_gOddSeg 2 8146 2048 (by decide) 9394 2048 (by decide)
    m9t12_06_od2_g0_boxes rfl m9t12_06_od2_g0_ok

private theorem m9t12_06_od3_g0_0 :
    m9t12_06_odBoxOk 3
      ⟨4721, 4737, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_g0_1 :
    m9t12_06_odBoxOk 3
      ⟨4737, 4745, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_g0_2 :
    m9t12_06_odBoxOk 3
      ⟨4745, 4753, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_g0_3 :
    m9t12_06_odBoxOk 3
      ⟨4753, 4761, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_g0_4 :
    m9t12_06_odBoxOk 3
      ⟨4761, 4769, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_g0_5 :
    m9t12_06_odBoxOk 3
      ⟨4769, 4777, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_g0_6 :
    m9t12_06_odBoxOk 3
      ⟨4777, 4785, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_g0_7 :
    m9t12_06_odBoxOk 3
      ⟨4785, 4793, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_g0_8 :
    m9t12_06_odBoxOk 3
      ⟨4793, 4801, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_g0_9 :
    m9t12_06_odBoxOk 3
      ⟨4801, 4809, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_g0_10 :
    m9t12_06_odBoxOk 3
      ⟨4809, 4825, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_g0_11 :
    m9t12_06_odBoxOk 3
      ⟨4825, 4837, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_g0_12 :
    m9t12_06_odBoxOk 3
      ⟨4837, 4849, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t12_06_od3_g0_boxes : List OddFastBox :=
  [⟨4721, 4737, 1024, 44, 14, 1, false⟩, ⟨4737, 4745, 1024, 44, 13, 1, false⟩,
   ⟨4745, 4753, 1024, 44, 13, 1, false⟩, ⟨4753, 4761, 1024, 44, 13, 1, false⟩,
   ⟨4761, 4769, 1024, 44, 13, 1, false⟩, ⟨4769, 4777, 1024, 44, 13, 1, false⟩,
   ⟨4777, 4785, 1024, 44, 13, 1, false⟩, ⟨4785, 4793, 1024, 44, 13, 1, false⟩,
   ⟨4793, 4801, 1024, 44, 13, 1, false⟩, ⟨4801, 4809, 1024, 44, 13, 1, false⟩,
   ⟨4809, 4825, 1024, 44, 15, 1, false⟩, ⟨4825, 4837, 1024, 44, 13, 1, false⟩,
   ⟨4837, 4849, 1024, 44, 12, 1, false⟩]
private theorem m9t12_06_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t12_06_pPos m9t12_06_pNeg m9t12_06_pPosCol m9t12_06_pNegCol
      1032 1034 2814 2815 2000 3 48 1 4849 1024 4721 1024 m9t12_06_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od3_g0_12 <|
  checkOddSegFast_nil (by decide)

private theorem m9t12_06_od3_g0 :
    OnRect 1032 1034 2814 2815 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t12_06_alpha 48 1 3
        4721 1024 4849 1024) :=
  m9t12_06_gOddSeg 3 4721 1024 (by decide) 4849 1024 (by decide)
    m9t12_06_od3_g0_boxes rfl m9t12_06_od3_g0_ok

private theorem m9t12_06_od4_g0_0 :
    m9t12_06_odBoxOk 4
      ⟨12066, 12089, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od4_g0_1 :
    m9t12_06_odBoxOk 4
      ⟨12089, 12112, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od4_g0_2 :
    m9t12_06_odBoxOk 4
      ⟨12112, 12135, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od4_g0_3 :
    m9t12_06_odBoxOk 4
      ⟨12135, 12158, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od4_g0_4 :
    m9t12_06_odBoxOk 4
      ⟨12158, 12181, 2048, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od4_g0_5 :
    m9t12_06_odBoxOk 4
      ⟨12181, 12204, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od4_g0_6 :
    m9t12_06_odBoxOk 4
      ⟨12204, 12227, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od4_g0_7 :
    m9t12_06_odBoxOk 4
      ⟨12227, 12250, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od4_g0_8 :
    m9t12_06_odBoxOk 4
      ⟨12250, 12273, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od4_g0_9 :
    m9t12_06_odBoxOk 4
      ⟨12273, 12296, 2048, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od4_g0_10 :
    m9t12_06_odBoxOk 4
      ⟨12296, 12319, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od4_g0_11 :
    m9t12_06_odBoxOk 4
      ⟨12319, 12342, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od4_g0_12 :
    m9t12_06_odBoxOk 4
      ⟨12342, 12365, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od4_g0_13 :
    m9t12_06_odBoxOk 4
      ⟨12365, 12388, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od4_g0_14 :
    m9t12_06_odBoxOk 4
      ⟨12388, 12411, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od4_g0_15 :
    m9t12_06_odBoxOk 4
      ⟨12411, 12434, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od4_g0_16 :
    m9t12_06_odBoxOk 4
      ⟨12434, 12457, 2048, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od4_g0_17 :
    m9t12_06_odBoxOk 4
      ⟨12457, 12480, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od4_g0_18 :
    m9t12_06_odBoxOk 4
      ⟨12480, 12503, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od4_g0_19 :
    m9t12_06_odBoxOk 4
      ⟨12503, 12526, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od4_g0_20 :
    m9t12_06_odBoxOk 4
      ⟨12526, 12549, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od4_g0_21 :
    m9t12_06_odBoxOk 4
      ⟨12549, 12572, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od4_g0_22 :
    m9t12_06_odBoxOk 4
      ⟨12572, 12595, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od4_g0_23 :
    m9t12_06_odBoxOk 4
      ⟨12595, 12618, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od4_g0_24 :
    m9t12_06_odBoxOk 4
      ⟨12618, 12641, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od4_g0_25 :
    m9t12_06_odBoxOk 4
      ⟨12641, 12664, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od4_g0_26 :
    m9t12_06_odBoxOk 4
      ⟨12664, 12687, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od4_g0_27 :
    m9t12_06_odBoxOk 4
      ⟨12687, 12710, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od4_g0_28 :
    m9t12_06_odBoxOk 4
      ⟨12710, 12733, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od4_g0_29 :
    m9t12_06_odBoxOk 4
      ⟨12733, 12779, 2048, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od4_g0_30 :
    m9t12_06_odBoxOk 4
      ⟨12779, 12802, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private def m9t12_06_od4_g0_boxes : List OddFastBox :=
  [⟨12066, 12089, 2048, 43, 12, 1, false⟩, ⟨12089, 12112, 2048, 43, 12, 1, false⟩,
   ⟨12112, 12135, 2048, 43, 12, 1, false⟩, ⟨12135, 12158, 2048, 43, 12, 1, false⟩,
   ⟨12158, 12181, 2048, 43, 12, 1, false⟩, ⟨12181, 12204, 2048, 43, 13, 1, false⟩,
   ⟨12204, 12227, 2048, 43, 13, 1, false⟩, ⟨12227, 12250, 2048, 43, 13, 1, false⟩,
   ⟨12250, 12273, 2048, 43, 13, 1, false⟩, ⟨12273, 12296, 2048, 43, 13, 1, false⟩,
   ⟨12296, 12319, 2048, 42, 13, 1, false⟩, ⟨12319, 12342, 2048, 42, 13, 1, false⟩,
   ⟨12342, 12365, 2048, 42, 13, 1, false⟩, ⟨12365, 12388, 2048, 42, 13, 1, false⟩,
   ⟨12388, 12411, 2048, 42, 13, 1, false⟩, ⟨12411, 12434, 2048, 42, 13, 1, false⟩,
   ⟨12434, 12457, 2048, 42, 13, 1, false⟩, ⟨12457, 12480, 2048, 42, 12, 1, false⟩,
   ⟨12480, 12503, 2048, 42, 12, 1, false⟩, ⟨12503, 12526, 2048, 42, 12, 1, false⟩,
   ⟨12526, 12549, 2048, 42, 12, 1, false⟩, ⟨12549, 12572, 2048, 42, 12, 1, false⟩,
   ⟨12572, 12595, 2048, 42, 12, 1, false⟩, ⟨12595, 12618, 2048, 42, 12, 1, false⟩,
   ⟨12618, 12641, 2048, 42, 12, 1, false⟩, ⟨12641, 12664, 2048, 42, 12, 1, false⟩,
   ⟨12664, 12687, 2048, 42, 12, 1, false⟩, ⟨12687, 12710, 2048, 42, 12, 1, false⟩,
   ⟨12710, 12733, 2048, 42, 11, 1, false⟩, ⟨12733, 12779, 2048, 42, 16, 1, false⟩,
   ⟨12779, 12802, 2048, 42, 11, 1, false⟩]
private theorem m9t12_06_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t12_06_pPos m9t12_06_pNeg m9t12_06_pPosCol m9t12_06_pNegCol
      1032 1034 2814 2815 2000 4 48 1 12802 2048 12066 2048 m9t12_06_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od4_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od4_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od4_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od4_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od4_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od4_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od4_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od4_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od4_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od4_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od4_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od4_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od4_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od4_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od4_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od4_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od4_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od4_g0_30 <|
  checkOddSegFast_nil (by decide)

private theorem m9t12_06_od4_g0 :
    OnRect 1032 1034 2814 2815 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t12_06_alpha 48 1 4
        12066 2048 12802 2048) :=
  m9t12_06_gOddSeg 4 12066 2048 (by decide) 12802 2048 (by decide)
    m9t12_06_od4_g0_boxes rfl m9t12_06_od4_g0_ok

private theorem m9t12_06_od5_g0_0 :
    m9t12_06_odBoxOk 5
      ⟨1716, 1719, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od5_g0_1 :
    m9t12_06_odBoxOk 5
      ⟨1719, 1722, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od5_g0_2 :
    m9t12_06_odBoxOk 5
      ⟨1722, 1725, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od5_g0_3 :
    m9t12_06_odBoxOk 5
      ⟨1725, 1728, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od5_g0_4 :
    m9t12_06_odBoxOk 5
      ⟨1728, 1731, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od5_g0_5 :
    m9t12_06_odBoxOk 5
      ⟨1731, 1734, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od5_g0_6 :
    m9t12_06_odBoxOk 5
      ⟨1734, 1737, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od5_g0_7 :
    m9t12_06_odBoxOk 5
      ⟨1737, 1740, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t12_06_od5_g0_boxes : List OddFastBox :=
  [⟨1716, 1719, 256, 42, 13, 1, false⟩, ⟨1719, 1722, 256, 42, 13, 1, false⟩,
   ⟨1722, 1725, 256, 42, 13, 1, false⟩, ⟨1725, 1728, 256, 42, 13, 1, false⟩,
   ⟨1728, 1731, 256, 42, 13, 1, false⟩, ⟨1731, 1734, 256, 42, 13, 1, false⟩,
   ⟨1734, 1737, 256, 42, 13, 1, false⟩, ⟨1737, 1740, 256, 42, 12, 1, false⟩]
private theorem m9t12_06_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t12_06_pPos m9t12_06_pNeg m9t12_06_pPosCol m9t12_06_pNegCol
      1032 1034 2814 2815 2000 5 48 1 1740 256 1716 256 m9t12_06_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od5_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t12_06_od5_g0 :
    OnRect 1032 1034 2814 2815 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t12_06_alpha 48 1 5
        1716 256 1740 256) :=
  m9t12_06_gOddSeg 5 1716 256 (by decide) 1740 256 (by decide)
    m9t12_06_od5_g0_boxes rfl m9t12_06_od5_g0_ok

private theorem m9t12_06_od6_g0_0 :
    m9t12_06_odBoxOk 6
      ⟨4185, 4190, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od6_g0_1 :
    m9t12_06_odBoxOk 6
      ⟨4190, 4195, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od6_g0_2 :
    m9t12_06_odBoxOk 6
      ⟨4195, 4200, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od6_g0_3 :
    m9t12_06_odBoxOk 6
      ⟨4200, 4205, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od6_g0_4 :
    m9t12_06_odBoxOk 6
      ⟨4205, 4210, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od6_g0_5 :
    m9t12_06_odBoxOk 6
      ⟨4210, 4215, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od6_g0_6 :
    m9t12_06_odBoxOk 6
      ⟨4215, 4220, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od6_g0_7 :
    m9t12_06_odBoxOk 6
      ⟨4220, 4225, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t12_06_od6_g0_boxes : List OddFastBox :=
  [⟨4185, 4190, 512, 40, 12, 1, false⟩, ⟨4190, 4195, 512, 40, 12, 1, false⟩,
   ⟨4195, 4200, 512, 40, 12, 1, false⟩, ⟨4200, 4205, 512, 40, 12, 1, false⟩,
   ⟨4205, 4210, 512, 40, 12, 1, false⟩, ⟨4210, 4215, 512, 40, 12, 1, false⟩,
   ⟨4215, 4220, 512, 40, 12, 1, false⟩, ⟨4220, 4225, 512, 40, 12, 1, false⟩]
private theorem m9t12_06_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t12_06_pPos m9t12_06_pNeg m9t12_06_pPosCol m9t12_06_pNegCol
      1032 1034 2814 2815 2000 6 48 1 4225 512 4185 512 m9t12_06_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od6_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t12_06_od6_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t12_06_od6_g0 :
    OnRect 1032 1034 2814 2815 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t12_06_alpha 48 1 6
        4185 512 4225 512) :=
  m9t12_06_gOddSeg 6 4185 512 (by decide) 4225 512 (by decide)
    m9t12_06_od6_g0_boxes rfl m9t12_06_od6_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
