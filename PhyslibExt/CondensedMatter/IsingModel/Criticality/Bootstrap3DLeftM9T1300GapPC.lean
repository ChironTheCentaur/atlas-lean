/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1300Core

/-!
# Tile-level gap boxes for `m9t13_00` (windows the parent `pcp036` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m9t13_00_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m9t13_00_m11 m9t13_00_m12 m9t13_00_m22
      m9t13_00_m11Col m9t13_00_m12Col m9t13_00_m22Col
      m9t13_00_hsI m9t13_00_hσI m9t13_00_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1030 1032 2816 2817 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t13_00_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t13_00_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m9t13_00_m11 m9t13_00_m12 m9t13_00_m22
    m9t13_00_m11Col m9t13_00_m12Col m9t13_00_m22Col
    (by decide) (by decide) (by decide) m9t13_00_mat_ok
    m9t13_00_m11Col_ok m9t13_00_m12Col_ok m9t13_00_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m9t13_00_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m9t13_00_pPos m9t13_00_pNeg
      m9t13_00_pPosCol m9t13_00_pNegCol
      1030 1032 2816 2817 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1030 1032 2816 2817 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t13_00_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m9t13_00_δ0I.Mem s35_scale
      (((2816 + 2817 - (1030 + 1032) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m9t13_00_hδI.Mem s35_scale
      (((2817 - 2816 + (1032 - 1030) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t13_00_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t13_00_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m9t13_00_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m9t13_00_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t13_00_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m9t13_00_psi_ok
    m9t13_00_pPosCol_ok m9t13_00_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m9t13_00_od1_g0_0 :
    m9t13_00_odBoxOk 1
      ⟨3233, 3261, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od1_g0_1 :
    m9t13_00_odBoxOk 1
      ⟨3261, 3289, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od1_g0_2 :
    m9t13_00_odBoxOk 1
      ⟨3289, 3317, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od1_g0_3 :
    m9t13_00_odBoxOk 1
      ⟨3317, 3345, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t13_00_od1_g0_boxes : List OddFastBox :=
  [⟨3233, 3261, 1024, 45, 13, 1, false⟩, ⟨3261, 3289, 1024, 45, 13, 1, false⟩,
   ⟨3289, 3317, 1024, 45, 13, 1, false⟩, ⟨3317, 3345, 1024, 45, 13, 1, false⟩]
private theorem m9t13_00_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t13_00_pPos m9t13_00_pNeg m9t13_00_pPosCol m9t13_00_pNegCol
      1030 1032 2816 2817 2000 1 48 1 3345 1024 3233 1024 m9t13_00_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od1_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od1_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od1_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m9t13_00_od1_g0 :
    OnRect 1030 1032 2816 2817 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t13_00_alpha 48 1 1
        3233 1024 3345 1024) :=
  m9t13_00_gOddSeg 1 3233 1024 (by decide) 3345 1024 (by decide)
    m9t13_00_od1_g0_boxes rfl m9t13_00_od1_g0_ok

private theorem m9t13_00_od2_g0_0 :
    m9t13_00_odBoxOk 2
      ⟨4182, 4201, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od2_g0_1 :
    m9t13_00_odBoxOk 2
      ⟨4201, 4220, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od2_g0_2 :
    m9t13_00_odBoxOk 2
      ⟨4220, 4239, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od2_g0_3 :
    m9t13_00_odBoxOk 2
      ⟨4239, 4258, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od2_g0_4 :
    m9t13_00_odBoxOk 2
      ⟨4258, 4277, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od2_g0_5 :
    m9t13_00_odBoxOk 2
      ⟨4277, 4296, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od2_g0_6 :
    m9t13_00_odBoxOk 2
      ⟨4296, 4315, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od2_g0_7 :
    m9t13_00_odBoxOk 2
      ⟨4315, 4334, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od2_g0_8 :
    m9t13_00_odBoxOk 2
      ⟨4334, 4353, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od2_g0_9 :
    m9t13_00_odBoxOk 2
      ⟨4353, 4372, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od2_g0_10 :
    m9t13_00_odBoxOk 2
      ⟨4372, 4391, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od2_g0_11 :
    m9t13_00_odBoxOk 2
      ⟨4391, 4410, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od2_g0_12 :
    m9t13_00_odBoxOk 2
      ⟨4410, 4429, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od2_g0_13 :
    m9t13_00_odBoxOk 2
      ⟨4429, 4448, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od2_g0_14 :
    m9t13_00_odBoxOk 2
      ⟨4448, 4467, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od2_g0_15 :
    m9t13_00_odBoxOk 2
      ⟨4467, 4486, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t13_00_od2_g0_boxes : List OddFastBox :=
  [⟨4182, 4201, 1024, 44, 12, 1, false⟩, ⟨4201, 4220, 1024, 44, 13, 1, false⟩,
   ⟨4220, 4239, 1024, 44, 13, 1, false⟩, ⟨4239, 4258, 1024, 44, 13, 1, false⟩,
   ⟨4258, 4277, 1024, 44, 14, 1, false⟩, ⟨4277, 4296, 1024, 44, 14, 1, false⟩,
   ⟨4296, 4315, 1024, 44, 15, 1, false⟩, ⟨4315, 4334, 1024, 44, 15, 1, false⟩,
   ⟨4334, 4353, 1024, 44, 15, 1, false⟩, ⟨4353, 4372, 1024, 44, 14, 1, false⟩,
   ⟨4372, 4391, 1024, 44, 14, 1, false⟩, ⟨4391, 4410, 1024, 44, 13, 1, false⟩,
   ⟨4410, 4429, 1024, 44, 13, 1, false⟩, ⟨4429, 4448, 1024, 44, 13, 1, false⟩,
   ⟨4448, 4467, 1024, 44, 12, 1, false⟩, ⟨4467, 4486, 1024, 44, 12, 1, false⟩]
private theorem m9t13_00_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t13_00_pPos m9t13_00_pNeg m9t13_00_pPosCol m9t13_00_pNegCol
      1030 1032 2816 2817 2000 2 48 1 4486 1024 4182 1024 m9t13_00_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od2_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem m9t13_00_od2_g0 :
    OnRect 1030 1032 2816 2817 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t13_00_alpha 48 1 2
        4182 1024 4486 1024) :=
  m9t13_00_gOddSeg 2 4182 1024 (by decide) 4486 1024 (by decide)
    m9t13_00_od2_g0_boxes rfl m9t13_00_od2_g0_ok

private theorem m9t13_00_od3_g0_0 :
    m9t13_00_odBoxOk 3
      ⟨1180, 1185, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_g0_1 :
    m9t13_00_odBoxOk 3
      ⟨1185, 1190, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_g0_2 :
    m9t13_00_odBoxOk 3
      ⟨1190, 1195, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_g0_3 :
    m9t13_00_odBoxOk 3
      ⟨1195, 1200, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_g0_4 :
    m9t13_00_odBoxOk 3
      ⟨1200, 1205, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_g0_5 :
    m9t13_00_odBoxOk 3
      ⟨1205, 1210, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_g0_6 :
    m9t13_00_odBoxOk 3
      ⟨1210, 1215, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_g0_7 :
    m9t13_00_odBoxOk 3
      ⟨1215, 1220, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t13_00_od3_g0_boxes : List OddFastBox :=
  [⟨1180, 1185, 256, 44, 13, 1, false⟩, ⟨1185, 1190, 256, 44, 13, 1, false⟩,
   ⟨1190, 1195, 256, 44, 14, 1, false⟩, ⟨1195, 1200, 256, 44, 14, 1, false⟩,
   ⟨1200, 1205, 256, 44, 13, 1, false⟩, ⟨1205, 1210, 256, 44, 13, 1, false⟩,
   ⟨1210, 1215, 256, 44, 12, 1, false⟩, ⟨1215, 1220, 256, 44, 12, 1, false⟩]
private theorem m9t13_00_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t13_00_pPos m9t13_00_pNeg m9t13_00_pPosCol m9t13_00_pNegCol
      1030 1032 2816 2817 2000 3 48 1 1220 256 1180 256 m9t13_00_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od3_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t13_00_od3_g0 :
    OnRect 1030 1032 2816 2817 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t13_00_alpha 48 1 3
        1180 256 1220 256) :=
  m9t13_00_gOddSeg 3 1180 256 (by decide) 1220 256 (by decide)
    m9t13_00_od3_g0_boxes rfl m9t13_00_od3_g0_ok

private theorem m9t13_00_od4_g0_0 :
    m9t13_00_odBoxOk 4
      ⟨3007, 3022, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od4_g0_1 :
    m9t13_00_odBoxOk 4
      ⟨6044, 6059, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od4_g0_2 :
    m9t13_00_odBoxOk 4
      ⟨6059, 6074, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od4_g0_3 :
    m9t13_00_odBoxOk 4
      ⟨6074, 6089, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od4_g0_4 :
    m9t13_00_odBoxOk 4
      ⟨6089, 6104, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od4_g0_5 :
    m9t13_00_odBoxOk 4
      ⟨6104, 6119, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od4_g0_6 :
    m9t13_00_odBoxOk 4
      ⟨6119, 6134, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od4_g0_7 :
    m9t13_00_odBoxOk 4
      ⟨6134, 6149, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od4_g0_8 :
    m9t13_00_odBoxOk 4
      ⟨6149, 6164, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od4_g0_9 :
    m9t13_00_odBoxOk 4
      ⟨6164, 6179, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od4_g0_10 :
    m9t13_00_odBoxOk 4
      ⟨6179, 6194, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od4_g0_11 :
    m9t13_00_odBoxOk 4
      ⟨6194, 6209, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od4_g0_12 :
    m9t13_00_odBoxOk 4
      ⟨6209, 6224, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od4_g0_13 :
    m9t13_00_odBoxOk 4
      ⟨6224, 6239, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od4_g0_14 :
    m9t13_00_odBoxOk 4
      ⟨6239, 6254, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od4_g0_15 :
    m9t13_00_odBoxOk 4
      ⟨6254, 6269, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od4_g0_16 :
    m9t13_00_odBoxOk 4
      ⟨6269, 6284, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od4_g0_17 :
    m9t13_00_odBoxOk 4
      ⟨6284, 6299, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od4_g0_18 :
    m9t13_00_odBoxOk 4
      ⟨6299, 6314, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od4_g0_19 :
    m9t13_00_odBoxOk 4
      ⟨6314, 6329, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od4_g0_20 :
    m9t13_00_odBoxOk 4
      ⟨6329, 6344, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od4_g0_21 :
    m9t13_00_odBoxOk 4
      ⟨6344, 6359, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od4_g0_22 :
    m9t13_00_odBoxOk 4
      ⟨6359, 6374, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od4_g0_23 :
    m9t13_00_odBoxOk 4
      ⟨6374, 6389, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od4_g0_24 :
    m9t13_00_odBoxOk 4
      ⟨6389, 6419, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od4_g0_25 :
    m9t13_00_odBoxOk 4
      ⟨6419, 6449, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od4_g0_26 :
    m9t13_00_odBoxOk 4
      ⟨12898, 12943, 2048, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od4_g0_27 :
    m9t13_00_odBoxOk 4
      ⟨12943, 12988, 2048, 42, 11, 1, false⟩ = true := by
  decide +kernel
private def m9t13_00_od4_g0_boxes : List OddFastBox :=
  [⟨3007, 3022, 512, 43, 15, 1, false⟩, ⟨6044, 6059, 1024, 43, 11, 1, false⟩,
   ⟨6059, 6074, 1024, 43, 11, 1, false⟩, ⟨6074, 6089, 1024, 43, 11, 1, false⟩,
   ⟨6089, 6104, 1024, 43, 11, 1, false⟩, ⟨6104, 6119, 1024, 43, 11, 1, false⟩,
   ⟨6119, 6134, 1024, 43, 11, 1, false⟩, ⟨6134, 6149, 1024, 43, 11, 1, false⟩,
   ⟨6149, 6164, 1024, 42, 11, 1, false⟩, ⟨6164, 6179, 1024, 42, 11, 1, false⟩,
   ⟨6179, 6194, 1024, 42, 11, 1, false⟩, ⟨6194, 6209, 1024, 42, 11, 1, false⟩,
   ⟨6209, 6224, 1024, 42, 11, 1, false⟩, ⟨6224, 6239, 1024, 42, 11, 1, false⟩,
   ⟨6239, 6254, 1024, 42, 11, 1, false⟩, ⟨6254, 6269, 1024, 42, 11, 1, false⟩,
   ⟨6269, 6284, 1024, 42, 11, 1, false⟩, ⟨6284, 6299, 1024, 42, 11, 1, false⟩,
   ⟨6299, 6314, 1024, 42, 11, 1, false⟩, ⟨6314, 6329, 1024, 42, 11, 1, false⟩,
   ⟨6329, 6344, 1024, 42, 11, 1, false⟩, ⟨6344, 6359, 1024, 42, 11, 1, false⟩,
   ⟨6359, 6374, 1024, 42, 11, 1, false⟩, ⟨6374, 6389, 1024, 42, 11, 1, false⟩,
   ⟨6389, 6419, 1024, 42, 15, 1, false⟩, ⟨6419, 6449, 1024, 42, 14, 1, false⟩,
   ⟨12898, 12943, 2048, 42, 12, 1, false⟩, ⟨12943, 12988, 2048, 42, 11, 1, false⟩]
private theorem m9t13_00_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t13_00_pPos m9t13_00_pNeg m9t13_00_pPosCol m9t13_00_pNegCol
      1030 1032 2816 2817 2000 4 48 1 12988 2048 3007 512 m9t13_00_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od4_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od4_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od4_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od4_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od4_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od4_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od4_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od4_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od4_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od4_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od4_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od4_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od4_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od4_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od4_g0_27 <|
  checkOddSegFast_nil (by decide)

private theorem m9t13_00_od4_g0 :
    OnRect 1030 1032 2816 2817 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t13_00_alpha 48 1 4
        3007 512 12988 2048) :=
  m9t13_00_gOddSeg 4 3007 512 (by decide) 12988 2048 (by decide)
    m9t13_00_od4_g0_boxes rfl m9t13_00_od4_g0_ok

private theorem m9t13_00_od6_g0_0 :
    m9t13_00_odBoxOk 6
      ⟨4199, 4207, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od6_g0_1 :
    m9t13_00_odBoxOk 6
      ⟨4207, 4215, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private def m9t13_00_od6_g0_boxes : List OddFastBox :=
  [⟨4199, 4207, 512, 40, 11, 1, false⟩, ⟨4207, 4215, 512, 40, 11, 1, false⟩]
private theorem m9t13_00_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t13_00_pPos m9t13_00_pNeg m9t13_00_pPosCol m9t13_00_pNegCol
      1030 1032 2816 2817 2000 6 48 1 4215 512 4199 512 m9t13_00_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_00_od6_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m9t13_00_od6_g0 :
    OnRect 1030 1032 2816 2817 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t13_00_alpha 48 1 6
        4199 512 4215 512) :=
  m9t13_00_gOddSeg 6 4199 512 (by decide) 4215 512 (by decide)
    m9t13_00_od6_g0_boxes rfl m9t13_00_od6_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
