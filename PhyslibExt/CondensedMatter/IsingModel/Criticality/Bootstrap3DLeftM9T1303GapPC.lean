/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1303Core

/-!
# Tile-level gap boxes for `m9t13_03` (windows the parent `pcp036` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m9t13_03_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m9t13_03_m11 m9t13_03_m12 m9t13_03_m22
      m9t13_03_m11Col m9t13_03_m12Col m9t13_03_m22Col
      m9t13_03_hsI m9t13_03_hσI m9t13_03_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1030 1032 2819 2820 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t13_03_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t13_03_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m9t13_03_m11 m9t13_03_m12 m9t13_03_m22
    m9t13_03_m11Col m9t13_03_m12Col m9t13_03_m22Col
    (by decide) (by decide) (by decide) m9t13_03_mat_ok
    m9t13_03_m11Col_ok m9t13_03_m12Col_ok m9t13_03_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m9t13_03_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m9t13_03_pPos m9t13_03_pNeg
      m9t13_03_pPosCol m9t13_03_pNegCol
      1030 1032 2819 2820 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1030 1032 2819 2820 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t13_03_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m9t13_03_δ0I.Mem s35_scale
      (((2819 + 2820 - (1030 + 1032) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m9t13_03_hδI.Mem s35_scale
      (((2820 - 2819 + (1032 - 1030) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t13_03_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t13_03_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m9t13_03_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m9t13_03_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t13_03_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m9t13_03_psi_ok
    m9t13_03_pPosCol_ok m9t13_03_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m9t13_03_od1_g0_0 :
    m9t13_03_odBoxOk 1
      ⟨3233, 3261, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od1_g0_1 :
    m9t13_03_odBoxOk 1
      ⟨3261, 3289, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od1_g0_2 :
    m9t13_03_odBoxOk 1
      ⟨3289, 3317, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od1_g0_3 :
    m9t13_03_odBoxOk 1
      ⟨3317, 3345, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t13_03_od1_g0_boxes : List OddFastBox :=
  [⟨3233, 3261, 1024, 45, 12, 1, false⟩, ⟨3261, 3289, 1024, 45, 12, 1, false⟩,
   ⟨3289, 3317, 1024, 45, 12, 1, false⟩, ⟨3317, 3345, 1024, 45, 12, 1, false⟩]
private theorem m9t13_03_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t13_03_pPos m9t13_03_pNeg m9t13_03_pPosCol m9t13_03_pNegCol
      1030 1032 2819 2820 2000 1 48 1 3345 1024 3233 1024 m9t13_03_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od1_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od1_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od1_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m9t13_03_od1_g0 :
    OnRect 1030 1032 2819 2820 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t13_03_alpha 48 1 1
        3233 1024 3345 1024) :=
  m9t13_03_gOddSeg 1 3233 1024 (by decide) 3345 1024 (by decide)
    m9t13_03_od1_g0_boxes rfl m9t13_03_od1_g0_ok

private theorem m9t13_03_od2_g0_0 :
    m9t13_03_odBoxOk 2
      ⟨4182, 4201, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od2_g0_1 :
    m9t13_03_odBoxOk 2
      ⟨4201, 4220, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od2_g0_2 :
    m9t13_03_odBoxOk 2
      ⟨4220, 4239, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od2_g0_3 :
    m9t13_03_odBoxOk 2
      ⟨4239, 4258, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od2_g0_4 :
    m9t13_03_odBoxOk 2
      ⟨4258, 4277, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od2_g0_5 :
    m9t13_03_odBoxOk 2
      ⟨4277, 4296, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od2_g0_6 :
    m9t13_03_odBoxOk 2
      ⟨4296, 4315, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od2_g0_7 :
    m9t13_03_odBoxOk 2
      ⟨4315, 4334, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od2_g0_8 :
    m9t13_03_odBoxOk 2
      ⟨4334, 4353, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od2_g0_9 :
    m9t13_03_odBoxOk 2
      ⟨4353, 4372, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od2_g0_10 :
    m9t13_03_odBoxOk 2
      ⟨4372, 4391, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od2_g0_11 :
    m9t13_03_odBoxOk 2
      ⟨4391, 4410, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od2_g0_12 :
    m9t13_03_odBoxOk 2
      ⟨4410, 4429, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od2_g0_13 :
    m9t13_03_odBoxOk 2
      ⟨4429, 4448, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od2_g0_14 :
    m9t13_03_odBoxOk 2
      ⟨4448, 4467, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od2_g0_15 :
    m9t13_03_odBoxOk 2
      ⟨4467, 4486, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t13_03_od2_g0_boxes : List OddFastBox :=
  [⟨4182, 4201, 1024, 44, 12, 1, false⟩, ⟨4201, 4220, 1024, 44, 12, 1, false⟩,
   ⟨4220, 4239, 1024, 44, 13, 1, false⟩, ⟨4239, 4258, 1024, 44, 13, 1, false⟩,
   ⟨4258, 4277, 1024, 44, 13, 1, false⟩, ⟨4277, 4296, 1024, 44, 13, 1, false⟩,
   ⟨4296, 4315, 1024, 44, 13, 1, false⟩, ⟨4315, 4334, 1024, 44, 13, 1, false⟩,
   ⟨4334, 4353, 1024, 44, 13, 1, false⟩, ⟨4353, 4372, 1024, 44, 13, 1, false⟩,
   ⟨4372, 4391, 1024, 44, 13, 1, false⟩, ⟨4391, 4410, 1024, 44, 13, 1, false⟩,
   ⟨4410, 4429, 1024, 44, 13, 1, false⟩, ⟨4429, 4448, 1024, 44, 12, 1, false⟩,
   ⟨4448, 4467, 1024, 44, 12, 1, false⟩, ⟨4467, 4486, 1024, 44, 12, 1, false⟩]
private theorem m9t13_03_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t13_03_pPos m9t13_03_pNeg m9t13_03_pPosCol m9t13_03_pNegCol
      1030 1032 2819 2820 2000 2 48 1 4486 1024 4182 1024 m9t13_03_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od2_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem m9t13_03_od2_g0 :
    OnRect 1030 1032 2819 2820 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t13_03_alpha 48 1 2
        4182 1024 4486 1024) :=
  m9t13_03_gOddSeg 2 4182 1024 (by decide) 4486 1024 (by decide)
    m9t13_03_od2_g0_boxes rfl m9t13_03_od2_g0_ok

private theorem m9t13_03_od3_g0_0 :
    m9t13_03_odBoxOk 3
      ⟨1180, 1185, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od3_g0_1 :
    m9t13_03_odBoxOk 3
      ⟨1185, 1190, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od3_g0_2 :
    m9t13_03_odBoxOk 3
      ⟨1190, 1195, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od3_g0_3 :
    m9t13_03_odBoxOk 3
      ⟨1195, 1200, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od3_g0_4 :
    m9t13_03_odBoxOk 3
      ⟨1200, 1205, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od3_g0_5 :
    m9t13_03_odBoxOk 3
      ⟨1205, 1210, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od3_g0_6 :
    m9t13_03_odBoxOk 3
      ⟨1210, 1215, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od3_g0_7 :
    m9t13_03_odBoxOk 3
      ⟨1215, 1220, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t13_03_od3_g0_boxes : List OddFastBox :=
  [⟨1180, 1185, 256, 44, 13, 1, false⟩, ⟨1185, 1190, 256, 44, 14, 1, false⟩,
   ⟨1190, 1195, 256, 44, 14, 1, false⟩, ⟨1195, 1200, 256, 44, 14, 1, false⟩,
   ⟨1200, 1205, 256, 44, 14, 1, false⟩, ⟨1205, 1210, 256, 44, 13, 1, false⟩,
   ⟨1210, 1215, 256, 44, 13, 1, false⟩, ⟨1215, 1220, 256, 44, 12, 1, false⟩]
private theorem m9t13_03_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t13_03_pPos m9t13_03_pNeg m9t13_03_pPosCol m9t13_03_pNegCol
      1030 1032 2819 2820 2000 3 48 1 1220 256 1180 256 m9t13_03_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od3_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t13_03_od3_g0 :
    OnRect 1030 1032 2819 2820 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t13_03_alpha 48 1 3
        1180 256 1220 256) :=
  m9t13_03_gOddSeg 3 1180 256 (by decide) 1220 256 (by decide)
    m9t13_03_od3_g0_boxes rfl m9t13_03_od3_g0_ok

private theorem m9t13_03_od4_g0_0 :
    m9t13_03_odBoxOk 4
      ⟨3007, 3022, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od4_g0_1 :
    m9t13_03_odBoxOk 4
      ⟨3022, 3037, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od4_g0_2 :
    m9t13_03_odBoxOk 4
      ⟨3037, 3052, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od4_g0_3 :
    m9t13_03_odBoxOk 4
      ⟨6104, 6119, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od4_g0_4 :
    m9t13_03_odBoxOk 4
      ⟨6119, 6134, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od4_g0_5 :
    m9t13_03_odBoxOk 4
      ⟨6134, 6149, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od4_g0_6 :
    m9t13_03_odBoxOk 4
      ⟨6149, 6164, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od4_g0_7 :
    m9t13_03_odBoxOk 4
      ⟨6164, 6179, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od4_g0_8 :
    m9t13_03_odBoxOk 4
      ⟨6179, 6194, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od4_g0_9 :
    m9t13_03_odBoxOk 4
      ⟨3097, 3112, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od4_g0_10 :
    m9t13_03_odBoxOk 4
      ⟨3112, 3127, 512, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od4_g0_11 :
    m9t13_03_odBoxOk 4
      ⟨3127, 3142, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od4_g0_12 :
    m9t13_03_odBoxOk 4
      ⟨3142, 3157, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od4_g0_13 :
    m9t13_03_odBoxOk 4
      ⟨3157, 3172, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od4_g0_14 :
    m9t13_03_odBoxOk 4
      ⟨3172, 3187, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od4_g0_15 :
    m9t13_03_odBoxOk 4
      ⟨3187, 3202, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od4_g0_16 :
    m9t13_03_odBoxOk 4
      ⟨3202, 3217, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od4_g0_17 :
    m9t13_03_odBoxOk 4
      ⟨3217, 3232, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od4_g0_18 :
    m9t13_03_odBoxOk 4
      ⟨3232, 3247, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t13_03_od4_g0_boxes : List OddFastBox :=
  [⟨3007, 3022, 512, 43, 14, 1, false⟩, ⟨3022, 3037, 512, 43, 14, 1, false⟩,
   ⟨3037, 3052, 512, 43, 15, 1, false⟩, ⟨6104, 6119, 1024, 43, 11, 1, false⟩,
   ⟨6119, 6134, 1024, 43, 11, 1, false⟩, ⟨6134, 6149, 1024, 43, 11, 1, false⟩,
   ⟨6149, 6164, 1024, 42, 11, 1, false⟩, ⟨6164, 6179, 1024, 42, 11, 1, false⟩,
   ⟨6179, 6194, 1024, 42, 11, 1, false⟩, ⟨3097, 3112, 512, 42, 15, 1, false⟩,
   ⟨3112, 3127, 512, 42, 15, 1, false⟩, ⟨3127, 3142, 512, 42, 14, 1, false⟩,
   ⟨3142, 3157, 512, 42, 14, 1, false⟩, ⟨3157, 3172, 512, 42, 13, 1, false⟩,
   ⟨3172, 3187, 512, 42, 13, 1, false⟩, ⟨3187, 3202, 512, 42, 13, 1, false⟩,
   ⟨3202, 3217, 512, 42, 13, 1, false⟩, ⟨3217, 3232, 512, 42, 13, 1, false⟩,
   ⟨3232, 3247, 512, 42, 13, 1, false⟩]
private theorem m9t13_03_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t13_03_pPos m9t13_03_pNeg m9t13_03_pPosCol m9t13_03_pNegCol
      1030 1032 2819 2820 2000 4 48 1 3247 512 3007 512 m9t13_03_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od4_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od4_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od4_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od4_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od4_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od4_g0_18 <|
  checkOddSegFast_nil (by decide)

private theorem m9t13_03_od4_g0 :
    OnRect 1030 1032 2819 2820 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t13_03_alpha 48 1 4
        3007 512 3247 512) :=
  m9t13_03_gOddSeg 4 3007 512 (by decide) 3247 512 (by decide)
    m9t13_03_od4_g0_boxes rfl m9t13_03_od4_g0_ok

private theorem m9t13_03_od6_g0_0 :
    m9t13_03_odBoxOk 6
      ⟨4199, 4207, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_03_od6_g0_1 :
    m9t13_03_odBoxOk 6
      ⟨4207, 4215, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
private def m9t13_03_od6_g0_boxes : List OddFastBox :=
  [⟨4199, 4207, 512, 40, 11, 1, false⟩, ⟨4207, 4215, 512, 40, 11, 1, false⟩]
private theorem m9t13_03_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t13_03_pPos m9t13_03_pNeg m9t13_03_pPosCol m9t13_03_pNegCol
      1030 1032 2819 2820 2000 6 48 1 4215 512 4199 512 m9t13_03_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_03_od6_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m9t13_03_od6_g0 :
    OnRect 1030 1032 2819 2820 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t13_03_alpha 48 1 6
        4199 512 4215 512) :=
  m9t13_03_gOddSeg 6 4199 512 (by decide) 4215 512 (by decide)
    m9t13_03_od6_g0_boxes rfl m9t13_03_od6_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
