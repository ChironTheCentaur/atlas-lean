/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1305Core

/-!
# Tile-level gap boxes for `m9t13_05` (windows the parent `pcp036` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m9t13_05_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m9t13_05_m11 m9t13_05_m12 m9t13_05_m22
      m9t13_05_m11Col m9t13_05_m12Col m9t13_05_m22Col
      m9t13_05_hsI m9t13_05_hσI m9t13_05_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1032 1034 2817 2818 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t13_05_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t13_05_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m9t13_05_m11 m9t13_05_m12 m9t13_05_m22
    m9t13_05_m11Col m9t13_05_m12Col m9t13_05_m22Col
    (by decide) (by decide) (by decide) m9t13_05_mat_ok
    m9t13_05_m11Col_ok m9t13_05_m12Col_ok m9t13_05_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m9t13_05_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m9t13_05_pPos m9t13_05_pNeg
      m9t13_05_pPosCol m9t13_05_pNegCol
      1032 1034 2817 2818 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1032 1034 2817 2818 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t13_05_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m9t13_05_δ0I.Mem s35_scale
      (((2817 + 2818 - (1032 + 1034) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m9t13_05_hδI.Mem s35_scale
      (((2818 - 2817 + (1034 - 1032) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t13_05_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t13_05_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m9t13_05_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m9t13_05_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t13_05_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m9t13_05_psi_ok
    m9t13_05_pPosCol_ok m9t13_05_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m9t13_05_od1_g0_0 :
    m9t13_05_odBoxOk 1
      ⟨3233, 3247, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od1_g0_1 :
    m9t13_05_odBoxOk 1
      ⟨3247, 3261, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od1_g0_2 :
    m9t13_05_odBoxOk 1
      ⟨3261, 3275, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od1_g0_3 :
    m9t13_05_odBoxOk 1
      ⟨3275, 3289, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od1_g0_4 :
    m9t13_05_odBoxOk 1
      ⟨3289, 3303, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od1_g0_5 :
    m9t13_05_odBoxOk 1
      ⟨3303, 3317, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od1_g0_6 :
    m9t13_05_odBoxOk 1
      ⟨3317, 3345, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private def m9t13_05_od1_g0_boxes : List OddFastBox :=
  [⟨3233, 3247, 1024, 45, 12, 1, false⟩, ⟨3247, 3261, 1024, 45, 12, 1, false⟩,
   ⟨3261, 3275, 1024, 45, 12, 1, false⟩, ⟨3275, 3289, 1024, 45, 12, 1, false⟩,
   ⟨3289, 3303, 1024, 45, 12, 1, false⟩, ⟨3303, 3317, 1024, 45, 12, 1, false⟩,
   ⟨3317, 3345, 1024, 45, 14, 1, false⟩]
private theorem m9t13_05_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t13_05_pPos m9t13_05_pNeg m9t13_05_pPosCol m9t13_05_pNegCol
      1032 1034 2817 2818 2000 1 48 1 3345 1024 3233 1024 m9t13_05_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od1_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od1_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od1_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od1_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od1_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od1_g0_6 <|
  checkOddSegFast_nil (by decide)

private theorem m9t13_05_od1_g0 :
    OnRect 1032 1034 2817 2818 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t13_05_alpha 48 1 1
        3233 1024 3345 1024) :=
  m9t13_05_gOddSeg 1 3233 1024 (by decide) 3345 1024 (by decide)
    m9t13_05_od1_g0_boxes rfl m9t13_05_od1_g0_ok

private theorem m9t13_05_od2_g0_0 :
    m9t13_05_odBoxOk 2
      ⟨4182, 4201, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od2_g0_1 :
    m9t13_05_odBoxOk 2
      ⟨4201, 4220, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od2_g0_2 :
    m9t13_05_odBoxOk 2
      ⟨4220, 4239, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od2_g0_3 :
    m9t13_05_odBoxOk 2
      ⟨8478, 8497, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od2_g0_4 :
    m9t13_05_odBoxOk 2
      ⟨8497, 8516, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od2_g0_5 :
    m9t13_05_odBoxOk 2
      ⟨8516, 8535, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od2_g0_6 :
    m9t13_05_odBoxOk 2
      ⟨8535, 8554, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od2_g0_7 :
    m9t13_05_odBoxOk 2
      ⟨8554, 8573, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od2_g0_8 :
    m9t13_05_odBoxOk 2
      ⟨8573, 8592, 2048, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od2_g0_9 :
    m9t13_05_odBoxOk 2
      ⟨8592, 8611, 2048, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od2_g0_10 :
    m9t13_05_odBoxOk 2
      ⟨17222, 17241, 4096, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od2_g0_11 :
    m9t13_05_odBoxOk 2
      ⟨17241, 17260, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od2_g0_12 :
    m9t13_05_odBoxOk 2
      ⟨17260, 17279, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od2_g0_13 :
    m9t13_05_odBoxOk 2
      ⟨17279, 17298, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od2_g0_14 :
    m9t13_05_odBoxOk 2
      ⟨17298, 17317, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od2_g0_15 :
    m9t13_05_odBoxOk 2
      ⟨17317, 17336, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od2_g0_16 :
    m9t13_05_odBoxOk 2
      ⟨17336, 17355, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od2_g0_17 :
    m9t13_05_odBoxOk 2
      ⟨17355, 17374, 4096, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od2_g0_18 :
    m9t13_05_odBoxOk 2
      ⟨17374, 17393, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od2_g0_19 :
    m9t13_05_odBoxOk 2
      ⟨17393, 17412, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od2_g0_20 :
    m9t13_05_odBoxOk 2
      ⟨17412, 17431, 4096, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od2_g0_21 :
    m9t13_05_odBoxOk 2
      ⟨17431, 17469, 4096, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od2_g0_22 :
    m9t13_05_odBoxOk 2
      ⟨17469, 17507, 4096, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od2_g0_23 :
    m9t13_05_odBoxOk 2
      ⟨17507, 17545, 4096, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od2_g0_24 :
    m9t13_05_odBoxOk 2
      ⟨17545, 17583, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od2_g0_25 :
    m9t13_05_odBoxOk 2
      ⟨17583, 17621, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od2_g0_26 :
    m9t13_05_odBoxOk 2
      ⟨17621, 17659, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od2_g0_27 :
    m9t13_05_odBoxOk 2
      ⟨17659, 17697, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od2_g0_28 :
    m9t13_05_odBoxOk 2
      ⟨17697, 17773, 4096, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od2_g0_29 :
    m9t13_05_odBoxOk 2
      ⟨17773, 17849, 4096, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od2_g0_30 :
    m9t13_05_odBoxOk 2
      ⟨17849, 17944, 4096, 44, 14, 1, false⟩ = true := by
  decide +kernel
private def m9t13_05_od2_g0_boxes : List OddFastBox :=
  [⟨4182, 4201, 1024, 44, 13, 1, false⟩, ⟨4201, 4220, 1024, 44, 13, 1, false⟩,
   ⟨4220, 4239, 1024, 44, 14, 1, false⟩, ⟨8478, 8497, 2048, 44, 13, 1, false⟩,
   ⟨8497, 8516, 2048, 44, 13, 1, false⟩, ⟨8516, 8535, 2048, 44, 13, 1, false⟩,
   ⟨8535, 8554, 2048, 44, 13, 1, false⟩, ⟨8554, 8573, 2048, 44, 14, 1, false⟩,
   ⟨8573, 8592, 2048, 44, 15, 1, false⟩, ⟨8592, 8611, 2048, 44, 17, 1, false⟩,
   ⟨17222, 17241, 4096, 50, 14, 1, false⟩, ⟨17241, 17260, 4096, 50, 15, 1, false⟩,
   ⟨17260, 17279, 4096, 50, 15, 1, false⟩, ⟨17279, 17298, 4096, 50, 16, 1, false⟩,
   ⟨17298, 17317, 4096, 50, 16, 1, false⟩, ⟨17317, 17336, 4096, 50, 16, 1, false⟩,
   ⟨17336, 17355, 4096, 50, 16, 1, false⟩, ⟨17355, 17374, 4096, 50, 16, 1, false⟩,
   ⟨17374, 17393, 4096, 50, 15, 1, false⟩, ⟨17393, 17412, 4096, 50, 15, 1, false⟩,
   ⟨17412, 17431, 4096, 50, 15, 1, false⟩, ⟨17431, 17469, 4096, 44, 17, 1, false⟩,
   ⟨17469, 17507, 4096, 44, 15, 1, false⟩, ⟨17507, 17545, 4096, 44, 14, 1, false⟩,
   ⟨17545, 17583, 4096, 44, 13, 1, false⟩, ⟨17583, 17621, 4096, 44, 13, 1, false⟩,
   ⟨17621, 17659, 4096, 44, 13, 1, false⟩, ⟨17659, 17697, 4096, 44, 13, 1, false⟩,
   ⟨17697, 17773, 4096, 44, 14, 1, false⟩, ⟨17773, 17849, 4096, 44, 13, 1, false⟩,
   ⟨17849, 17944, 4096, 44, 14, 1, false⟩]
private theorem m9t13_05_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t13_05_pPos m9t13_05_pNeg m9t13_05_pPosCol m9t13_05_pNegCol
      1032 1034 2817 2818 2000 2 48 1 17944 4096 4182 1024 m9t13_05_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od2_g0_30 <|
  checkOddSegFast_nil (by decide)

private theorem m9t13_05_od2_g0 :
    OnRect 1032 1034 2817 2818 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t13_05_alpha 48 1 2
        4182 1024 17944 4096) :=
  m9t13_05_gOddSeg 2 4182 1024 (by decide) 17944 4096 (by decide)
    m9t13_05_od2_g0_boxes rfl m9t13_05_od2_g0_ok

private theorem m9t13_05_od3_g0_0 :
    m9t13_05_odBoxOk 3
      ⟨2360, 2365, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od3_g0_1 :
    m9t13_05_odBoxOk 3
      ⟨2365, 2370, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od3_g0_2 :
    m9t13_05_odBoxOk 3
      ⟨2370, 2375, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od3_g0_3 :
    m9t13_05_odBoxOk 3
      ⟨2375, 2380, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od3_g0_4 :
    m9t13_05_odBoxOk 3
      ⟨2380, 2385, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od3_g0_5 :
    m9t13_05_odBoxOk 3
      ⟨2385, 2390, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od3_g0_6 :
    m9t13_05_odBoxOk 3
      ⟨2390, 2395, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od3_g0_7 :
    m9t13_05_odBoxOk 3
      ⟨2395, 2400, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od3_g0_8 :
    m9t13_05_odBoxOk 3
      ⟨2400, 2405, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od3_g0_9 :
    m9t13_05_odBoxOk 3
      ⟨2405, 2410, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od3_g0_10 :
    m9t13_05_odBoxOk 3
      ⟨2410, 2415, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od3_g0_11 :
    m9t13_05_odBoxOk 3
      ⟨2415, 2420, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od3_g0_12 :
    m9t13_05_odBoxOk 3
      ⟨2420, 2425, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od3_g0_13 :
    m9t13_05_odBoxOk 3
      ⟨2425, 2435, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od3_g0_14 :
    m9t13_05_odBoxOk 3
      ⟨2435, 2440, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t13_05_od3_g0_boxes : List OddFastBox :=
  [⟨2360, 2365, 512, 44, 12, 1, false⟩, ⟨2365, 2370, 512, 44, 12, 1, false⟩,
   ⟨2370, 2375, 512, 44, 13, 1, false⟩, ⟨2375, 2380, 512, 44, 13, 1, false⟩,
   ⟨2380, 2385, 512, 44, 14, 1, false⟩, ⟨2385, 2390, 512, 44, 14, 1, false⟩,
   ⟨2390, 2395, 512, 44, 15, 1, false⟩, ⟨2395, 2400, 512, 44, 15, 1, false⟩,
   ⟨2400, 2405, 512, 44, 14, 1, false⟩, ⟨2405, 2410, 512, 44, 14, 1, false⟩,
   ⟨2410, 2415, 512, 44, 13, 1, false⟩, ⟨2415, 2420, 512, 44, 13, 1, false⟩,
   ⟨2420, 2425, 512, 44, 12, 1, false⟩, ⟨2425, 2435, 512, 44, 14, 1, false⟩,
   ⟨2435, 2440, 512, 44, 12, 1, false⟩]
private theorem m9t13_05_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t13_05_pPos m9t13_05_pNeg m9t13_05_pPosCol m9t13_05_pNegCol
      1032 1034 2817 2818 2000 3 48 1 2440 512 2360 512 m9t13_05_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od3_g0_14 <|
  checkOddSegFast_nil (by decide)

private theorem m9t13_05_od3_g0 :
    OnRect 1032 1034 2817 2818 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t13_05_alpha 48 1 3
        2360 512 2440 512) :=
  m9t13_05_gOddSeg 3 2360 512 (by decide) 2440 512 (by decide)
    m9t13_05_od3_g0_boxes rfl m9t13_05_od3_g0_ok

private theorem m9t13_05_od4_g0_0 :
    m9t13_05_odBoxOk 4
      ⟨6014, 6029, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_1 :
    m9t13_05_odBoxOk 4
      ⟨6029, 6044, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_2 :
    m9t13_05_odBoxOk 4
      ⟨6044, 6059, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_3 :
    m9t13_05_odBoxOk 4
      ⟨6059, 6074, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_4 :
    m9t13_05_odBoxOk 4
      ⟨6074, 6089, 1024, 43, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_5 :
    m9t13_05_odBoxOk 4
      ⟨12178, 12193, 2048, 49, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_6 :
    m9t13_05_odBoxOk 4
      ⟨12193, 12208, 2048, 49, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_7 :
    m9t13_05_odBoxOk 4
      ⟨12208, 12223, 2048, 49, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_8 :
    m9t13_05_odBoxOk 4
      ⟨12223, 12238, 2048, 49, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_9 :
    m9t13_05_odBoxOk 4
      ⟨12238, 12253, 2048, 49, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_10 :
    m9t13_05_odBoxOk 4
      ⟨12253, 12268, 2048, 49, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_11 :
    m9t13_05_odBoxOk 4
      ⟨12268, 12283, 2048, 49, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_12 :
    m9t13_05_odBoxOk 4
      ⟨12283, 12298, 2048, 49, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_13 :
    m9t13_05_odBoxOk 4
      ⟨12298, 12313, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_14 :
    m9t13_05_odBoxOk 4
      ⟨12313, 12328, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_15 :
    m9t13_05_odBoxOk 4
      ⟨12328, 12343, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_16 :
    m9t13_05_odBoxOk 4
      ⟨12343, 12358, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_17 :
    m9t13_05_odBoxOk 4
      ⟨12358, 12373, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_18 :
    m9t13_05_odBoxOk 4
      ⟨12373, 12388, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_19 :
    m9t13_05_odBoxOk 4
      ⟨12388, 12403, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_20 :
    m9t13_05_odBoxOk 4
      ⟨12403, 12418, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_21 :
    m9t13_05_odBoxOk 4
      ⟨12418, 12433, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_22 :
    m9t13_05_odBoxOk 4
      ⟨12433, 12448, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_23 :
    m9t13_05_odBoxOk 4
      ⟨12448, 12463, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_24 :
    m9t13_05_odBoxOk 4
      ⟨12463, 12478, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_25 :
    m9t13_05_odBoxOk 4
      ⟨12478, 12493, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_26 :
    m9t13_05_odBoxOk 4
      ⟨12493, 12508, 2048, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_27 :
    m9t13_05_odBoxOk 4
      ⟨6254, 6269, 1024, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_28 :
    m9t13_05_odBoxOk 4
      ⟨6269, 6284, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_29 :
    m9t13_05_odBoxOk 4
      ⟨6284, 6299, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_30 :
    m9t13_05_odBoxOk 4
      ⟨6299, 6314, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_31 :
    m9t13_05_odBoxOk 4
      ⟨6314, 6329, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_32 :
    m9t13_05_odBoxOk 4
      ⟨6329, 6344, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_33 :
    m9t13_05_odBoxOk 4
      ⟨6344, 6359, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_34 :
    m9t13_05_odBoxOk 4
      ⟨6359, 6374, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_35 :
    m9t13_05_odBoxOk 4
      ⟨6374, 6389, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_36 :
    m9t13_05_odBoxOk 4
      ⟨6389, 6404, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_37 :
    m9t13_05_odBoxOk 4
      ⟨6404, 6419, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_38 :
    m9t13_05_odBoxOk 4
      ⟨6419, 6434, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_39 :
    m9t13_05_odBoxOk 4
      ⟨6434, 6449, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_40 :
    m9t13_05_odBoxOk 4
      ⟨6449, 6464, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_41 :
    m9t13_05_odBoxOk 4
      ⟨6464, 6479, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od4_g0_42 :
    m9t13_05_odBoxOk 4
      ⟨6479, 6494, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t13_05_od4_g0_boxes : List OddFastBox :=
  [⟨6014, 6029, 1024, 43, 13, 1, false⟩, ⟨6029, 6044, 1024, 43, 13, 1, false⟩,
   ⟨6044, 6059, 1024, 43, 14, 1, false⟩, ⟨6059, 6074, 1024, 43, 14, 1, false⟩,
   ⟨6074, 6089, 1024, 43, 16, 1, false⟩, ⟨12178, 12193, 2048, 49, 13, 1, false⟩,
   ⟨12193, 12208, 2048, 49, 13, 1, false⟩, ⟨12208, 12223, 2048, 49, 13, 1, false⟩,
   ⟨12223, 12238, 2048, 49, 13, 1, false⟩, ⟨12238, 12253, 2048, 49, 13, 1, false⟩,
   ⟨12253, 12268, 2048, 49, 13, 1, false⟩, ⟨12268, 12283, 2048, 49, 13, 1, false⟩,
   ⟨12283, 12298, 2048, 49, 13, 1, false⟩, ⟨12298, 12313, 2048, 48, 13, 1, false⟩,
   ⟨12313, 12328, 2048, 48, 13, 1, false⟩, ⟨12328, 12343, 2048, 48, 13, 1, false⟩,
   ⟨12343, 12358, 2048, 48, 13, 1, false⟩, ⟨12358, 12373, 2048, 48, 13, 1, false⟩,
   ⟨12373, 12388, 2048, 48, 13, 1, false⟩, ⟨12388, 12403, 2048, 48, 13, 1, false⟩,
   ⟨12403, 12418, 2048, 48, 13, 1, false⟩, ⟨12418, 12433, 2048, 48, 13, 1, false⟩,
   ⟨12433, 12448, 2048, 48, 13, 1, false⟩, ⟨12448, 12463, 2048, 48, 13, 1, false⟩,
   ⟨12463, 12478, 2048, 48, 13, 1, false⟩, ⟨12478, 12493, 2048, 48, 13, 1, false⟩,
   ⟨12493, 12508, 2048, 48, 13, 1, false⟩, ⟨6254, 6269, 1024, 42, 16, 1, false⟩,
   ⟨6269, 6284, 1024, 42, 15, 1, false⟩, ⟨6284, 6299, 1024, 42, 14, 1, false⟩,
   ⟨6299, 6314, 1024, 42, 14, 1, false⟩, ⟨6314, 6329, 1024, 42, 14, 1, false⟩,
   ⟨6329, 6344, 1024, 42, 13, 1, false⟩, ⟨6344, 6359, 1024, 42, 13, 1, false⟩,
   ⟨6359, 6374, 1024, 42, 13, 1, false⟩, ⟨6374, 6389, 1024, 42, 13, 1, false⟩,
   ⟨6389, 6404, 1024, 42, 13, 1, false⟩, ⟨6404, 6419, 1024, 42, 13, 1, false⟩,
   ⟨6419, 6434, 1024, 42, 13, 1, false⟩, ⟨6434, 6449, 1024, 42, 13, 1, false⟩,
   ⟨6449, 6464, 1024, 42, 13, 1, false⟩, ⟨6464, 6479, 1024, 42, 12, 1, false⟩,
   ⟨6479, 6494, 1024, 42, 12, 1, false⟩]
private theorem m9t13_05_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t13_05_pPos m9t13_05_pNeg m9t13_05_pPosCol m9t13_05_pNegCol
      1032 1034 2817 2818 2000 4 48 1 6494 1024 6014 1024 m9t13_05_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od4_g0_42 <|
  checkOddSegFast_nil (by decide)

private theorem m9t13_05_od4_g0 :
    OnRect 1032 1034 2817 2818 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t13_05_alpha 48 1 4
        6014 1024 6494 1024) :=
  m9t13_05_gOddSeg 4 6014 1024 (by decide) 6494 1024 (by decide)
    m9t13_05_od4_g0_boxes rfl m9t13_05_od4_g0_ok

private theorem m9t13_05_od6_g0_0 :
    m9t13_05_odBoxOk 6
      ⟨4199, 4203, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od6_g0_1 :
    m9t13_05_odBoxOk 6
      ⟨4203, 4207, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od6_g0_2 :
    m9t13_05_odBoxOk 6
      ⟨4207, 4211, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_05_od6_g0_3 :
    m9t13_05_odBoxOk 6
      ⟨4211, 4215, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t13_05_od6_g0_boxes : List OddFastBox :=
  [⟨4199, 4203, 512, 40, 12, 1, false⟩, ⟨4203, 4207, 512, 40, 12, 1, false⟩,
   ⟨4207, 4211, 512, 40, 12, 1, false⟩, ⟨4211, 4215, 512, 40, 12, 1, false⟩]
private theorem m9t13_05_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t13_05_pPos m9t13_05_pNeg m9t13_05_pPosCol m9t13_05_pNegCol
      1032 1034 2817 2818 2000 6 48 1 4215 512 4199 512 m9t13_05_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_05_od6_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem m9t13_05_od6_g0 :
    OnRect 1032 1034 2817 2818 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t13_05_alpha 48 1 6
        4199 512 4215 512) :=
  m9t13_05_gOddSeg 6 4199 512 (by decide) 4215 512 (by decide)
    m9t13_05_od6_g0_boxes rfl m9t13_05_od6_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
