/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1304bbaaCore

/-!
# Tile-level gap boxes for `m9t13_04bbaa` (windows the parent `pcp036` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m9t13_04bbaa_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m9t13_04bbaa_m11 m9t13_04bbaa_m12 m9t13_04bbaa_m22
      m9t13_04bbaa_m11Col m9t13_04bbaa_m12Col m9t13_04bbaa_m22Col
      m9t13_04bbaa_hsI m9t13_04bbaa_hσI m9t13_04bbaa_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4134 4135 11264 11266 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m9t13_04bbaa_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t13_04bbaa_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m9t13_04bbaa_m11 m9t13_04bbaa_m12 m9t13_04bbaa_m22
    m9t13_04bbaa_m11Col m9t13_04bbaa_m12Col m9t13_04bbaa_m22Col
    (by decide) (by decide) (by decide) m9t13_04bbaa_mat_ok
    m9t13_04bbaa_m11Col_ok m9t13_04bbaa_m12Col_ok m9t13_04bbaa_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m9t13_04bbaa_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m9t13_04bbaa_pPos m9t13_04bbaa_pNeg
      m9t13_04bbaa_pPosCol m9t13_04bbaa_pNegCol
      4134 4135 11264 11266 8000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4134 4135 11264 11266 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t13_04bbaa_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m9t13_04bbaa_δ0I.Mem s35_scale
      (((11264 + 11266 - (4134 + 4135) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m9t13_04bbaa_hδI.Mem s35_scale
      (((11266 - 11264 + (4135 - 4134) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t13_04bbaa_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m9t13_04bbaa_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m9t13_04bbaa_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m9t13_04bbaa_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m9t13_04bbaa_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m9t13_04bbaa_psi_ok
    m9t13_04bbaa_pPosCol_ok m9t13_04bbaa_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m9t13_04bbaa_od1_g0_0 :
    m9t13_04bbaa_odBoxOk 1
      ⟨3233, 3247, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od1_g0_1 :
    m9t13_04bbaa_odBoxOk 1
      ⟨3247, 3261, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od1_g0_2 :
    m9t13_04bbaa_odBoxOk 1
      ⟨3261, 3275, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od1_g0_3 :
    m9t13_04bbaa_odBoxOk 1
      ⟨3275, 3289, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od1_g0_4 :
    m9t13_04bbaa_odBoxOk 1
      ⟨3289, 3303, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od1_g0_5 :
    m9t13_04bbaa_odBoxOk 1
      ⟨3303, 3317, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od1_g0_6 :
    m9t13_04bbaa_odBoxOk 1
      ⟨3317, 3331, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od1_g0_7 :
    m9t13_04bbaa_odBoxOk 1
      ⟨3331, 3345, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t13_04bbaa_od1_g0_boxes : List OddFastBox :=
  [⟨3233, 3247, 1024, 45, 12, 1, false⟩, ⟨3247, 3261, 1024, 45, 12, 1, false⟩,
   ⟨3261, 3275, 1024, 45, 12, 1, false⟩, ⟨3275, 3289, 1024, 45, 12, 1, false⟩,
   ⟨3289, 3303, 1024, 45, 12, 1, false⟩, ⟨3303, 3317, 1024, 45, 12, 1, false⟩,
   ⟨3317, 3331, 1024, 45, 12, 1, false⟩, ⟨3331, 3345, 1024, 45, 12, 1, false⟩]
private theorem m9t13_04bbaa_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t13_04bbaa_pPos m9t13_04bbaa_pNeg m9t13_04bbaa_pPosCol m9t13_04bbaa_pNegCol
      4134 4135 11264 11266 8000 1 48 1 3345 1024 3233 1024 m9t13_04bbaa_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od1_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od1_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od1_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od1_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od1_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od1_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od1_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m9t13_04bbaa_od1_g0 :
    OnRect 4134 4135 11264 11266 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t13_04bbaa_alpha 48 1 1
        3233 1024 3345 1024) :=
  m9t13_04bbaa_gOddSeg 1 3233 1024 (by decide) 3345 1024 (by decide)
    m9t13_04bbaa_od1_g0_boxes rfl m9t13_04bbaa_od1_g0_ok

private theorem m9t13_04bbaa_od2_g0_0 :
    m9t13_04bbaa_odBoxOk 2
      ⟨4182, 4201, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od2_g0_1 :
    m9t13_04bbaa_odBoxOk 2
      ⟨4201, 4220, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od2_g0_2 :
    m9t13_04bbaa_odBoxOk 2
      ⟨4220, 4239, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od2_g0_3 :
    m9t13_04bbaa_odBoxOk 2
      ⟨8478, 8497, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od2_g0_4 :
    m9t13_04bbaa_odBoxOk 2
      ⟨8497, 8516, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od2_g0_5 :
    m9t13_04bbaa_odBoxOk 2
      ⟨8516, 8535, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od2_g0_6 :
    m9t13_04bbaa_odBoxOk 2
      ⟨8535, 8554, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od2_g0_7 :
    m9t13_04bbaa_odBoxOk 2
      ⟨8554, 8573, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od2_g0_8 :
    m9t13_04bbaa_odBoxOk 2
      ⟨8573, 8592, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od2_g0_9 :
    m9t13_04bbaa_odBoxOk 2
      ⟨8592, 8611, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od2_g0_10 :
    m9t13_04bbaa_odBoxOk 2
      ⟨8611, 8630, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od2_g0_11 :
    m9t13_04bbaa_odBoxOk 2
      ⟨8630, 8649, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od2_g0_12 :
    m9t13_04bbaa_odBoxOk 2
      ⟨8649, 8668, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od2_g0_13 :
    m9t13_04bbaa_odBoxOk 2
      ⟨8668, 8687, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od2_g0_14 :
    m9t13_04bbaa_odBoxOk 2
      ⟨8687, 8706, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od2_g0_15 :
    m9t13_04bbaa_odBoxOk 2
      ⟨8706, 8725, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od2_g0_16 :
    m9t13_04bbaa_odBoxOk 2
      ⟨8725, 8744, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od2_g0_17 :
    m9t13_04bbaa_odBoxOk 2
      ⟨8744, 8763, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od2_g0_18 :
    m9t13_04bbaa_odBoxOk 2
      ⟨8763, 8782, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od2_g0_19 :
    m9t13_04bbaa_odBoxOk 2
      ⟨8782, 8801, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od2_g0_20 :
    m9t13_04bbaa_odBoxOk 2
      ⟨8801, 8820, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od2_g0_21 :
    m9t13_04bbaa_odBoxOk 2
      ⟨4410, 4429, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od2_g0_22 :
    m9t13_04bbaa_odBoxOk 2
      ⟨4429, 4448, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od2_g0_23 :
    m9t13_04bbaa_odBoxOk 2
      ⟨4448, 4467, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od2_g0_24 :
    m9t13_04bbaa_odBoxOk 2
      ⟨4467, 4486, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t13_04bbaa_od2_g0_boxes : List OddFastBox :=
  [⟨4182, 4201, 1024, 44, 13, 1, false⟩, ⟨4201, 4220, 1024, 44, 13, 1, false⟩,
   ⟨4220, 4239, 1024, 44, 13, 1, false⟩, ⟨8478, 8497, 2048, 44, 12, 1, false⟩,
   ⟨8497, 8516, 2048, 44, 12, 1, false⟩, ⟨8516, 8535, 2048, 44, 13, 1, false⟩,
   ⟨8535, 8554, 2048, 44, 13, 1, false⟩, ⟨8554, 8573, 2048, 44, 13, 1, false⟩,
   ⟨8573, 8592, 2048, 44, 13, 1, false⟩, ⟨8592, 8611, 2048, 44, 14, 1, false⟩,
   ⟨8611, 8630, 2048, 44, 14, 1, false⟩, ⟨8630, 8649, 2048, 44, 14, 1, false⟩,
   ⟨8649, 8668, 2048, 44, 14, 1, false⟩, ⟨8668, 8687, 2048, 44, 14, 1, false⟩,
   ⟨8687, 8706, 2048, 44, 14, 1, false⟩, ⟨8706, 8725, 2048, 44, 14, 1, false⟩,
   ⟨8725, 8744, 2048, 44, 13, 1, false⟩, ⟨8744, 8763, 2048, 44, 13, 1, false⟩,
   ⟨8763, 8782, 2048, 44, 13, 1, false⟩, ⟨8782, 8801, 2048, 44, 13, 1, false⟩,
   ⟨8801, 8820, 2048, 44, 13, 1, false⟩, ⟨4410, 4429, 1024, 44, 15, 1, false⟩,
   ⟨4429, 4448, 1024, 44, 13, 1, false⟩, ⟨4448, 4467, 1024, 44, 13, 1, false⟩,
   ⟨4467, 4486, 1024, 44, 12, 1, false⟩]
private theorem m9t13_04bbaa_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t13_04bbaa_pPos m9t13_04bbaa_pNeg m9t13_04bbaa_pPosCol m9t13_04bbaa_pNegCol
      4134 4135 11264 11266 8000 2 48 1 4486 1024 4182 1024 m9t13_04bbaa_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od2_g0_24 <|
  checkOddSegFast_nil (by decide)

private theorem m9t13_04bbaa_od2_g0 :
    OnRect 4134 4135 11264 11266 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t13_04bbaa_alpha 48 1 2
        4182 1024 4486 1024) :=
  m9t13_04bbaa_gOddSeg 2 4182 1024 (by decide) 4486 1024 (by decide)
    m9t13_04bbaa_od2_g0_boxes rfl m9t13_04bbaa_od2_g0_ok

private theorem m9t13_04bbaa_od3_g0_0 :
    m9t13_04bbaa_odBoxOk 3
      ⟨2360, 2365, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od3_g0_1 :
    m9t13_04bbaa_odBoxOk 3
      ⟨2365, 2370, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od3_g0_2 :
    m9t13_04bbaa_odBoxOk 3
      ⟨2370, 2375, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od3_g0_3 :
    m9t13_04bbaa_odBoxOk 3
      ⟨2375, 2380, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od3_g0_4 :
    m9t13_04bbaa_odBoxOk 3
      ⟨2380, 2385, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od3_g0_5 :
    m9t13_04bbaa_odBoxOk 3
      ⟨2385, 2390, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od3_g0_6 :
    m9t13_04bbaa_odBoxOk 3
      ⟨2390, 2395, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od3_g0_7 :
    m9t13_04bbaa_odBoxOk 3
      ⟨2395, 2400, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od3_g0_8 :
    m9t13_04bbaa_odBoxOk 3
      ⟨2400, 2405, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od3_g0_9 :
    m9t13_04bbaa_odBoxOk 3
      ⟨2405, 2410, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od3_g0_10 :
    m9t13_04bbaa_odBoxOk 3
      ⟨2410, 2415, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od3_g0_11 :
    m9t13_04bbaa_odBoxOk 3
      ⟨2415, 2420, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od3_g0_12 :
    m9t13_04bbaa_odBoxOk 3
      ⟨1210, 1215, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od3_g0_13 :
    m9t13_04bbaa_odBoxOk 3
      ⟨1215, 1220, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t13_04bbaa_od3_g0_boxes : List OddFastBox :=
  [⟨2360, 2365, 512, 44, 12, 1, false⟩, ⟨2365, 2370, 512, 44, 12, 1, false⟩,
   ⟨2370, 2375, 512, 44, 12, 1, false⟩, ⟨2375, 2380, 512, 44, 12, 1, false⟩,
   ⟨2380, 2385, 512, 44, 13, 1, false⟩, ⟨2385, 2390, 512, 44, 13, 1, false⟩,
   ⟨2390, 2395, 512, 44, 13, 1, false⟩, ⟨2395, 2400, 512, 44, 13, 1, false⟩,
   ⟨2400, 2405, 512, 44, 13, 1, false⟩, ⟨2405, 2410, 512, 44, 13, 1, false⟩,
   ⟨2410, 2415, 512, 44, 12, 1, false⟩, ⟨2415, 2420, 512, 44, 12, 1, false⟩,
   ⟨1210, 1215, 256, 44, 14, 1, false⟩, ⟨1215, 1220, 256, 44, 13, 1, false⟩]
private theorem m9t13_04bbaa_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t13_04bbaa_pPos m9t13_04bbaa_pNeg m9t13_04bbaa_pPosCol m9t13_04bbaa_pNegCol
      4134 4135 11264 11266 8000 3 48 1 1220 256 2360 512 m9t13_04bbaa_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od3_g0_13 <|
  checkOddSegFast_nil (by decide)

private theorem m9t13_04bbaa_od3_g0 :
    OnRect 4134 4135 11264 11266 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t13_04bbaa_alpha 48 1 3
        2360 512 1220 256) :=
  m9t13_04bbaa_gOddSeg 3 2360 512 (by decide) 1220 256 (by decide)
    m9t13_04bbaa_od3_g0_boxes rfl m9t13_04bbaa_od3_g0_ok

private theorem m9t13_04bbaa_od4_g0_0 :
    m9t13_04bbaa_odBoxOk 4
      ⟨6014, 6029, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od4_g0_1 :
    m9t13_04bbaa_odBoxOk 4
      ⟨6029, 6044, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od4_g0_2 :
    m9t13_04bbaa_odBoxOk 4
      ⟨6044, 6059, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od4_g0_3 :
    m9t13_04bbaa_odBoxOk 4
      ⟨6059, 6074, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od4_g0_4 :
    m9t13_04bbaa_odBoxOk 4
      ⟨6074, 6089, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od4_g0_5 :
    m9t13_04bbaa_odBoxOk 4
      ⟨6089, 6104, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od4_g0_6 :
    m9t13_04bbaa_odBoxOk 4
      ⟨6104, 6119, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od4_g0_7 :
    m9t13_04bbaa_odBoxOk 4
      ⟨6119, 6134, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od4_g0_8 :
    m9t13_04bbaa_odBoxOk 4
      ⟨6134, 6149, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od4_g0_9 :
    m9t13_04bbaa_odBoxOk 4
      ⟨6149, 6164, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od4_g0_10 :
    m9t13_04bbaa_odBoxOk 4
      ⟨6164, 6179, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od4_g0_11 :
    m9t13_04bbaa_odBoxOk 4
      ⟨6179, 6194, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od4_g0_12 :
    m9t13_04bbaa_odBoxOk 4
      ⟨6194, 6209, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od4_g0_13 :
    m9t13_04bbaa_odBoxOk 4
      ⟨6209, 6224, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od4_g0_14 :
    m9t13_04bbaa_odBoxOk 4
      ⟨6224, 6239, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od4_g0_15 :
    m9t13_04bbaa_odBoxOk 4
      ⟨6239, 6254, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od4_g0_16 :
    m9t13_04bbaa_odBoxOk 4
      ⟨6254, 6269, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od4_g0_17 :
    m9t13_04bbaa_odBoxOk 4
      ⟨6269, 6284, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od4_g0_18 :
    m9t13_04bbaa_odBoxOk 4
      ⟨6284, 6299, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od4_g0_19 :
    m9t13_04bbaa_odBoxOk 4
      ⟨6299, 6314, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od4_g0_20 :
    m9t13_04bbaa_odBoxOk 4
      ⟨6314, 6329, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od4_g0_21 :
    m9t13_04bbaa_odBoxOk 4
      ⟨6329, 6344, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od4_g0_22 :
    m9t13_04bbaa_odBoxOk 4
      ⟨6344, 6359, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od4_g0_23 :
    m9t13_04bbaa_odBoxOk 4
      ⟨6359, 6374, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od4_g0_24 :
    m9t13_04bbaa_odBoxOk 4
      ⟨6374, 6389, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od4_g0_25 :
    m9t13_04bbaa_odBoxOk 4
      ⟨6389, 6404, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od4_g0_26 :
    m9t13_04bbaa_odBoxOk 4
      ⟨6404, 6419, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od4_g0_27 :
    m9t13_04bbaa_odBoxOk 4
      ⟨6419, 6434, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od4_g0_28 :
    m9t13_04bbaa_odBoxOk 4
      ⟨6434, 6449, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od4_g0_29 :
    m9t13_04bbaa_odBoxOk 4
      ⟨6449, 6464, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od4_g0_30 :
    m9t13_04bbaa_odBoxOk 4
      ⟨6464, 6479, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od4_g0_31 :
    m9t13_04bbaa_odBoxOk 4
      ⟨6479, 6494, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m9t13_04bbaa_od4_g0_boxes : List OddFastBox :=
  [⟨6014, 6029, 1024, 43, 12, 1, false⟩, ⟨6029, 6044, 1024, 43, 13, 1, false⟩,
   ⟨6044, 6059, 1024, 43, 13, 1, false⟩, ⟨6059, 6074, 1024, 43, 13, 1, false⟩,
   ⟨6074, 6089, 1024, 43, 13, 1, false⟩, ⟨6089, 6104, 1024, 43, 14, 1, false⟩,
   ⟨6104, 6119, 1024, 43, 14, 1, false⟩, ⟨6119, 6134, 1024, 43, 14, 1, false⟩,
   ⟨6134, 6149, 1024, 43, 14, 1, false⟩, ⟨6149, 6164, 1024, 42, 14, 1, false⟩,
   ⟨6164, 6179, 1024, 42, 14, 1, false⟩, ⟨6179, 6194, 1024, 42, 14, 1, false⟩,
   ⟨6194, 6209, 1024, 42, 14, 1, false⟩, ⟨6209, 6224, 1024, 42, 14, 1, false⟩,
   ⟨6224, 6239, 1024, 42, 14, 1, false⟩, ⟨6239, 6254, 1024, 42, 14, 1, false⟩,
   ⟨6254, 6269, 1024, 42, 13, 1, false⟩, ⟨6269, 6284, 1024, 42, 13, 1, false⟩,
   ⟨6284, 6299, 1024, 42, 13, 1, false⟩, ⟨6299, 6314, 1024, 42, 13, 1, false⟩,
   ⟨6314, 6329, 1024, 42, 13, 1, false⟩, ⟨6329, 6344, 1024, 42, 13, 1, false⟩,
   ⟨6344, 6359, 1024, 42, 13, 1, false⟩, ⟨6359, 6374, 1024, 42, 13, 1, false⟩,
   ⟨6374, 6389, 1024, 42, 12, 1, false⟩, ⟨6389, 6404, 1024, 42, 12, 1, false⟩,
   ⟨6404, 6419, 1024, 42, 12, 1, false⟩, ⟨6419, 6434, 1024, 42, 12, 1, false⟩,
   ⟨6434, 6449, 1024, 42, 12, 1, false⟩, ⟨6449, 6464, 1024, 42, 12, 1, false⟩,
   ⟨6464, 6479, 1024, 42, 12, 1, false⟩, ⟨6479, 6494, 1024, 42, 12, 1, false⟩]
private theorem m9t13_04bbaa_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t13_04bbaa_pPos m9t13_04bbaa_pNeg m9t13_04bbaa_pPosCol m9t13_04bbaa_pNegCol
      4134 4135 11264 11266 8000 4 48 1 6494 1024 6014 1024 m9t13_04bbaa_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od4_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od4_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od4_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od4_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od4_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od4_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od4_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od4_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od4_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od4_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od4_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od4_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od4_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od4_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od4_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od4_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od4_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od4_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od4_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od4_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od4_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od4_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od4_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od4_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od4_g0_31 <|
  checkOddSegFast_nil (by decide)

private theorem m9t13_04bbaa_od4_g0 :
    OnRect 4134 4135 11264 11266 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t13_04bbaa_alpha 48 1 4
        6014 1024 6494 1024) :=
  m9t13_04bbaa_gOddSeg 4 6014 1024 (by decide) 6494 1024 (by decide)
    m9t13_04bbaa_od4_g0_boxes rfl m9t13_04bbaa_od4_g0_ok

private theorem m9t13_04bbaa_od6_g0_0 :
    m9t13_04bbaa_odBoxOk 6
      ⟨4199, 4207, 512, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbaa_od6_g0_1 :
    m9t13_04bbaa_odBoxOk 6
      ⟨4207, 4215, 512, 40, 13, 1, false⟩ = true := by
  decide +kernel
private def m9t13_04bbaa_od6_g0_boxes : List OddFastBox :=
  [⟨4199, 4207, 512, 40, 13, 1, false⟩, ⟨4207, 4215, 512, 40, 13, 1, false⟩]
private theorem m9t13_04bbaa_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m9t13_04bbaa_pPos m9t13_04bbaa_pNeg m9t13_04bbaa_pPosCol m9t13_04bbaa_pNegCol
      4134 4135 11264 11266 8000 6 48 1 4215 512 4199 512 m9t13_04bbaa_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m9t13_04bbaa_od6_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m9t13_04bbaa_od6_g0 :
    OnRect 4134 4135 11264 11266 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m9t13_04bbaa_alpha 48 1 6
        4199 512 4215 512) :=
  m9t13_04bbaa_gOddSeg 6 4199 512 (by decide) 4215 512 (by decide)
    m9t13_04bbaa_od6_g0_boxes rfl m9t13_04bbaa_od6_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
