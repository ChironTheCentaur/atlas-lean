/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A27bCore

/-!
# Tile-level gap boxes for `m8a_27b` (windows the parent `pcp089` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m8a_27b_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m8a_27b_m11 m8a_27b_m12 m8a_27b_m22
      m8a_27b_m11Col m8a_27b_m12Col m8a_27b_m22Col
      m8a_27b_hsI m8a_27b_hσI m8a_27b_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1032 1034 2515 2520 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8a_27b_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m8a_27b_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m8a_27b_m11 m8a_27b_m12 m8a_27b_m22
    m8a_27b_m11Col m8a_27b_m12Col m8a_27b_m22Col
    (by decide) (by decide) (by decide) m8a_27b_mat_ok
    m8a_27b_m11Col_ok m8a_27b_m12Col_ok m8a_27b_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m8a_27b_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m8a_27b_pPos m8a_27b_pNeg
      m8a_27b_pPosCol m8a_27b_pNegCol
      1032 1034 2515 2520 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1032 1034 2515 2520 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_27b_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m8a_27b_δ0I.Mem s35_scale
      (((2515 + 2520 - (1032 + 1034) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m8a_27b_hδI.Mem s35_scale
      (((2520 - 2515 + (1034 - 1032) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m8a_27b_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m8a_27b_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m8a_27b_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m8a_27b_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m8a_27b_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m8a_27b_psi_ok
    m8a_27b_pPosCol_ok m8a_27b_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m8a_27b_od0_g0_0 :
    m8a_27b_odBoxOk 0
      ⟨192, 195, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private def m8a_27b_od0_g0_boxes : List OddFastBox :=
  [⟨192, 195, 64, 45, 13, 1, false⟩]
private theorem m8a_27b_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_27b_pPos m8a_27b_pNeg m8a_27b_pPosCol m8a_27b_pNegCol
      1032 1034 2515 2520 2000 0 48 1 195 64 192 64 m8a_27b_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_27b_od0_g0 :
    OnRect 1032 1034 2515 2520 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_27b_alpha 48 1 0
        192 64 195 64) :=
  m8a_27b_gOddSeg 0 192 64 (by decide) 195 64 (by decide)
    m8a_27b_od0_g0_boxes rfl m8a_27b_od0_g0_ok

private theorem m8a_27b_od1_g0_0 :
    m8a_27b_odBoxOk 1
      ⟨512, 521, 256, 46, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od1_g0_1 :
    m8a_27b_odBoxOk 1
      ⟨521, 530, 256, 46, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od1_g0_2 :
    m8a_27b_odBoxOk 1
      ⟨530, 539, 256, 46, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od1_g0_3 :
    m8a_27b_odBoxOk 1
      ⟨539, 548, 256, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od1_g0_4 :
    m8a_27b_odBoxOk 1
      ⟨548, 557, 256, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od1_g0_5 :
    m8a_27b_odBoxOk 1
      ⟨557, 566, 256, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od1_g0_6 :
    m8a_27b_odBoxOk 1
      ⟨566, 575, 256, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od1_g0_7 :
    m8a_27b_odBoxOk 1
      ⟨575, 584, 256, 46, 11, 1, true⟩ = true := by
  decide +kernel
private def m8a_27b_od1_g0_boxes : List OddFastBox :=
  [⟨512, 521, 256, 46, 15, 4, true⟩, ⟨521, 530, 256, 46, 13, 4, true⟩,
   ⟨530, 539, 256, 46, 14, 1, true⟩, ⟨539, 548, 256, 46, 13, 1, true⟩,
   ⟨548, 557, 256, 46, 13, 1, true⟩, ⟨557, 566, 256, 46, 12, 1, true⟩,
   ⟨566, 575, 256, 46, 12, 1, true⟩, ⟨575, 584, 256, 46, 11, 1, true⟩]
private theorem m8a_27b_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_27b_pPos m8a_27b_pNeg m8a_27b_pPosCol m8a_27b_pNegCol
      1032 1034 2515 2520 2000 1 48 1 584 256 512 256 m8a_27b_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od1_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od1_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od1_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od1_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od1_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od1_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od1_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_27b_od1_g0 :
    OnRect 1032 1034 2515 2520 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_27b_alpha 48 1 1
        512 256 584 256) :=
  m8a_27b_gOddSeg 1 512 256 (by decide) 584 256 (by decide)
    m8a_27b_od1_g0_boxes rfl m8a_27b_od1_g0_ok

private theorem m8a_27b_od2_g0_0 :
    m8a_27b_odBoxOk 2
      ⟨3275, 3307, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od2_g0_1 :
    m8a_27b_odBoxOk 2
      ⟨3307, 3339, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od2_g0_2 :
    m8a_27b_odBoxOk 2
      ⟨3339, 3371, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od2_g0_3 :
    m8a_27b_odBoxOk 2
      ⟨3371, 3403, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od2_g0_4 :
    m8a_27b_odBoxOk 2
      ⟨3403, 3419, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od2_g0_5 :
    m8a_27b_odBoxOk 2
      ⟨3419, 3435, 1024, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od2_g0_6 :
    m8a_27b_odBoxOk 2
      ⟨3435, 3451, 1024, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od2_g0_7 :
    m8a_27b_odBoxOk 2
      ⟨3451, 3467, 1024, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od2_g0_8 :
    m8a_27b_odBoxOk 2
      ⟨3467, 3483, 1024, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od2_g0_9 :
    m8a_27b_odBoxOk 2
      ⟨3483, 3499, 1024, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od2_g0_10 :
    m8a_27b_odBoxOk 2
      ⟨3499, 3515, 1024, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od2_g0_11 :
    m8a_27b_odBoxOk 2
      ⟨3515, 3547, 1024, 45, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od2_g0_12 :
    m8a_27b_odBoxOk 2
      ⟨3547, 3579, 1024, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od2_g0_13 :
    m8a_27b_odBoxOk 2
      ⟨3579, 3611, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od2_g0_14 :
    m8a_27b_odBoxOk 2
      ⟨3611, 3627, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od2_g0_15 :
    m8a_27b_odBoxOk 2
      ⟨3627, 3659, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od2_g0_16 :
    m8a_27b_odBoxOk 2
      ⟨3659, 3691, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od2_g0_17 :
    m8a_27b_odBoxOk 2
      ⟨3691, 3723, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od2_g0_18 :
    m8a_27b_odBoxOk 2
      ⟨3723, 3755, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od2_g0_19 :
    m8a_27b_odBoxOk 2
      ⟨3755, 3787, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od2_g0_20 :
    m8a_27b_odBoxOk 2
      ⟨3787, 3819, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od2_g0_21 :
    m8a_27b_odBoxOk 2
      ⟨3819, 3851, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od2_g0_22 :
    m8a_27b_odBoxOk 2
      ⟨3851, 3883, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od2_g0_23 :
    m8a_27b_odBoxOk 2
      ⟨3883, 3931, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private def m8a_27b_od2_g0_boxes : List OddFastBox :=
  [⟨3275, 3307, 1024, 45, 12, 1, true⟩, ⟨3307, 3339, 1024, 45, 12, 1, true⟩,
   ⟨3339, 3371, 1024, 45, 13, 1, true⟩, ⟨3371, 3403, 1024, 45, 15, 1, true⟩,
   ⟨3403, 3419, 1024, 45, 13, 1, true⟩, ⟨3419, 3435, 1024, 45, 14, 1, true⟩,
   ⟨3435, 3451, 1024, 45, 14, 1, true⟩, ⟨3451, 3467, 1024, 45, 14, 1, true⟩,
   ⟨3467, 3483, 1024, 45, 14, 1, true⟩, ⟨3483, 3499, 1024, 45, 14, 1, true⟩,
   ⟨3499, 3515, 1024, 45, 14, 1, true⟩, ⟨3515, 3547, 1024, 45, 16, 4, true⟩,
   ⟨3547, 3579, 1024, 45, 14, 1, true⟩, ⟨3579, 3611, 1024, 45, 13, 1, true⟩,
   ⟨3611, 3627, 1024, 45, 12, 1, false⟩, ⟨3627, 3659, 1024, 45, 14, 1, false⟩,
   ⟨3659, 3691, 1024, 45, 13, 1, false⟩, ⟨3691, 3723, 1024, 45, 12, 1, false⟩,
   ⟨3723, 3755, 1024, 45, 11, 1, false⟩, ⟨3755, 3787, 1024, 45, 11, 1, false⟩,
   ⟨3787, 3819, 1024, 45, 11, 1, false⟩, ⟨3819, 3851, 1024, 45, 11, 1, false⟩,
   ⟨3851, 3883, 1024, 45, 11, 1, false⟩, ⟨3883, 3931, 1024, 45, 11, 1, false⟩]
private theorem m8a_27b_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_27b_pPos m8a_27b_pNeg m8a_27b_pPosCol m8a_27b_pNegCol
      1032 1034 2515 2520 2000 2 48 1 3931 1024 3275 1024 m8a_27b_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g0_23 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_27b_od2_g0 :
    OnRect 1032 1034 2515 2520 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_27b_alpha 48 1 2
        3275 1024 3931 1024) :=
  m8a_27b_gOddSeg 2 3275 1024 (by decide) 3931 1024 (by decide)
    m8a_27b_od2_g0_boxes rfl m8a_27b_od2_g0_ok

private theorem m8a_27b_od2_g1_0 :
    m8a_27b_odBoxOk 2
      ⟨4466, 4515, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od2_g1_1 :
    m8a_27b_odBoxOk 2
      ⟨4515, 4564, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od2_g1_2 :
    m8a_27b_odBoxOk 2
      ⟨4564, 4613, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od2_g1_3 :
    m8a_27b_odBoxOk 2
      ⟨4613, 4662, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od2_g1_4 :
    m8a_27b_odBoxOk 2
      ⟨4662, 4711, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od2_g1_5 :
    m8a_27b_odBoxOk 2
      ⟨4711, 4760, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od2_g1_6 :
    m8a_27b_odBoxOk 2
      ⟨4760, 4809, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od2_g1_7 :
    m8a_27b_odBoxOk 2
      ⟨4809, 4858, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od2_g1_8 :
    m8a_27b_odBoxOk 2
      ⟨4858, 4907, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od2_g1_9 :
    m8a_27b_odBoxOk 2
      ⟨9814, 9863, 2048, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od2_g1_10 :
    m8a_27b_odBoxOk 2
      ⟨9863, 9912, 2048, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od2_g1_11 :
    m8a_27b_odBoxOk 2
      ⟨9912, 9961, 2048, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od2_g1_12 :
    m8a_27b_odBoxOk 2
      ⟨9961, 10010, 2048, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od2_g1_13 :
    m8a_27b_odBoxOk 2
      ⟨5005, 5054, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od2_g1_14 :
    m8a_27b_odBoxOk 2
      ⟨5054, 5103, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od2_g1_15 :
    m8a_27b_odBoxOk 2
      ⟨5103, 5152, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od2_g1_16 :
    m8a_27b_odBoxOk 2
      ⟨5152, 5201, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od2_g1_17 :
    m8a_27b_odBoxOk 2
      ⟨5201, 5250, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private def m8a_27b_od2_g1_boxes : List OddFastBox :=
  [⟨4466, 4515, 1024, 44, 11, 1, false⟩, ⟨4515, 4564, 1024, 44, 11, 1, false⟩,
   ⟨4564, 4613, 1024, 44, 11, 1, false⟩, ⟨4613, 4662, 1024, 44, 11, 1, false⟩,
   ⟨4662, 4711, 1024, 44, 11, 1, false⟩, ⟨4711, 4760, 1024, 44, 12, 1, false⟩,
   ⟨4760, 4809, 1024, 44, 12, 1, false⟩, ⟨4809, 4858, 1024, 44, 13, 1, false⟩,
   ⟨4858, 4907, 1024, 44, 13, 1, false⟩, ⟨9814, 9863, 2048, 44, 11, 1, false⟩,
   ⟨9863, 9912, 2048, 44, 11, 1, false⟩, ⟨9912, 9961, 2048, 44, 11, 1, false⟩,
   ⟨9961, 10010, 2048, 44, 11, 1, false⟩, ⟨5005, 5054, 1024, 44, 13, 1, false⟩,
   ⟨5054, 5103, 1024, 44, 12, 1, false⟩, ⟨5103, 5152, 1024, 44, 12, 1, false⟩,
   ⟨5152, 5201, 1024, 43, 11, 1, false⟩, ⟨5201, 5250, 1024, 43, 11, 1, false⟩]
private theorem m8a_27b_od2_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_27b_pPos m8a_27b_pNeg m8a_27b_pPosCol m8a_27b_pNegCol
      1032 1034 2515 2520 2000 2 48 1 5250 1024 4466 1024 m8a_27b_od2_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od2_g1_17 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_27b_od2_g1 :
    OnRect 1032 1034 2515 2520 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_27b_alpha 48 1 2
        4466 1024 5250 1024) :=
  m8a_27b_gOddSeg 2 4466 1024 (by decide) 5250 1024 (by decide)
    m8a_27b_od2_g1_boxes rfl m8a_27b_od2_g1_ok

private theorem m8a_27b_od3_g0_0 :
    m8a_27b_odBoxOk 3
      ⟨128, 129, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od3_g0_1 :
    m8a_27b_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private def m8a_27b_od3_g0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 13, 1, true⟩, ⟨129, 130, 32, 44, 12, 1, true⟩]
private theorem m8a_27b_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_27b_pPos m8a_27b_pNeg m8a_27b_pPosCol m8a_27b_pNegCol
      1032 1034 2515 2520 2000 3 48 1 130 32 128 32 m8a_27b_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od3_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_27b_od3_g0 :
    OnRect 1032 1034 2515 2520 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_27b_alpha 48 1 3
        128 32 130 32) :=
  m8a_27b_gOddSeg 3 128 32 (by decide) 130 32 (by decide)
    m8a_27b_od3_g0_boxes rfl m8a_27b_od3_g0_ok

private theorem m8a_27b_od3_g1_0 :
    m8a_27b_odBoxOk 3
      ⟨2137, 2169, 512, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od3_g1_1 :
    m8a_27b_odBoxOk 3
      ⟨2169, 2185, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od3_g1_2 :
    m8a_27b_odBoxOk 3
      ⟨2185, 2201, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od3_g1_3 :
    m8a_27b_odBoxOk 3
      ⟨2201, 2217, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od3_g1_4 :
    m8a_27b_odBoxOk 3
      ⟨2217, 2233, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od3_g1_5 :
    m8a_27b_odBoxOk 3
      ⟨2233, 2249, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od3_g1_6 :
    m8a_27b_odBoxOk 3
      ⟨2249, 2265, 512, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od3_g1_7 :
    m8a_27b_odBoxOk 3
      ⟨2265, 2281, 512, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od3_g1_8 :
    m8a_27b_odBoxOk 3
      ⟨2281, 2297, 512, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od3_g1_9 :
    m8a_27b_odBoxOk 3
      ⟨2297, 2313, 512, 44, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od3_g1_10 :
    m8a_27b_odBoxOk 3
      ⟨2313, 2321, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od3_g1_11 :
    m8a_27b_odBoxOk 3
      ⟨2321, 2329, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od3_g1_12 :
    m8a_27b_odBoxOk 3
      ⟨2329, 2337, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od3_g1_13 :
    m8a_27b_odBoxOk 3
      ⟨2337, 2345, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od3_g1_14 :
    m8a_27b_odBoxOk 3
      ⟨2345, 2353, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od3_g1_15 :
    m8a_27b_odBoxOk 3
      ⟨2353, 2361, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od3_g1_16 :
    m8a_27b_odBoxOk 3
      ⟨2361, 2369, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od3_g1_17 :
    m8a_27b_odBoxOk 3
      ⟨2369, 2377, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od3_g1_18 :
    m8a_27b_odBoxOk 3
      ⟨2377, 2385, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od3_g1_19 :
    m8a_27b_odBoxOk 3
      ⟨2385, 2393, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od3_g1_20 :
    m8a_27b_odBoxOk 3
      ⟨2393, 2401, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od3_g1_21 :
    m8a_27b_odBoxOk 3
      ⟨2401, 2409, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od3_g1_22 :
    m8a_27b_odBoxOk 3
      ⟨2409, 2417, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od3_g1_23 :
    m8a_27b_odBoxOk 3
      ⟨2417, 2433, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od3_g1_24 :
    m8a_27b_odBoxOk 3
      ⟨2433, 2449, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od3_g1_25 :
    m8a_27b_odBoxOk 3
      ⟨2449, 2465, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od3_g1_26 :
    m8a_27b_odBoxOk 3
      ⟨2465, 2481, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od3_g1_27 :
    m8a_27b_odBoxOk 3
      ⟨2481, 2497, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od3_g1_28 :
    m8a_27b_odBoxOk 3
      ⟨2497, 2521, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m8a_27b_od3_g1_boxes : List OddFastBox :=
  [⟨2137, 2169, 512, 44, 13, 4, true⟩, ⟨2169, 2185, 512, 44, 12, 1, true⟩,
   ⟨2185, 2201, 512, 44, 12, 1, true⟩, ⟨2201, 2217, 512, 44, 12, 1, true⟩,
   ⟨2217, 2233, 512, 44, 12, 1, true⟩, ⟨2233, 2249, 512, 44, 12, 1, true⟩,
   ⟨2249, 2265, 512, 44, 12, 1, true⟩, ⟨2265, 2281, 512, 44, 13, 1, true⟩,
   ⟨2281, 2297, 512, 44, 14, 1, true⟩, ⟨2297, 2313, 512, 44, 17, 1, true⟩,
   ⟨2313, 2321, 512, 44, 13, 1, false⟩, ⟨2321, 2329, 512, 44, 14, 1, false⟩,
   ⟨2329, 2337, 512, 44, 14, 1, false⟩, ⟨2337, 2345, 512, 44, 14, 1, false⟩,
   ⟨2345, 2353, 512, 44, 14, 1, false⟩, ⟨2353, 2361, 512, 44, 14, 1, false⟩,
   ⟨2361, 2369, 512, 44, 13, 1, false⟩, ⟨2369, 2377, 512, 44, 13, 1, false⟩,
   ⟨2377, 2385, 512, 44, 13, 1, false⟩, ⟨2385, 2393, 512, 44, 12, 1, false⟩,
   ⟨2393, 2401, 512, 44, 12, 1, false⟩, ⟨2401, 2409, 512, 44, 12, 1, false⟩,
   ⟨2409, 2417, 512, 44, 12, 1, false⟩, ⟨2417, 2433, 512, 44, 14, 1, false⟩,
   ⟨2433, 2449, 512, 44, 12, 1, false⟩, ⟨2449, 2465, 512, 44, 12, 1, false⟩,
   ⟨2465, 2481, 512, 44, 11, 1, false⟩, ⟨2481, 2497, 512, 44, 11, 1, false⟩,
   ⟨2497, 2521, 512, 44, 12, 1, false⟩]
private theorem m8a_27b_od3_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_27b_pPos m8a_27b_pNeg m8a_27b_pPosCol m8a_27b_pNegCol
      1032 1034 2515 2520 2000 3 48 1 2521 512 2137 512 m8a_27b_od3_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od3_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od3_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od3_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od3_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od3_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od3_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od3_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od3_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od3_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od3_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od3_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od3_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od3_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od3_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od3_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od3_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od3_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od3_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od3_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od3_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od3_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od3_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od3_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od3_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od3_g1_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od3_g1_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od3_g1_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od3_g1_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od3_g1_28 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_27b_od3_g1 :
    OnRect 1032 1034 2515 2520 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_27b_alpha 48 1 3
        2137 512 2521 512) :=
  m8a_27b_gOddSeg 3 2137 512 (by decide) 2521 512 (by decide)
    m8a_27b_od3_g1_boxes rfl m8a_27b_od3_g1_ok

private theorem m8a_27b_od4_g0_0 :
    m8a_27b_odBoxOk 4
      ⟨2932, 2951, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od4_g0_1 :
    m8a_27b_odBoxOk 4
      ⟨2951, 2970, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od4_g0_2 :
    m8a_27b_odBoxOk 4
      ⟨2970, 2989, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od4_g0_3 :
    m8a_27b_odBoxOk 4
      ⟨2989, 3008, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od4_g0_4 :
    m8a_27b_odBoxOk 4
      ⟨3008, 3027, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od4_g0_5 :
    m8a_27b_odBoxOk 4
      ⟨3027, 3046, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od4_g0_6 :
    m8a_27b_odBoxOk 4
      ⟨3046, 3065, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od4_g0_7 :
    m8a_27b_odBoxOk 4
      ⟨3065, 3084, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private def m8a_27b_od4_g0_boxes : List OddFastBox :=
  [⟨2932, 2951, 512, 43, 11, 1, false⟩, ⟨2951, 2970, 512, 43, 12, 1, false⟩,
   ⟨2970, 2989, 512, 43, 12, 1, false⟩, ⟨2989, 3008, 512, 43, 12, 1, false⟩,
   ⟨3008, 3027, 512, 43, 12, 1, false⟩, ⟨3027, 3046, 512, 43, 12, 1, false⟩,
   ⟨3046, 3065, 512, 43, 11, 1, false⟩, ⟨3065, 3084, 512, 43, 11, 1, false⟩]
private theorem m8a_27b_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_27b_pPos m8a_27b_pNeg m8a_27b_pPosCol m8a_27b_pNegCol
      1032 1034 2515 2520 2000 4 48 1 3084 512 2932 512 m8a_27b_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od4_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_27b_od4_g0 :
    OnRect 1032 1034 2515 2520 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_27b_alpha 48 1 4
        2932 512 3084 512) :=
  m8a_27b_gOddSeg 4 2932 512 (by decide) 3084 512 (by decide)
    m8a_27b_od4_g0_boxes rfl m8a_27b_od4_g0_ok

private theorem m8a_27b_od5_g0_0 :
    m8a_27b_odBoxOk 5
      ⟨6503, 6529, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od5_g0_1 :
    m8a_27b_odBoxOk 5
      ⟨6529, 6555, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od5_g0_2 :
    m8a_27b_odBoxOk 5
      ⟨6555, 6581, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od5_g0_3 :
    m8a_27b_odBoxOk 5
      ⟨6581, 6607, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od5_g0_4 :
    m8a_27b_odBoxOk 5
      ⟨6607, 6633, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od5_g0_5 :
    m8a_27b_odBoxOk 5
      ⟨6633, 6659, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od5_g0_6 :
    m8a_27b_odBoxOk 5
      ⟨6659, 6685, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_27b_od5_g0_7 :
    m8a_27b_odBoxOk 5
      ⟨6685, 6711, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private def m8a_27b_od5_g0_boxes : List OddFastBox :=
  [⟨6503, 6529, 1024, 42, 11, 1, true⟩, ⟨6529, 6555, 1024, 42, 12, 1, true⟩,
   ⟨6555, 6581, 1024, 42, 12, 1, true⟩, ⟨6581, 6607, 1024, 42, 12, 1, true⟩,
   ⟨6607, 6633, 1024, 42, 12, 1, true⟩, ⟨6633, 6659, 1024, 42, 12, 1, true⟩,
   ⟨6659, 6685, 1024, 42, 12, 1, false⟩, ⟨6685, 6711, 1024, 42, 11, 1, false⟩]
private theorem m8a_27b_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_27b_pPos m8a_27b_pNeg m8a_27b_pPosCol m8a_27b_pNegCol
      1032 1034 2515 2520 2000 5 48 1 6711 1024 6503 1024 m8a_27b_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od5_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_27b_od5_g0 :
    OnRect 1032 1034 2515 2520 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_27b_alpha 48 1 5
        6503 1024 6711 1024) :=
  m8a_27b_gOddSeg 5 6503 1024 (by decide) 6711 1024 (by decide)
    m8a_27b_od5_g0_boxes rfl m8a_27b_od5_g0_ok

private theorem m8a_27b_od6_g0_0 :
    m8a_27b_odBoxOk 6
      ⟨3726, 3741, 512, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od6_g0_1 :
    m8a_27b_odBoxOk 6
      ⟨3741, 3756, 512, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od6_g0_2 :
    m8a_27b_odBoxOk 6
      ⟨3756, 3771, 512, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od6_g0_3 :
    m8a_27b_odBoxOk 6
      ⟨3771, 3786, 512, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od6_g0_4 :
    m8a_27b_odBoxOk 6
      ⟨3786, 3801, 512, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od6_g0_5 :
    m8a_27b_odBoxOk 6
      ⟨3801, 3816, 512, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od6_g0_6 :
    m8a_27b_odBoxOk 6
      ⟨3816, 3831, 512, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_27b_od6_g0_7 :
    m8a_27b_odBoxOk 6
      ⟨3831, 3846, 512, 41, 11, 1, true⟩ = true := by
  decide +kernel
private def m8a_27b_od6_g0_boxes : List OddFastBox :=
  [⟨3726, 3741, 512, 41, 11, 1, true⟩, ⟨3741, 3756, 512, 41, 12, 1, true⟩,
   ⟨3756, 3771, 512, 41, 13, 1, true⟩, ⟨3771, 3786, 512, 41, 13, 1, true⟩,
   ⟨3786, 3801, 512, 41, 13, 1, true⟩, ⟨3801, 3816, 512, 41, 13, 1, true⟩,
   ⟨3816, 3831, 512, 41, 12, 1, true⟩, ⟨3831, 3846, 512, 41, 11, 1, true⟩]
private theorem m8a_27b_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_27b_pPos m8a_27b_pNeg m8a_27b_pPosCol m8a_27b_pNegCol
      1032 1034 2515 2520 2000 6 48 1 3846 512 3726 512 m8a_27b_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od6_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_27b_od6_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_27b_od6_g0 :
    OnRect 1032 1034 2515 2520 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_27b_alpha 48 1 6
        3726 512 3846 512) :=
  m8a_27b_gOddSeg 6 3726 512 (by decide) 3846 512 (by decide)
    m8a_27b_od6_g0_boxes rfl m8a_27b_od6_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
