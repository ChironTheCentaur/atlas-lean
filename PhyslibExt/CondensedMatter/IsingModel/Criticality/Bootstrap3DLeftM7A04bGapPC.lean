/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A04bCore

/-!
# Tile-level gap boxes for `m7a_04b` (windows the parent `pcp097` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7a_04b_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7a_04b_m11 m7a_04b_m12 m7a_04b_m22
      m7a_04b_m11Col m7a_04b_m12Col m7a_04b_m22Col
      m7a_04b_hsI m7a_04b_hσI m7a_04b_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1024 1027 2445 2450 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7a_04b_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_04b_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7a_04b_m11 m7a_04b_m12 m7a_04b_m22
    m7a_04b_m11Col m7a_04b_m12Col m7a_04b_m22Col
    (by decide) (by decide) (by decide) m7a_04b_mat_ok
    m7a_04b_m11Col_ok m7a_04b_m12Col_ok m7a_04b_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7a_04b_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7a_04b_pPos m7a_04b_pNeg
      m7a_04b_pPosCol m7a_04b_pNegCol
      1024 1027 2445 2450 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1024 1027 2445 2450 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_04b_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7a_04b_δ0I.Mem s35_scale
      (((2445 + 2450 - (1024 + 1027) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7a_04b_hδI.Mem s35_scale
      (((2450 - 2445 + (1027 - 1024) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_04b_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_04b_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7a_04b_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7a_04b_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_04b_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7a_04b_psi_ok
    m7a_04b_pPosCol_ok m7a_04b_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7a_04b_od2_g0_0 :
    m7a_04b_odBoxOk 2
      ⟨3389, 3420, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_04b_od2_g0_1 :
    m7a_04b_odBoxOk 2
      ⟨3420, 3451, 1024, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_04b_od2_g0_2 :
    m7a_04b_odBoxOk 2
      ⟨3451, 3482, 1024, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_04b_od2_g0_3 :
    m7a_04b_odBoxOk 2
      ⟨6964, 6995, 2048, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_04b_od2_g0_4 :
    m7a_04b_odBoxOk 2
      ⟨6995, 7026, 2048, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_04b_od2_g0_5 :
    m7a_04b_odBoxOk 2
      ⟨7026, 7057, 2048, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_04b_od2_g0_6 :
    m7a_04b_odBoxOk 2
      ⟨7057, 7088, 2048, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_04b_od2_g0_7 :
    m7a_04b_odBoxOk 2
      ⟨7088, 7119, 2048, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_04b_od2_g0_8 :
    m7a_04b_odBoxOk 2
      ⟨7119, 7150, 2048, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_04b_od2_g0_9 :
    m7a_04b_odBoxOk 2
      ⟨7150, 7181, 2048, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_04b_od2_g0_10 :
    m7a_04b_odBoxOk 2
      ⟨14362, 14393, 4096, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_04b_od2_g0_11 :
    m7a_04b_odBoxOk 2
      ⟨14393, 14455, 4096, 45, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_04b_od2_g0_12 :
    m7a_04b_odBoxOk 2
      ⟨14455, 14517, 4096, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_04b_od2_g0_13 :
    m7a_04b_odBoxOk 2
      ⟨14517, 14579, 4096, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_04b_od2_g0_14 :
    m7a_04b_odBoxOk 2
      ⟨14579, 14641, 4096, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_04b_od2_g0_15 :
    m7a_04b_odBoxOk 2
      ⟨14641, 14703, 4096, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_04b_od2_g0_16 :
    m7a_04b_odBoxOk 2
      ⟨14703, 14765, 4096, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_04b_od2_g0_17 :
    m7a_04b_odBoxOk 2
      ⟨14765, 14827, 4096, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_04b_od2_g0_18 :
    m7a_04b_odBoxOk 2
      ⟨14827, 14889, 4096, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_04b_od2_g0_19 :
    m7a_04b_odBoxOk 2
      ⟨14889, 14951, 4096, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_04b_od2_g0_20 :
    m7a_04b_odBoxOk 2
      ⟨14951, 15075, 4096, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_04b_od2_g0_21 :
    m7a_04b_odBoxOk 2
      ⟨15075, 15199, 4096, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_04b_od2_g0_22 :
    m7a_04b_odBoxOk 2
      ⟨15199, 15323, 4096, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_04b_od2_g0_23 :
    m7a_04b_odBoxOk 2
      ⟨30646, 30863, 8192, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_04b_od2_g0_24 :
    m7a_04b_odBoxOk 2
      ⟨30863, 31080, 8192, 45, 11, 1, false⟩ = true := by
  decide +kernel
private def m7a_04b_od2_g0_boxes : List OddFastBox :=
  [⟨3389, 3420, 1024, 45, 13, 1, true⟩, ⟨3420, 3451, 1024, 45, 14, 1, true⟩,
   ⟨3451, 3482, 1024, 45, 15, 4, true⟩, ⟨6964, 6995, 2048, 45, 14, 1, true⟩,
   ⟨6995, 7026, 2048, 45, 15, 1, true⟩, ⟨7026, 7057, 2048, 45, 15, 1, true⟩,
   ⟨7057, 7088, 2048, 45, 16, 1, true⟩, ⟨7088, 7119, 2048, 45, 16, 1, true⟩,
   ⟨7119, 7150, 2048, 45, 15, 1, true⟩, ⟨7150, 7181, 2048, 45, 15, 1, true⟩,
   ⟨14362, 14393, 4096, 51, 13, 1, false⟩, ⟨14393, 14455, 4096, 45, 17, 1, false⟩,
   ⟨14455, 14517, 4096, 45, 14, 1, false⟩, ⟨14517, 14579, 4096, 45, 13, 1, false⟩,
   ⟨14579, 14641, 4096, 45, 13, 1, false⟩, ⟨14641, 14703, 4096, 45, 13, 1, false⟩,
   ⟨14703, 14765, 4096, 45, 13, 1, false⟩, ⟨14765, 14827, 4096, 45, 12, 1, false⟩,
   ⟨14827, 14889, 4096, 45, 12, 1, false⟩, ⟨14889, 14951, 4096, 45, 12, 1, false⟩,
   ⟨14951, 15075, 4096, 45, 14, 1, false⟩, ⟨15075, 15199, 4096, 45, 13, 1, false⟩,
   ⟨15199, 15323, 4096, 45, 12, 1, false⟩, ⟨30646, 30863, 8192, 45, 12, 1, false⟩,
   ⟨30863, 31080, 8192, 45, 11, 1, false⟩]
private theorem m7a_04b_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_04b_pPos m7a_04b_pNeg m7a_04b_pPosCol m7a_04b_pNegCol
      1024 1027 2445 2450 2000 2 48 1 31080 8192 3389 1024 m7a_04b_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od2_g0_24 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_04b_od2_g0 :
    OnRect 1024 1027 2445 2450 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_04b_alpha 48 1 2
        3389 1024 31080 8192) :=
  m7a_04b_gOddSeg 2 3389 1024 (by decide) 31080 8192 (by decide)
    m7a_04b_od2_g0_boxes rfl m7a_04b_od2_g0_ok

private theorem m7a_04b_od3_g0_0 :
    m7a_04b_odBoxOk 3
      ⟨4442, 4471, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_04b_od3_g0_1 :
    m7a_04b_odBoxOk 3
      ⟨4471, 4500, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_04b_od3_g0_2 :
    m7a_04b_odBoxOk 3
      ⟨4500, 4529, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_04b_od3_g0_3 :
    m7a_04b_odBoxOk 3
      ⟨4529, 4558, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_04b_od3_g0_4 :
    m7a_04b_odBoxOk 3
      ⟨4558, 4587, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_04b_od3_g0_5 :
    m7a_04b_odBoxOk 3
      ⟨4587, 4616, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_04b_od3_g0_6 :
    m7a_04b_odBoxOk 3
      ⟨9232, 9261, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_04b_od3_g0_7 :
    m7a_04b_odBoxOk 3
      ⟨9261, 9290, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_04b_od3_g0_8 :
    m7a_04b_odBoxOk 3
      ⟨9290, 9319, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_04b_od3_g0_9 :
    m7a_04b_odBoxOk 3
      ⟨9319, 9348, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_04b_od3_g0_10 :
    m7a_04b_odBoxOk 3
      ⟨9348, 9377, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_04b_od3_g0_11 :
    m7a_04b_odBoxOk 3
      ⟨9377, 9406, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_04b_od3_g0_12 :
    m7a_04b_odBoxOk 3
      ⟨9406, 9435, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_04b_od3_g0_13 :
    m7a_04b_odBoxOk 3
      ⟨9435, 9464, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_04b_od3_g0_14 :
    m7a_04b_odBoxOk 3
      ⟨9464, 9493, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_04b_od3_g0_15 :
    m7a_04b_odBoxOk 3
      ⟨9493, 9522, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_04b_od3_g0_16 :
    m7a_04b_odBoxOk 3
      ⟨9522, 9551, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_04b_od3_g0_17 :
    m7a_04b_odBoxOk 3
      ⟨9551, 9609, 2048, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_04b_od3_g0_18 :
    m7a_04b_odBoxOk 3
      ⟨9609, 9667, 2048, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_04b_od3_g0_19 :
    m7a_04b_odBoxOk 3
      ⟨9667, 9725, 2048, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_04b_od3_g0_20 :
    m7a_04b_odBoxOk 3
      ⟨19450, 19537, 4096, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_04b_od3_g0_21 :
    m7a_04b_odBoxOk 3
      ⟨19537, 19624, 4096, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def m7a_04b_od3_g0_boxes : List OddFastBox :=
  [⟨4442, 4471, 1024, 44, 12, 1, true⟩, ⟨4471, 4500, 1024, 44, 13, 1, true⟩,
   ⟨4500, 4529, 1024, 44, 13, 1, true⟩, ⟨4529, 4558, 1024, 44, 14, 1, true⟩,
   ⟨4558, 4587, 1024, 44, 14, 1, true⟩, ⟨4587, 4616, 1024, 44, 14, 1, true⟩,
   ⟨9232, 9261, 2048, 44, 13, 1, false⟩, ⟨9261, 9290, 2048, 44, 13, 1, false⟩,
   ⟨9290, 9319, 2048, 44, 13, 1, false⟩, ⟨9319, 9348, 2048, 44, 13, 1, false⟩,
   ⟨9348, 9377, 2048, 44, 13, 1, false⟩, ⟨9377, 9406, 2048, 44, 13, 1, false⟩,
   ⟨9406, 9435, 2048, 44, 12, 1, false⟩, ⟨9435, 9464, 2048, 44, 12, 1, false⟩,
   ⟨9464, 9493, 2048, 44, 12, 1, false⟩, ⟨9493, 9522, 2048, 44, 12, 1, false⟩,
   ⟨9522, 9551, 2048, 44, 12, 1, false⟩, ⟨9551, 9609, 2048, 44, 14, 1, false⟩,
   ⟨9609, 9667, 2048, 44, 13, 1, false⟩, ⟨9667, 9725, 2048, 44, 12, 1, false⟩,
   ⟨19450, 19537, 4096, 44, 12, 1, false⟩, ⟨19537, 19624, 4096, 44, 11, 1, false⟩]
private theorem m7a_04b_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_04b_pPos m7a_04b_pNeg m7a_04b_pPosCol m7a_04b_pNegCol
      1024 1027 2445 2450 2000 3 48 1 19624 4096 4442 1024 m7a_04b_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_04b_od3_g0_21 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_04b_od3_g0 :
    OnRect 1024 1027 2445 2450 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_04b_alpha 48 1 3
        4442 1024 19624 4096) :=
  m7a_04b_gOddSeg 3 4442 1024 (by decide) 19624 4096 (by decide)
    m7a_04b_od3_g0_boxes rfl m7a_04b_od3_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
