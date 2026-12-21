/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B11bCore

/-!
# Tile-level gap boxes for `m5b_11b` (windows the parent `pcp095` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m5b_11b_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m5b_11b_m11 m5b_11b_m12 m5b_11b_m22
      m5b_11b_m11Col m5b_11b_m12Col m5b_11b_m22Col
      m5b_11b_hsI m5b_11b_hσI m5b_11b_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1018 1021 2595 2600 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m5b_11b_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m5b_11b_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m5b_11b_m11 m5b_11b_m12 m5b_11b_m22
    m5b_11b_m11Col m5b_11b_m12Col m5b_11b_m22Col
    (by decide) (by decide) (by decide) m5b_11b_mat_ok
    m5b_11b_m11Col_ok m5b_11b_m12Col_ok m5b_11b_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m5b_11b_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m5b_11b_pPos m5b_11b_pNeg
      m5b_11b_pPosCol m5b_11b_pNegCol
      1018 1021 2595 2600 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1018 1021 2595 2600 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_11b_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m5b_11b_δ0I.Mem s35_scale
      (((2595 + 2600 - (1018 + 1021) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m5b_11b_hδI.Mem s35_scale
      (((2600 - 2595 + (1021 - 1018) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m5b_11b_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m5b_11b_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m5b_11b_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m5b_11b_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m5b_11b_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m5b_11b_psi_ok
    m5b_11b_pPosCol_ok m5b_11b_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m5b_11b_od2_g0_0 :
    m5b_11b_odBoxOk 2
      ⟨3649, 3681, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od2_g0_1 :
    m5b_11b_odBoxOk 2
      ⟨3681, 3713, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od2_g0_2 :
    m5b_11b_odBoxOk 2
      ⟨3713, 3745, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od2_g0_3 :
    m5b_11b_odBoxOk 2
      ⟨3745, 3777, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od2_g0_4 :
    m5b_11b_odBoxOk 2
      ⟨3777, 3809, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od2_g0_5 :
    m5b_11b_odBoxOk 2
      ⟨3809, 3841, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od2_g0_6 :
    m5b_11b_odBoxOk 2
      ⟨3841, 3873, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od2_g0_7 :
    m5b_11b_odBoxOk 2
      ⟨3873, 3905, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od2_g0_8 :
    m5b_11b_odBoxOk 2
      ⟨3905, 3937, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od2_g0_9 :
    m5b_11b_odBoxOk 2
      ⟨3937, 3969, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od2_g0_10 :
    m5b_11b_odBoxOk 2
      ⟨3969, 4001, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od2_g0_11 :
    m5b_11b_odBoxOk 2
      ⟨4001, 4033, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od2_g0_12 :
    m5b_11b_odBoxOk 2
      ⟨4033, 4065, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od2_g0_13 :
    m5b_11b_odBoxOk 2
      ⟨4065, 4097, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od2_g0_14 :
    m5b_11b_odBoxOk 2
      ⟨4097, 4129, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od2_g0_15 :
    m5b_11b_odBoxOk 2
      ⟨4129, 4161, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od2_g0_16 :
    m5b_11b_odBoxOk 2
      ⟨4161, 4193, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od2_g0_17 :
    m5b_11b_odBoxOk 2
      ⟨4193, 4225, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od2_g0_18 :
    m5b_11b_odBoxOk 2
      ⟨4225, 4257, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od2_g0_19 :
    m5b_11b_odBoxOk 2
      ⟨4257, 4289, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od2_g0_20 :
    m5b_11b_odBoxOk 2
      ⟨4289, 4321, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od2_g0_21 :
    m5b_11b_odBoxOk 2
      ⟨4321, 4353, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od2_g0_22 :
    m5b_11b_odBoxOk 2
      ⟨4353, 4385, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od2_g0_23 :
    m5b_11b_odBoxOk 2
      ⟨4385, 4417, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od2_g0_24 :
    m5b_11b_odBoxOk 2
      ⟨4417, 4449, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od2_g0_25 :
    m5b_11b_odBoxOk 2
      ⟨4449, 4481, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od2_g0_26 :
    m5b_11b_odBoxOk 2
      ⟨4481, 4513, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od2_g0_27 :
    m5b_11b_odBoxOk 2
      ⟨4513, 4545, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od2_g0_28 :
    m5b_11b_odBoxOk 2
      ⟨4545, 4577, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od2_g0_29 :
    m5b_11b_odBoxOk 2
      ⟨4577, 4609, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od2_g0_30 :
    m5b_11b_odBoxOk 2
      ⟨4609, 4641, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od2_g0_31 :
    m5b_11b_odBoxOk 2
      ⟨4641, 4673, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od2_g0_32 :
    m5b_11b_odBoxOk 2
      ⟨4673, 4705, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od2_g0_33 :
    m5b_11b_odBoxOk 2
      ⟨4705, 4737, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od2_g0_34 :
    m5b_11b_odBoxOk 2
      ⟨4737, 4769, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od2_g0_35 :
    m5b_11b_odBoxOk 2
      ⟨4769, 4801, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od2_g0_36 :
    m5b_11b_odBoxOk 2
      ⟨4801, 4833, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def m5b_11b_od2_g0_boxes : List OddFastBox :=
  [⟨3649, 3681, 1024, 45, 11, 1, false⟩, ⟨3681, 3713, 1024, 45, 11, 1, false⟩,
   ⟨3713, 3745, 1024, 45, 11, 1, false⟩, ⟨3745, 3777, 1024, 45, 11, 1, false⟩,
   ⟨3777, 3809, 1024, 45, 11, 1, false⟩, ⟨3809, 3841, 1024, 45, 11, 1, false⟩,
   ⟨3841, 3873, 1024, 45, 11, 1, false⟩, ⟨3873, 3905, 1024, 45, 11, 1, false⟩,
   ⟨3905, 3937, 1024, 45, 11, 1, false⟩, ⟨3937, 3969, 1024, 45, 11, 1, false⟩,
   ⟨3969, 4001, 1024, 45, 11, 1, false⟩, ⟨4001, 4033, 1024, 45, 11, 1, false⟩,
   ⟨4033, 4065, 1024, 45, 11, 1, false⟩, ⟨4065, 4097, 1024, 45, 11, 1, false⟩,
   ⟨4097, 4129, 1024, 44, 11, 1, false⟩, ⟨4129, 4161, 1024, 44, 11, 1, false⟩,
   ⟨4161, 4193, 1024, 44, 11, 1, false⟩, ⟨4193, 4225, 1024, 44, 11, 1, false⟩,
   ⟨4225, 4257, 1024, 44, 11, 1, false⟩, ⟨4257, 4289, 1024, 44, 11, 1, false⟩,
   ⟨4289, 4321, 1024, 44, 12, 1, false⟩, ⟨4321, 4353, 1024, 44, 12, 1, false⟩,
   ⟨4353, 4385, 1024, 44, 12, 1, false⟩, ⟨4385, 4417, 1024, 44, 12, 1, false⟩,
   ⟨4417, 4449, 1024, 44, 12, 1, false⟩, ⟨4449, 4481, 1024, 44, 12, 1, false⟩,
   ⟨4481, 4513, 1024, 44, 12, 1, false⟩, ⟨4513, 4545, 1024, 44, 12, 1, false⟩,
   ⟨4545, 4577, 1024, 44, 12, 1, false⟩, ⟨4577, 4609, 1024, 44, 12, 1, false⟩,
   ⟨4609, 4641, 1024, 44, 12, 1, false⟩, ⟨4641, 4673, 1024, 44, 12, 1, false⟩,
   ⟨4673, 4705, 1024, 44, 12, 1, false⟩, ⟨4705, 4737, 1024, 44, 11, 1, false⟩,
   ⟨4737, 4769, 1024, 44, 11, 1, false⟩, ⟨4769, 4801, 1024, 44, 11, 1, false⟩,
   ⟨4801, 4833, 1024, 44, 11, 1, false⟩]
private theorem m5b_11b_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_11b_pPos m5b_11b_pNeg m5b_11b_pPosCol m5b_11b_pNegCol
      1018 1021 2595 2600 2000 2 48 1 4833 1024 3649 1024 m5b_11b_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od2_g0_36 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_11b_od2_g0 :
    OnRect 1018 1021 2595 2600 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_11b_alpha 48 1 2
        3649 1024 4833 1024) :=
  m5b_11b_gOddSeg 2 3649 1024 (by decide) 4833 1024 (by decide)
    m5b_11b_od2_g0_boxes rfl m5b_11b_od2_g0_ok

private theorem m5b_11b_od3_g0_0 :
    m5b_11b_odBoxOk 3
      ⟨4447, 4497, 1024, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_11b_od3_g0_1 :
    m5b_11b_odBoxOk 3
      ⟨4497, 4522, 1024, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_11b_od3_g0_2 :
    m5b_11b_odBoxOk 3
      ⟨4522, 4547, 1024, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_11b_od3_g0_3 :
    m5b_11b_odBoxOk 3
      ⟨4547, 4572, 1024, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_11b_od3_g0_4 :
    m5b_11b_odBoxOk 3
      ⟨4572, 4597, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_11b_od3_g0_5 :
    m5b_11b_odBoxOk 3
      ⟨4597, 4622, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_11b_od3_g0_6 :
    m5b_11b_odBoxOk 3
      ⟨4622, 4647, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od3_g0_7 :
    m5b_11b_odBoxOk 3
      ⟨4647, 4672, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od3_g0_8 :
    m5b_11b_odBoxOk 3
      ⟨4672, 4697, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od3_g0_9 :
    m5b_11b_odBoxOk 3
      ⟨4697, 4722, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od3_g0_10 :
    m5b_11b_odBoxOk 3
      ⟨4722, 4747, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od3_g0_11 :
    m5b_11b_odBoxOk 3
      ⟨4747, 4772, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od3_g0_12 :
    m5b_11b_odBoxOk 3
      ⟨4772, 4797, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od3_g0_13 :
    m5b_11b_odBoxOk 3
      ⟨4797, 4822, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od3_g0_14 :
    m5b_11b_odBoxOk 3
      ⟨4822, 4847, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def m5b_11b_od3_g0_boxes : List OddFastBox :=
  [⟨4447, 4497, 1024, 44, 15, 1, true⟩, ⟨4497, 4522, 1024, 44, 11, 1, true⟩,
   ⟨4522, 4547, 1024, 44, 11, 1, true⟩, ⟨4547, 4572, 1024, 44, 11, 1, true⟩,
   ⟨4572, 4597, 1024, 44, 12, 1, true⟩, ⟨4597, 4622, 1024, 44, 12, 1, true⟩,
   ⟨4622, 4647, 1024, 44, 12, 1, false⟩, ⟨4647, 4672, 1024, 44, 12, 1, false⟩,
   ⟨4672, 4697, 1024, 44, 12, 1, false⟩, ⟨4697, 4722, 1024, 44, 12, 1, false⟩,
   ⟨4722, 4747, 1024, 44, 12, 1, false⟩, ⟨4747, 4772, 1024, 44, 12, 1, false⟩,
   ⟨4772, 4797, 1024, 44, 11, 1, false⟩, ⟨4797, 4822, 1024, 44, 11, 1, false⟩,
   ⟨4822, 4847, 1024, 44, 11, 1, false⟩]
private theorem m5b_11b_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_11b_pPos m5b_11b_pNeg m5b_11b_pPosCol m5b_11b_pNegCol
      1018 1021 2595 2600 2000 3 48 1 4847 1024 4447 1024 m5b_11b_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od3_g0_14 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_11b_od3_g0 :
    OnRect 1018 1021 2595 2600 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_11b_alpha 48 1 3
        4447 1024 4847 1024) :=
  m5b_11b_gOddSeg 3 4447 1024 (by decide) 4847 1024 (by decide)
    m5b_11b_od3_g0_boxes rfl m5b_11b_od3_g0_ok

private theorem m5b_11b_od4_g0_0 :
    m5b_11b_odBoxOk 4
      ⟨6173, 6205, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11b_od4_g0_1 :
    m5b_11b_odBoxOk 4
      ⟨6205, 6237, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private def m5b_11b_od4_g0_boxes : List OddFastBox :=
  [⟨6173, 6205, 1024, 42, 12, 1, false⟩, ⟨6205, 6237, 1024, 42, 12, 1, false⟩]
private theorem m5b_11b_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_11b_pPos m5b_11b_pNeg m5b_11b_pPosCol m5b_11b_pNegCol
      1018 1021 2595 2600 2000 4 48 1 6237 1024 6173 1024 m5b_11b_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_11b_od4_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_11b_od4_g0 :
    OnRect 1018 1021 2595 2600 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_11b_alpha 48 1 4
        6173 1024 6237 1024) :=
  m5b_11b_gOddSeg 4 6173 1024 (by decide) 6237 1024 (by decide)
    m5b_11b_od4_g0_boxes rfl m5b_11b_od4_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
