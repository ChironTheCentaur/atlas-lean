/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B15aCore

/-!
# Tile-level gap boxes for `m5b_15a` (windows the parent `pcp096` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m5b_15a_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m5b_15a_m11 m5b_15a_m12 m5b_15a_m22
      m5b_15a_m11Col m5b_15a_m12Col m5b_15a_m22Col
      m5b_15a_hsI m5b_15a_hσI m5b_15a_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1018 1021 2630 2635 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m5b_15a_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m5b_15a_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m5b_15a_m11 m5b_15a_m12 m5b_15a_m22
    m5b_15a_m11Col m5b_15a_m12Col m5b_15a_m22Col
    (by decide) (by decide) (by decide) m5b_15a_mat_ok
    m5b_15a_m11Col_ok m5b_15a_m12Col_ok m5b_15a_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m5b_15a_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m5b_15a_pPos m5b_15a_pNeg
      m5b_15a_pPosCol m5b_15a_pNegCol
      1018 1021 2630 2635 2000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 1018 1021 2630 2635 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_15a_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m5b_15a_δ0I.Mem s35_scale
      (((2630 + 2635 - (1018 + 1021) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m5b_15a_hδI.Mem s35_scale
      (((2635 - 2630 + (1021 - 1018) : ℤ) : ℝ) / ((2 * 2000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m5b_15a_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m5b_15a_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m5b_15a_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m5b_15a_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m5b_15a_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m5b_15a_psi_ok
    m5b_15a_pPosCol_ok m5b_15a_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m5b_15a_od2_g0_0 :
    m5b_15a_odBoxOk 2
      ⟨3409, 3473, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_1 :
    m5b_15a_odBoxOk 2
      ⟨3473, 3537, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_2 :
    m5b_15a_odBoxOk 2
      ⟨3537, 3569, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_3 :
    m5b_15a_odBoxOk 2
      ⟨3569, 3601, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_4 :
    m5b_15a_odBoxOk 2
      ⟨3601, 3633, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_5 :
    m5b_15a_odBoxOk 2
      ⟨3633, 3665, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_6 :
    m5b_15a_odBoxOk 2
      ⟨3665, 3697, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_7 :
    m5b_15a_odBoxOk 2
      ⟨3697, 3729, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_8 :
    m5b_15a_odBoxOk 2
      ⟨3729, 3761, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_9 :
    m5b_15a_odBoxOk 2
      ⟨3761, 3793, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_10 :
    m5b_15a_odBoxOk 2
      ⟨3793, 3825, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_11 :
    m5b_15a_odBoxOk 2
      ⟨3825, 3857, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_12 :
    m5b_15a_odBoxOk 2
      ⟨3857, 3889, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_13 :
    m5b_15a_odBoxOk 2
      ⟨3889, 3921, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_14 :
    m5b_15a_odBoxOk 2
      ⟨3921, 3953, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_15 :
    m5b_15a_odBoxOk 2
      ⟨3953, 3985, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_16 :
    m5b_15a_odBoxOk 2
      ⟨3985, 4017, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_17 :
    m5b_15a_odBoxOk 2
      ⟨4017, 4049, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_18 :
    m5b_15a_odBoxOk 2
      ⟨4049, 4081, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_19 :
    m5b_15a_odBoxOk 2
      ⟨4081, 4113, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_20 :
    m5b_15a_odBoxOk 2
      ⟨4113, 4145, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_21 :
    m5b_15a_odBoxOk 2
      ⟨4145, 4177, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_22 :
    m5b_15a_odBoxOk 2
      ⟨4177, 4209, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_23 :
    m5b_15a_odBoxOk 2
      ⟨4209, 4241, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_24 :
    m5b_15a_odBoxOk 2
      ⟨4241, 4273, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_25 :
    m5b_15a_odBoxOk 2
      ⟨4273, 4305, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_26 :
    m5b_15a_odBoxOk 2
      ⟨4305, 4337, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_27 :
    m5b_15a_odBoxOk 2
      ⟨4337, 4369, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_28 :
    m5b_15a_odBoxOk 2
      ⟨4369, 4401, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_29 :
    m5b_15a_odBoxOk 2
      ⟨4401, 4433, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_30 :
    m5b_15a_odBoxOk 2
      ⟨4433, 4465, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_31 :
    m5b_15a_odBoxOk 2
      ⟨4465, 4497, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_32 :
    m5b_15a_odBoxOk 2
      ⟨4497, 4529, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_33 :
    m5b_15a_odBoxOk 2
      ⟨4529, 4561, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_34 :
    m5b_15a_odBoxOk 2
      ⟨4561, 4593, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_35 :
    m5b_15a_odBoxOk 2
      ⟨4593, 4625, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_36 :
    m5b_15a_odBoxOk 2
      ⟨4625, 4657, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_37 :
    m5b_15a_odBoxOk 2
      ⟨4657, 4689, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_38 :
    m5b_15a_odBoxOk 2
      ⟨4689, 4721, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_39 :
    m5b_15a_odBoxOk 2
      ⟨4721, 4753, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_40 :
    m5b_15a_odBoxOk 2
      ⟨4753, 4785, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_41 :
    m5b_15a_odBoxOk 2
      ⟨4785, 4817, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_42 :
    m5b_15a_odBoxOk 2
      ⟨4817, 4849, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_43 :
    m5b_15a_odBoxOk 2
      ⟨4849, 4881, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_44 :
    m5b_15a_odBoxOk 2
      ⟨4881, 4913, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_45 :
    m5b_15a_odBoxOk 2
      ⟨4913, 4977, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od2_g0_46 :
    m5b_15a_odBoxOk 2
      ⟨4977, 4993, 1024, 44, 9, 1, false⟩ = true := by
  decide +kernel
private def m5b_15a_od2_g0_boxes : List OddFastBox :=
  [⟨3409, 3473, 1024, 45, 12, 1, true⟩, ⟨3473, 3537, 1024, 45, 15, 1, true⟩,
   ⟨3537, 3569, 1024, 45, 12, 1, true⟩, ⟨3569, 3601, 1024, 45, 12, 1, true⟩,
   ⟨3601, 3633, 1024, 45, 13, 1, false⟩, ⟨3633, 3665, 1024, 45, 13, 1, false⟩,
   ⟨3665, 3697, 1024, 45, 12, 1, false⟩, ⟨3697, 3729, 1024, 45, 12, 1, false⟩,
   ⟨3729, 3761, 1024, 45, 12, 1, false⟩, ⟨3761, 3793, 1024, 45, 12, 1, false⟩,
   ⟨3793, 3825, 1024, 45, 12, 1, false⟩, ⟨3825, 3857, 1024, 45, 12, 1, false⟩,
   ⟨3857, 3889, 1024, 45, 12, 1, false⟩, ⟨3889, 3921, 1024, 45, 12, 1, false⟩,
   ⟨3921, 3953, 1024, 45, 12, 1, false⟩, ⟨3953, 3985, 1024, 45, 12, 1, false⟩,
   ⟨3985, 4017, 1024, 45, 12, 1, false⟩, ⟨4017, 4049, 1024, 45, 12, 1, false⟩,
   ⟨4049, 4081, 1024, 45, 12, 1, false⟩, ⟨4081, 4113, 1024, 45, 12, 1, false⟩,
   ⟨4113, 4145, 1024, 44, 12, 1, false⟩, ⟨4145, 4177, 1024, 44, 12, 1, false⟩,
   ⟨4177, 4209, 1024, 44, 12, 1, false⟩, ⟨4209, 4241, 1024, 44, 12, 1, false⟩,
   ⟨4241, 4273, 1024, 44, 12, 1, false⟩, ⟨4273, 4305, 1024, 44, 12, 1, false⟩,
   ⟨4305, 4337, 1024, 44, 12, 1, false⟩, ⟨4337, 4369, 1024, 44, 13, 1, false⟩,
   ⟨4369, 4401, 1024, 44, 13, 1, false⟩, ⟨4401, 4433, 1024, 44, 13, 1, false⟩,
   ⟨4433, 4465, 1024, 44, 13, 1, false⟩, ⟨4465, 4497, 1024, 44, 13, 1, false⟩,
   ⟨4497, 4529, 1024, 44, 13, 1, false⟩, ⟨4529, 4561, 1024, 44, 13, 1, false⟩,
   ⟨4561, 4593, 1024, 44, 13, 1, false⟩, ⟨4593, 4625, 1024, 44, 12, 1, false⟩,
   ⟨4625, 4657, 1024, 44, 12, 1, false⟩, ⟨4657, 4689, 1024, 44, 12, 1, false⟩,
   ⟨4689, 4721, 1024, 44, 12, 1, false⟩, ⟨4721, 4753, 1024, 44, 11, 1, false⟩,
   ⟨4753, 4785, 1024, 44, 11, 1, false⟩, ⟨4785, 4817, 1024, 44, 11, 1, false⟩,
   ⟨4817, 4849, 1024, 44, 11, 1, false⟩, ⟨4849, 4881, 1024, 44, 10, 1, false⟩,
   ⟨4881, 4913, 1024, 44, 10, 1, false⟩, ⟨4913, 4977, 1024, 44, 12, 1, false⟩,
   ⟨4977, 4993, 1024, 44, 9, 1, false⟩]
private theorem m5b_15a_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_15a_pPos m5b_15a_pNeg m5b_15a_pPosCol m5b_15a_pNegCol
      1018 1021 2630 2635 2000 2 48 1 4993 1024 3409 1024 m5b_15a_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od2_g0_46 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_15a_od2_g0 :
    OnRect 1018 1021 2630 2635 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_15a_alpha 48 1 2
        3409 1024 4993 1024) :=
  m5b_15a_gOddSeg 2 3409 1024 (by decide) 4993 1024 (by decide)
    m5b_15a_od2_g0_boxes rfl m5b_15a_od2_g0_ok

private theorem m5b_15a_od3_g0_0 :
    m5b_15a_odBoxOk 3
      ⟨4309, 4373, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_15a_od3_g0_1 :
    m5b_15a_odBoxOk 3
      ⟨4373, 4405, 1024, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_15a_od3_g0_2 :
    m5b_15a_odBoxOk 3
      ⟨4405, 4437, 1024, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_15a_od3_g0_3 :
    m5b_15a_odBoxOk 3
      ⟨4437, 4469, 1024, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_15a_od3_g0_4 :
    m5b_15a_odBoxOk 3
      ⟨4469, 4501, 1024, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_15a_od3_g0_5 :
    m5b_15a_odBoxOk 3
      ⟨4501, 4533, 1024, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_15a_od3_g0_6 :
    m5b_15a_odBoxOk 3
      ⟨4533, 4565, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_15a_od3_g0_7 :
    m5b_15a_odBoxOk 3
      ⟨4565, 4597, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_15a_od3_g0_8 :
    m5b_15a_odBoxOk 3
      ⟨4597, 4629, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_15a_od3_g0_9 :
    m5b_15a_odBoxOk 3
      ⟨4629, 4645, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od3_g0_10 :
    m5b_15a_odBoxOk 3
      ⟨4645, 4677, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od3_g0_11 :
    m5b_15a_odBoxOk 3
      ⟨4677, 4709, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od3_g0_12 :
    m5b_15a_odBoxOk 3
      ⟨4709, 4741, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od3_g0_13 :
    m5b_15a_odBoxOk 3
      ⟨4741, 4773, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od3_g0_14 :
    m5b_15a_odBoxOk 3
      ⟨4773, 4805, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od3_g0_15 :
    m5b_15a_odBoxOk 3
      ⟨4805, 4837, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od3_g0_16 :
    m5b_15a_odBoxOk 3
      ⟨4837, 4869, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od3_g0_17 :
    m5b_15a_odBoxOk 3
      ⟨4869, 4901, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od3_g0_18 :
    m5b_15a_odBoxOk 3
      ⟨4901, 4933, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od3_g0_19 :
    m5b_15a_odBoxOk 3
      ⟨4933, 4965, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od3_g0_20 :
    m5b_15a_odBoxOk 3
      ⟨4965, 4997, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od3_g0_21 :
    m5b_15a_odBoxOk 3
      ⟨4997, 5029, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od3_g0_22 :
    m5b_15a_odBoxOk 3
      ⟨5029, 5061, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private def m5b_15a_od3_g0_boxes : List OddFastBox :=
  [⟨4309, 4373, 1024, 44, 14, 1, true⟩, ⟨4373, 4405, 1024, 44, 11, 1, true⟩,
   ⟨4405, 4437, 1024, 44, 11, 1, true⟩, ⟨4437, 4469, 1024, 44, 11, 1, true⟩,
   ⟨4469, 4501, 1024, 44, 11, 1, true⟩, ⟨4501, 4533, 1024, 44, 11, 1, true⟩,
   ⟨4533, 4565, 1024, 44, 12, 1, true⟩, ⟨4565, 4597, 1024, 44, 12, 1, true⟩,
   ⟨4597, 4629, 1024, 44, 12, 1, true⟩, ⟨4629, 4645, 1024, 44, 11, 1, false⟩,
   ⟨4645, 4677, 1024, 44, 15, 1, false⟩, ⟨4677, 4709, 1024, 44, 14, 1, false⟩,
   ⟨4709, 4741, 1024, 44, 13, 1, false⟩, ⟨4741, 4773, 1024, 44, 13, 1, false⟩,
   ⟨4773, 4805, 1024, 44, 13, 1, false⟩, ⟨4805, 4837, 1024, 44, 12, 1, false⟩,
   ⟨4837, 4869, 1024, 44, 12, 1, false⟩, ⟨4869, 4901, 1024, 44, 11, 1, false⟩,
   ⟨4901, 4933, 1024, 44, 11, 1, false⟩, ⟨4933, 4965, 1024, 44, 11, 1, false⟩,
   ⟨4965, 4997, 1024, 44, 11, 1, false⟩, ⟨4997, 5029, 1024, 44, 11, 1, false⟩,
   ⟨5029, 5061, 1024, 44, 10, 1, false⟩]
private theorem m5b_15a_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_15a_pPos m5b_15a_pNeg m5b_15a_pPosCol m5b_15a_pNegCol
      1018 1021 2630 2635 2000 3 48 1 5061 1024 4309 1024 m5b_15a_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od3_g0_22 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_15a_od3_g0 :
    OnRect 1018 1021 2630 2635 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_15a_alpha 48 1 3
        4309 1024 5061 1024) :=
  m5b_15a_gOddSeg 3 4309 1024 (by decide) 5061 1024 (by decide)
    m5b_15a_od3_g0_boxes rfl m5b_15a_od3_g0_ok

private theorem m5b_15a_od4_g0_0 :
    m5b_15a_odBoxOk 4
      ⟨6097, 6125, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od4_g0_1 :
    m5b_15a_odBoxOk 4
      ⟨6125, 6153, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od4_g0_2 :
    m5b_15a_odBoxOk 4
      ⟨6153, 6181, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od4_g0_3 :
    m5b_15a_odBoxOk 4
      ⟨6181, 6209, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od4_g0_4 :
    m5b_15a_odBoxOk 4
      ⟨6209, 6237, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od4_g0_5 :
    m5b_15a_odBoxOk 4
      ⟨6237, 6265, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od4_g0_6 :
    m5b_15a_odBoxOk 4
      ⟨6265, 6293, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od4_g0_7 :
    m5b_15a_odBoxOk 4
      ⟨6293, 6321, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private def m5b_15a_od4_g0_boxes : List OddFastBox :=
  [⟨6097, 6125, 1024, 43, 10, 1, false⟩, ⟨6125, 6153, 1024, 43, 11, 1, false⟩,
   ⟨6153, 6181, 1024, 42, 11, 1, false⟩, ⟨6181, 6209, 1024, 42, 11, 1, false⟩,
   ⟨6209, 6237, 1024, 42, 11, 1, false⟩, ⟨6237, 6265, 1024, 42, 11, 1, false⟩,
   ⟨6265, 6293, 1024, 42, 11, 1, false⟩, ⟨6293, 6321, 1024, 42, 10, 1, false⟩]
private theorem m5b_15a_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m5b_15a_pPos m5b_15a_pNeg m5b_15a_pPosCol m5b_15a_pNegCol
      1018 1021 2630 2635 2000 4 48 1 6321 1024 6097 1024 m5b_15a_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od4_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od4_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od4_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od4_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m5b_15a_od4_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m5b_15a_od4_g0 :
    OnRect 1018 1021 2630 2635 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m5b_15a_alpha 48 1 4
        6097 1024 6321 1024) :=
  m5b_15a_gOddSeg 4 6097 1024 (by decide) 6321 1024 (by decide)
    m5b_15a_od4_g0_boxes rfl m5b_15a_od4_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
