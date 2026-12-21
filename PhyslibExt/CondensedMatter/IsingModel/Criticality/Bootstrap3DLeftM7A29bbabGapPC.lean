/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A29bbabCore

/-!
# Tile-level gap boxes for `m7a_29bbab` (windows the parent `pcp009` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m7a_29bbab_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m7a_29bbab_m11 m7a_29bbab_m12 m7a_29bbab_m22
      m7a_29bbab_m11Col m7a_29bbab_m12Col m7a_29bbab_m22Col
      m7a_29bbab_hsI m7a_29bbab_hσI m7a_29bbab_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4117 4120 10060 10070 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m7a_29bbab_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_29bbab_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m7a_29bbab_m11 m7a_29bbab_m12 m7a_29bbab_m22
    m7a_29bbab_m11Col m7a_29bbab_m12Col m7a_29bbab_m22Col
    (by decide) (by decide) (by decide) m7a_29bbab_mat_ok
    m7a_29bbab_m11Col_ok m7a_29bbab_m12Col_ok m7a_29bbab_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m7a_29bbab_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m7a_29bbab_pPos m7a_29bbab_pNeg
      m7a_29bbab_pPosCol m7a_29bbab_pNegCol
      4117 4120 10060 10070 8000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 4117 4120 10060 10070 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_29bbab_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m7a_29bbab_δ0I.Mem s35_scale
      (((10060 + 10070 - (4117 + 4120) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m7a_29bbab_hδI.Mem s35_scale
      (((10070 - 10060 + (4120 - 4117) : ℤ) : ℝ) / ((2 * 8000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_29bbab_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m7a_29bbab_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m7a_29bbab_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m7a_29bbab_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m7a_29bbab_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m7a_29bbab_psi_ok
    m7a_29bbab_pPosCol_ok m7a_29bbab_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m7a_29bbab_od0_g0_0 :
    m7a_29bbab_odBoxOk 0
      ⟨96, 97, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private def m7a_29bbab_od0_g0_boxes : List OddFastBox :=
  [⟨96, 97, 32, 45, 11, 1, false⟩]
private theorem m7a_29bbab_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_29bbab_pPos m7a_29bbab_pNeg m7a_29bbab_pPosCol m7a_29bbab_pNegCol
      4117 4120 10060 10070 8000 0 48 1 97 32 96 32 m7a_29bbab_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_29bbab_od0_g0 :
    OnRect 4117 4120 10060 10070 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_29bbab_alpha 48 1 0
        96 32 97 32) :=
  m7a_29bbab_gOddSeg 0 96 32 (by decide) 97 32 (by decide)
    m7a_29bbab_od0_g0_boxes rfl m7a_29bbab_od0_g0_ok

private theorem m7a_29bbab_od1_g0_0 :
    m7a_29bbab_odBoxOk 1
      ⟨64, 65, 32, 46, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od1_g0_1 :
    m7a_29bbab_odBoxOk 1
      ⟨65, 66, 32, 46, 13, 1, true⟩ = true := by
  decide +kernel
private def m7a_29bbab_od1_g0_boxes : List OddFastBox :=
  [⟨64, 65, 32, 46, 16, 1, true⟩, ⟨65, 66, 32, 46, 13, 1, true⟩]
private theorem m7a_29bbab_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_29bbab_pPos m7a_29bbab_pNeg m7a_29bbab_pPosCol m7a_29bbab_pNegCol
      4117 4120 10060 10070 8000 1 48 1 66 32 64 32 m7a_29bbab_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od1_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_29bbab_od1_g0 :
    OnRect 4117 4120 10060 10070 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_29bbab_alpha 48 1 1
        64 32 66 32) :=
  m7a_29bbab_gOddSeg 1 64 32 (by decide) 66 32 (by decide)
    m7a_29bbab_od1_g0_boxes rfl m7a_29bbab_od1_g0_ok

private theorem m7a_29bbab_od2_g0_0 :
    m7a_29bbab_odBoxOk 2
      ⟨3329, 3361, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_1 :
    m7a_29bbab_odBoxOk 2
      ⟨3361, 3393, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_2 :
    m7a_29bbab_odBoxOk 2
      ⟨3393, 3425, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_3 :
    m7a_29bbab_odBoxOk 2
      ⟨3425, 3457, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_4 :
    m7a_29bbab_odBoxOk 2
      ⟨3457, 3473, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_5 :
    m7a_29bbab_odBoxOk 2
      ⟨3473, 3489, 1024, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_6 :
    m7a_29bbab_odBoxOk 2
      ⟨3489, 3505, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_7 :
    m7a_29bbab_odBoxOk 2
      ⟨3505, 3521, 1024, 45, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_8 :
    m7a_29bbab_odBoxOk 2
      ⟨3521, 3529, 1024, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_9 :
    m7a_29bbab_odBoxOk 2
      ⟨3529, 3537, 1024, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_10 :
    m7a_29bbab_odBoxOk 2
      ⟨3537, 3545, 1024, 45, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_11 :
    m7a_29bbab_odBoxOk 2
      ⟨3545, 3553, 1024, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_12 :
    m7a_29bbab_odBoxOk 2
      ⟨3553, 3561, 1024, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_13 :
    m7a_29bbab_odBoxOk 2
      ⟨3561, 3569, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_14 :
    m7a_29bbab_odBoxOk 2
      ⟨3569, 3585, 1024, 45, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_15 :
    m7a_29bbab_odBoxOk 2
      ⟨3585, 3593, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_16 :
    m7a_29bbab_odBoxOk 2
      ⟨3593, 3601, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_17 :
    m7a_29bbab_odBoxOk 2
      ⟨3601, 3609, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_18 :
    m7a_29bbab_odBoxOk 2
      ⟨3609, 3617, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_19 :
    m7a_29bbab_odBoxOk 2
      ⟨3617, 3633, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_20 :
    m7a_29bbab_odBoxOk 2
      ⟨3633, 3649, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_21 :
    m7a_29bbab_odBoxOk 2
      ⟨3649, 3665, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_22 :
    m7a_29bbab_odBoxOk 2
      ⟨3665, 3681, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_23 :
    m7a_29bbab_odBoxOk 2
      ⟨3681, 3697, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_24 :
    m7a_29bbab_odBoxOk 2
      ⟨3697, 3713, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_25 :
    m7a_29bbab_odBoxOk 2
      ⟨3713, 3729, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_26 :
    m7a_29bbab_odBoxOk 2
      ⟨3729, 3745, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_27 :
    m7a_29bbab_odBoxOk 2
      ⟨3745, 3777, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_28 :
    m7a_29bbab_odBoxOk 2
      ⟨3777, 3809, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_29 :
    m7a_29bbab_odBoxOk 2
      ⟨3809, 3841, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_30 :
    m7a_29bbab_odBoxOk 2
      ⟨3841, 3873, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_31 :
    m7a_29bbab_odBoxOk 2
      ⟨3873, 3905, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_32 :
    m7a_29bbab_odBoxOk 2
      ⟨3905, 3937, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_33 :
    m7a_29bbab_odBoxOk 2
      ⟨3937, 3969, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_34 :
    m7a_29bbab_odBoxOk 2
      ⟨3969, 4001, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_35 :
    m7a_29bbab_odBoxOk 2
      ⟨4001, 4033, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_36 :
    m7a_29bbab_odBoxOk 2
      ⟨4033, 4065, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_37 :
    m7a_29bbab_odBoxOk 2
      ⟨4065, 4097, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_38 :
    m7a_29bbab_odBoxOk 2
      ⟨4097, 4129, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_39 :
    m7a_29bbab_odBoxOk 2
      ⟨4129, 4161, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_40 :
    m7a_29bbab_odBoxOk 2
      ⟨4161, 4193, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_41 :
    m7a_29bbab_odBoxOk 2
      ⟨4193, 4225, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_42 :
    m7a_29bbab_odBoxOk 2
      ⟨4225, 4257, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_43 :
    m7a_29bbab_odBoxOk 2
      ⟨4257, 4289, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_44 :
    m7a_29bbab_odBoxOk 2
      ⟨4289, 4321, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_45 :
    m7a_29bbab_odBoxOk 2
      ⟨4321, 4353, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_46 :
    m7a_29bbab_odBoxOk 2
      ⟨4353, 4385, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_47 :
    m7a_29bbab_odBoxOk 2
      ⟨4385, 4417, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_48 :
    m7a_29bbab_odBoxOk 2
      ⟨4417, 4449, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_49 :
    m7a_29bbab_odBoxOk 2
      ⟨4449, 4481, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_50 :
    m7a_29bbab_odBoxOk 2
      ⟨4481, 4513, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_51 :
    m7a_29bbab_odBoxOk 2
      ⟨4513, 4545, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_52 :
    m7a_29bbab_odBoxOk 2
      ⟨4545, 4577, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_53 :
    m7a_29bbab_odBoxOk 2
      ⟨4577, 4609, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_54 :
    m7a_29bbab_odBoxOk 2
      ⟨4609, 4641, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_55 :
    m7a_29bbab_odBoxOk 2
      ⟨4641, 4673, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_56 :
    m7a_29bbab_odBoxOk 2
      ⟨4673, 4705, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_57 :
    m7a_29bbab_odBoxOk 2
      ⟨4705, 4737, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_58 :
    m7a_29bbab_odBoxOk 2
      ⟨4737, 4769, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_59 :
    m7a_29bbab_odBoxOk 2
      ⟨4769, 4801, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_60 :
    m7a_29bbab_odBoxOk 2
      ⟨4801, 4833, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_61 :
    m7a_29bbab_odBoxOk 2
      ⟨4833, 4865, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_62 :
    m7a_29bbab_odBoxOk 2
      ⟨4865, 4897, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od2_g0_63 :
    m7a_29bbab_odBoxOk 2
      ⟨4897, 4929, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private def m7a_29bbab_od2_g0_boxes : List OddFastBox :=
  [⟨3329, 3361, 1024, 45, 12, 1, true⟩, ⟨3361, 3393, 1024, 45, 12, 1, true⟩,
   ⟨3393, 3425, 1024, 45, 13, 1, true⟩, ⟨3425, 3457, 1024, 45, 15, 1, true⟩,
   ⟨3457, 3473, 1024, 45, 13, 1, true⟩, ⟨3473, 3489, 1024, 45, 14, 1, true⟩,
   ⟨3489, 3505, 1024, 45, 15, 1, true⟩, ⟨3505, 3521, 1024, 45, 17, 4, true⟩,
   ⟨3521, 3529, 1024, 45, 16, 1, true⟩, ⟨3529, 3537, 1024, 45, 17, 1, true⟩,
   ⟨3537, 3545, 1024, 45, 16, 4, true⟩, ⟨3545, 3553, 1024, 45, 15, 4, true⟩,
   ⟨3553, 3561, 1024, 45, 17, 1, true⟩, ⟨3561, 3569, 1024, 45, 15, 1, true⟩,
   ⟨3569, 3585, 1024, 45, 17, 4, true⟩, ⟨3585, 3593, 1024, 45, 14, 1, false⟩,
   ⟨3593, 3601, 1024, 45, 14, 1, false⟩, ⟨3601, 3609, 1024, 45, 13, 1, false⟩,
   ⟨3609, 3617, 1024, 45, 13, 1, false⟩, ⟨3617, 3633, 1024, 45, 15, 1, false⟩,
   ⟨3633, 3649, 1024, 45, 14, 1, false⟩, ⟨3649, 3665, 1024, 45, 13, 1, false⟩,
   ⟨3665, 3681, 1024, 45, 13, 1, false⟩, ⟨3681, 3697, 1024, 45, 12, 1, false⟩,
   ⟨3697, 3713, 1024, 45, 12, 1, false⟩, ⟨3713, 3729, 1024, 45, 12, 1, false⟩,
   ⟨3729, 3745, 1024, 45, 12, 1, false⟩, ⟨3745, 3777, 1024, 45, 14, 1, false⟩,
   ⟨3777, 3809, 1024, 45, 13, 1, false⟩, ⟨3809, 3841, 1024, 45, 12, 1, false⟩,
   ⟨3841, 3873, 1024, 45, 12, 1, false⟩, ⟨3873, 3905, 1024, 45, 12, 1, false⟩,
   ⟨3905, 3937, 1024, 45, 11, 1, false⟩, ⟨3937, 3969, 1024, 45, 11, 1, false⟩,
   ⟨3969, 4001, 1024, 45, 11, 1, false⟩, ⟨4001, 4033, 1024, 45, 11, 1, false⟩,
   ⟨4033, 4065, 1024, 45, 11, 1, false⟩, ⟨4065, 4097, 1024, 45, 11, 1, false⟩,
   ⟨4097, 4129, 1024, 44, 11, 1, false⟩, ⟨4129, 4161, 1024, 44, 11, 1, false⟩,
   ⟨4161, 4193, 1024, 44, 11, 1, false⟩, ⟨4193, 4225, 1024, 44, 11, 1, false⟩,
   ⟨4225, 4257, 1024, 44, 11, 1, false⟩, ⟨4257, 4289, 1024, 44, 11, 1, false⟩,
   ⟨4289, 4321, 1024, 44, 11, 1, false⟩, ⟨4321, 4353, 1024, 44, 11, 1, false⟩,
   ⟨4353, 4385, 1024, 44, 11, 1, false⟩, ⟨4385, 4417, 1024, 44, 11, 1, false⟩,
   ⟨4417, 4449, 1024, 44, 11, 1, false⟩, ⟨4449, 4481, 1024, 44, 11, 1, false⟩,
   ⟨4481, 4513, 1024, 44, 12, 1, false⟩, ⟨4513, 4545, 1024, 44, 12, 1, false⟩,
   ⟨4545, 4577, 1024, 44, 12, 1, false⟩, ⟨4577, 4609, 1024, 44, 12, 1, false⟩,
   ⟨4609, 4641, 1024, 44, 12, 1, false⟩, ⟨4641, 4673, 1024, 44, 12, 1, false⟩,
   ⟨4673, 4705, 1024, 44, 11, 1, false⟩, ⟨4705, 4737, 1024, 44, 11, 1, false⟩,
   ⟨4737, 4769, 1024, 44, 11, 1, false⟩, ⟨4769, 4801, 1024, 44, 11, 1, false⟩,
   ⟨4801, 4833, 1024, 44, 11, 1, false⟩, ⟨4833, 4865, 1024, 44, 11, 1, false⟩,
   ⟨4865, 4897, 1024, 44, 11, 1, false⟩, ⟨4897, 4929, 1024, 44, 10, 1, false⟩]
private theorem m7a_29bbab_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_29bbab_pPos m7a_29bbab_pNeg m7a_29bbab_pPosCol m7a_29bbab_pNegCol
      4117 4120 10060 10070 8000 2 48 1 4929 1024 3329 1024 m7a_29bbab_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_47 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_48 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_49 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_50 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_51 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_52 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_53 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_54 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_55 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_56 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_57 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_58 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_59 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_60 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_61 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_62 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od2_g0_63 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_29bbab_od2_g0 :
    OnRect 4117 4120 10060 10070 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_29bbab_alpha 48 1 2
        3329 1024 4929 1024) :=
  m7a_29bbab_gOddSeg 2 3329 1024 (by decide) 4929 1024 (by decide)
    m7a_29bbab_od2_g0_boxes rfl m7a_29bbab_od2_g0_ok

private theorem m7a_29bbab_od3_g0_0 :
    m7a_29bbab_odBoxOk 3
      ⟨4277, 4309, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od3_g0_1 :
    m7a_29bbab_odBoxOk 3
      ⟨4309, 4341, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od3_g0_2 :
    m7a_29bbab_odBoxOk 3
      ⟨4341, 4373, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od3_g0_3 :
    m7a_29bbab_odBoxOk 3
      ⟨4373, 4405, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od3_g0_4 :
    m7a_29bbab_odBoxOk 3
      ⟨4405, 4437, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od3_g0_5 :
    m7a_29bbab_odBoxOk 3
      ⟨4437, 4469, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od3_g0_6 :
    m7a_29bbab_odBoxOk 3
      ⟨4469, 4501, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od3_g0_7 :
    m7a_29bbab_odBoxOk 3
      ⟨4501, 4533, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od3_g0_8 :
    m7a_29bbab_odBoxOk 3
      ⟨4533, 4565, 1024, 44, 18, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od3_g0_9 :
    m7a_29bbab_odBoxOk 3
      ⟨4565, 4581, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od3_g0_10 :
    m7a_29bbab_odBoxOk 3
      ⟨4581, 4597, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od3_g0_11 :
    m7a_29bbab_odBoxOk 3
      ⟨4597, 4613, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od3_g0_12 :
    m7a_29bbab_odBoxOk 3
      ⟨4613, 4629, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od3_g0_13 :
    m7a_29bbab_odBoxOk 3
      ⟨4629, 4645, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od3_g0_14 :
    m7a_29bbab_odBoxOk 3
      ⟨4645, 4661, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od3_g0_15 :
    m7a_29bbab_odBoxOk 3
      ⟨4661, 4677, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od3_g0_16 :
    m7a_29bbab_odBoxOk 3
      ⟨4677, 4693, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od3_g0_17 :
    m7a_29bbab_odBoxOk 3
      ⟨4693, 4709, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od3_g0_18 :
    m7a_29bbab_odBoxOk 3
      ⟨4709, 4725, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od3_g0_19 :
    m7a_29bbab_odBoxOk 3
      ⟨4725, 4741, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od3_g0_20 :
    m7a_29bbab_odBoxOk 3
      ⟨4741, 4757, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od3_g0_21 :
    m7a_29bbab_odBoxOk 3
      ⟨4757, 4773, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od3_g0_22 :
    m7a_29bbab_odBoxOk 3
      ⟨4773, 4789, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od3_g0_23 :
    m7a_29bbab_odBoxOk 3
      ⟨4789, 4805, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od3_g0_24 :
    m7a_29bbab_odBoxOk 3
      ⟨4805, 4837, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od3_g0_25 :
    m7a_29bbab_odBoxOk 3
      ⟨4837, 4869, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od3_g0_26 :
    m7a_29bbab_odBoxOk 3
      ⟨4869, 4901, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od3_g0_27 :
    m7a_29bbab_odBoxOk 3
      ⟨4901, 4933, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od3_g0_28 :
    m7a_29bbab_odBoxOk 3
      ⟨4933, 4965, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od3_g0_29 :
    m7a_29bbab_odBoxOk 3
      ⟨4965, 4997, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od3_g0_30 :
    m7a_29bbab_odBoxOk 3
      ⟨4997, 5029, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29bbab_od3_g0_31 :
    m7a_29bbab_odBoxOk 3
      ⟨5029, 5077, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private def m7a_29bbab_od3_g0_boxes : List OddFastBox :=
  [⟨4277, 4309, 1024, 44, 12, 1, true⟩, ⟨4309, 4341, 1024, 44, 12, 1, true⟩,
   ⟨4341, 4373, 1024, 44, 12, 1, true⟩, ⟨4373, 4405, 1024, 44, 12, 1, true⟩,
   ⟨4405, 4437, 1024, 44, 13, 1, true⟩, ⟨4437, 4469, 1024, 44, 13, 1, true⟩,
   ⟨4469, 4501, 1024, 44, 14, 1, true⟩, ⟨4501, 4533, 1024, 44, 14, 1, true⟩,
   ⟨4533, 4565, 1024, 44, 18, 1, true⟩, ⟨4565, 4581, 1024, 44, 13, 1, true⟩,
   ⟨4581, 4597, 1024, 44, 13, 1, true⟩, ⟨4597, 4613, 1024, 44, 13, 1, true⟩,
   ⟨4613, 4629, 1024, 44, 14, 1, false⟩, ⟨4629, 4645, 1024, 44, 14, 1, false⟩,
   ⟨4645, 4661, 1024, 44, 14, 1, false⟩, ⟨4661, 4677, 1024, 44, 13, 1, false⟩,
   ⟨4677, 4693, 1024, 44, 13, 1, false⟩, ⟨4693, 4709, 1024, 44, 13, 1, false⟩,
   ⟨4709, 4725, 1024, 44, 12, 1, false⟩, ⟨4725, 4741, 1024, 44, 12, 1, false⟩,
   ⟨4741, 4757, 1024, 44, 12, 1, false⟩, ⟨4757, 4773, 1024, 44, 12, 1, false⟩,
   ⟨4773, 4789, 1024, 44, 12, 1, false⟩, ⟨4789, 4805, 1024, 44, 12, 1, false⟩,
   ⟨4805, 4837, 1024, 44, 14, 1, false⟩, ⟨4837, 4869, 1024, 44, 13, 1, false⟩,
   ⟨4869, 4901, 1024, 44, 12, 1, false⟩, ⟨4901, 4933, 1024, 44, 12, 1, false⟩,
   ⟨4933, 4965, 1024, 44, 11, 1, false⟩, ⟨4965, 4997, 1024, 44, 11, 1, false⟩,
   ⟨4997, 5029, 1024, 44, 11, 1, false⟩, ⟨5029, 5077, 1024, 44, 12, 1, false⟩]
private theorem m7a_29bbab_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m7a_29bbab_pPos m7a_29bbab_pNeg m7a_29bbab_pPosCol m7a_29bbab_pNegCol
      4117 4120 10060 10070 8000 3 48 1 5077 1024 4277 1024 m7a_29bbab_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m7a_29bbab_od3_g0_31 <|
  checkOddSegFast_nil (by decide)

private theorem m7a_29bbab_od3_g0 :
    OnRect 4117 4120 10060 10070 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m7a_29bbab_alpha 48 1 3
        4277 1024 5077 1024) :=
  m7a_29bbab_gOddSeg 3 4277 1024 (by decide) 5077 1024 (by decide)
    m7a_29bbab_od3_g0_boxes rfl m7a_29bbab_od3_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
