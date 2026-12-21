/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A18bbCore

/-!
# Tile-level gap boxes for `m8a_18bb` (windows the parent `pcp033` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem m8a_18bb_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I m8a_18bb_m11 m8a_18bb_m12 m8a_18bb_m22
      m8a_18bb_m11Col m8a_18bb_m12Col m8a_18bb_m22Col
      m8a_18bb_hsI m8a_18bb_hσI m8a_18bb_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2064 2068 4855 4860 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 m8a_18bb_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m8a_18bb_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    m8a_18bb_m11 m8a_18bb_m12 m8a_18bb_m22
    m8a_18bb_m11Col m8a_18bb_m12Col m8a_18bb_m22Col
    (by decide) (by decide) (by decide) m8a_18bb_mat_ok
    m8a_18bb_m11Col_ok m8a_18bb_m12Col_ok m8a_18bb_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem m8a_18bb_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I m8a_18bb_pPos m8a_18bb_pNeg
      m8a_18bb_pPosCol m8a_18bb_pNegCol
      2064 2068 4855 4860 4000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 2064 2068 4855 4860 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_18bb_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : m8a_18bb_δ0I.Mem s35_scale
      (((4855 + 4860 - (2064 + 2068) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : m8a_18bb_hδI.Mem s35_scale
      (((4860 - 4855 + (2068 - 2064) : ℤ) : ℝ) / ((2 * 4000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m8a_18bb_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    m8a_18bb_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst m8a_18bb_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT m8a_18bb_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) m8a_18bb_alpha
    (by decide) (by decide) (by decide) hpmT hrpT m8a_18bb_psi_ok
    m8a_18bb_pPosCol_ok m8a_18bb_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem m8a_18bb_od0_g0_0 :
    m8a_18bb_odBoxOk 0
      ⟨96, 97, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private def m8a_18bb_od0_g0_boxes : List OddFastBox :=
  [⟨96, 97, 32, 45, 10, 1, false⟩]
private theorem m8a_18bb_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_18bb_pPos m8a_18bb_pNeg m8a_18bb_pPosCol m8a_18bb_pNegCol
      2064 2068 4855 4860 4000 0 48 1 97 32 96 32 m8a_18bb_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_18bb_od0_g0 :
    OnRect 2064 2068 4855 4860 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_18bb_alpha 48 1 0
        96 32 97 32) :=
  m8a_18bb_gOddSeg 0 96 32 (by decide) 97 32 (by decide)
    m8a_18bb_od0_g0_boxes rfl m8a_18bb_od0_g0_ok

private theorem m8a_18bb_od1_g0_0 :
    m8a_18bb_odBoxOk 1
      ⟨1024, 1043, 512, 46, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od1_g0_1 :
    m8a_18bb_odBoxOk 1
      ⟨1043, 1062, 512, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od1_g0_2 :
    m8a_18bb_odBoxOk 1
      ⟨1062, 1081, 512, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od1_g0_3 :
    m8a_18bb_odBoxOk 1
      ⟨1081, 1100, 512, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od1_g0_4 :
    m8a_18bb_odBoxOk 1
      ⟨1100, 1119, 512, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od1_g0_5 :
    m8a_18bb_odBoxOk 1
      ⟨1119, 1138, 512, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od1_g0_6 :
    m8a_18bb_odBoxOk 1
      ⟨1138, 1157, 512, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od1_g0_7 :
    m8a_18bb_odBoxOk 1
      ⟨1157, 1176, 512, 46, 11, 1, true⟩ = true := by
  decide +kernel
private def m8a_18bb_od1_g0_boxes : List OddFastBox :=
  [⟨1024, 1043, 512, 46, 14, 1, true⟩, ⟨1043, 1062, 512, 46, 13, 1, true⟩,
   ⟨1062, 1081, 512, 46, 13, 1, true⟩, ⟨1081, 1100, 512, 46, 12, 1, true⟩,
   ⟨1100, 1119, 512, 46, 12, 1, true⟩, ⟨1119, 1138, 512, 46, 11, 1, true⟩,
   ⟨1138, 1157, 512, 46, 11, 1, true⟩, ⟨1157, 1176, 512, 46, 11, 1, true⟩]
private theorem m8a_18bb_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_18bb_pPos m8a_18bb_pNeg m8a_18bb_pPosCol m8a_18bb_pNegCol
      2064 2068 4855 4860 4000 1 48 1 1176 512 1024 512 m8a_18bb_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od1_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od1_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od1_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od1_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od1_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od1_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od1_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_18bb_od1_g0 :
    OnRect 2064 2068 4855 4860 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_18bb_alpha 48 1 1
        1024 512 1176 512) :=
  m8a_18bb_gOddSeg 1 1024 512 (by decide) 1176 512 (by decide)
    m8a_18bb_od1_g0_boxes rfl m8a_18bb_od1_g0_ok

private theorem m8a_18bb_od2_g0_0 :
    m8a_18bb_odBoxOk 2
      ⟨3253, 3317, 1024, 45, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_1 :
    m8a_18bb_odBoxOk 2
      ⟨3317, 3349, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_2 :
    m8a_18bb_odBoxOk 2
      ⟨3349, 3381, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_3 :
    m8a_18bb_odBoxOk 2
      ⟨3381, 3413, 1024, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_4 :
    m8a_18bb_odBoxOk 2
      ⟨3413, 3429, 1024, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_5 :
    m8a_18bb_odBoxOk 2
      ⟨3429, 3445, 1024, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_6 :
    m8a_18bb_odBoxOk 2
      ⟨3445, 3461, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_7 :
    m8a_18bb_odBoxOk 2
      ⟨3461, 3477, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_8 :
    m8a_18bb_odBoxOk 2
      ⟨3477, 3493, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_9 :
    m8a_18bb_odBoxOk 2
      ⟨3493, 3509, 1024, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_10 :
    m8a_18bb_odBoxOk 2
      ⟨3509, 3525, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_11 :
    m8a_18bb_odBoxOk 2
      ⟨3525, 3557, 1024, 45, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_12 :
    m8a_18bb_odBoxOk 2
      ⟨3557, 3589, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_13 :
    m8a_18bb_odBoxOk 2
      ⟨3589, 3605, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_14 :
    m8a_18bb_odBoxOk 2
      ⟨3605, 3621, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_15 :
    m8a_18bb_odBoxOk 2
      ⟨3621, 3653, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_16 :
    m8a_18bb_odBoxOk 2
      ⟨3653, 3685, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_17 :
    m8a_18bb_odBoxOk 2
      ⟨3685, 3717, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_18 :
    m8a_18bb_odBoxOk 2
      ⟨3717, 3749, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_19 :
    m8a_18bb_odBoxOk 2
      ⟨3749, 3781, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_20 :
    m8a_18bb_odBoxOk 2
      ⟨3781, 3813, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_21 :
    m8a_18bb_odBoxOk 2
      ⟨3813, 3845, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_22 :
    m8a_18bb_odBoxOk 2
      ⟨3845, 3877, 1024, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_23 :
    m8a_18bb_odBoxOk 2
      ⟨3877, 3909, 1024, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_24 :
    m8a_18bb_odBoxOk 2
      ⟨3909, 3941, 1024, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_25 :
    m8a_18bb_odBoxOk 2
      ⟨3941, 4005, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_26 :
    m8a_18bb_odBoxOk 2
      ⟨4005, 4069, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_27 :
    m8a_18bb_odBoxOk 2
      ⟨4069, 4133, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_28 :
    m8a_18bb_odBoxOk 2
      ⟨4133, 4197, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_29 :
    m8a_18bb_odBoxOk 2
      ⟨4197, 4261, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_30 :
    m8a_18bb_odBoxOk 2
      ⟨4261, 4325, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_31 :
    m8a_18bb_odBoxOk 2
      ⟨4325, 4389, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_32 :
    m8a_18bb_odBoxOk 2
      ⟨4389, 4453, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_33 :
    m8a_18bb_odBoxOk 2
      ⟨4453, 4517, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_34 :
    m8a_18bb_odBoxOk 2
      ⟨4517, 4581, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_35 :
    m8a_18bb_odBoxOk 2
      ⟨4581, 4645, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_36 :
    m8a_18bb_odBoxOk 2
      ⟨4645, 4709, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_37 :
    m8a_18bb_odBoxOk 2
      ⟨4709, 4773, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_38 :
    m8a_18bb_odBoxOk 2
      ⟨4773, 4837, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_39 :
    m8a_18bb_odBoxOk 2
      ⟨4837, 4901, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_40 :
    m8a_18bb_odBoxOk 2
      ⟨4901, 4965, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_41 :
    m8a_18bb_odBoxOk 2
      ⟨4965, 5013, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od2_g0_42 :
    m8a_18bb_odBoxOk 2
      ⟨5013, 5061, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private def m8a_18bb_od2_g0_boxes : List OddFastBox :=
  [⟨3253, 3317, 1024, 45, 14, 4, true⟩, ⟨3317, 3349, 1024, 45, 12, 1, true⟩,
   ⟨3349, 3381, 1024, 45, 13, 1, true⟩, ⟨3381, 3413, 1024, 45, 15, 4, true⟩,
   ⟨3413, 3429, 1024, 45, 14, 1, true⟩, ⟨3429, 3445, 1024, 45, 14, 1, true⟩,
   ⟨3445, 3461, 1024, 45, 15, 1, true⟩, ⟨3461, 3477, 1024, 45, 15, 1, true⟩,
   ⟨3477, 3493, 1024, 45, 15, 1, true⟩, ⟨3493, 3509, 1024, 45, 14, 1, true⟩,
   ⟨3509, 3525, 1024, 45, 13, 1, true⟩, ⟨3525, 3557, 1024, 45, 14, 4, true⟩,
   ⟨3557, 3589, 1024, 45, 13, 1, true⟩, ⟨3589, 3605, 1024, 45, 12, 1, false⟩,
   ⟨3605, 3621, 1024, 45, 11, 1, false⟩, ⟨3621, 3653, 1024, 45, 14, 1, false⟩,
   ⟨3653, 3685, 1024, 45, 12, 1, false⟩, ⟨3685, 3717, 1024, 45, 12, 1, false⟩,
   ⟨3717, 3749, 1024, 45, 11, 1, false⟩, ⟨3749, 3781, 1024, 45, 11, 1, false⟩,
   ⟨3781, 3813, 1024, 45, 11, 1, false⟩, ⟨3813, 3845, 1024, 45, 11, 1, false⟩,
   ⟨3845, 3877, 1024, 45, 10, 1, false⟩, ⟨3877, 3909, 1024, 45, 10, 1, false⟩,
   ⟨3909, 3941, 1024, 45, 10, 1, false⟩, ⟨3941, 4005, 1024, 45, 12, 1, false⟩,
   ⟨4005, 4069, 1024, 45, 11, 1, false⟩, ⟨4069, 4133, 1024, 45, 11, 1, false⟩,
   ⟨4133, 4197, 1024, 44, 11, 1, false⟩, ⟨4197, 4261, 1024, 44, 11, 1, false⟩,
   ⟨4261, 4325, 1024, 44, 11, 1, false⟩, ⟨4325, 4389, 1024, 44, 11, 1, false⟩,
   ⟨4389, 4453, 1024, 44, 11, 1, false⟩, ⟨4453, 4517, 1024, 44, 11, 1, false⟩,
   ⟨4517, 4581, 1024, 44, 11, 1, false⟩, ⟨4581, 4645, 1024, 44, 11, 1, false⟩,
   ⟨4645, 4709, 1024, 44, 11, 1, false⟩, ⟨4709, 4773, 1024, 44, 11, 1, false⟩,
   ⟨4773, 4837, 1024, 44, 11, 1, false⟩, ⟨4837, 4901, 1024, 44, 11, 1, false⟩,
   ⟨4901, 4965, 1024, 44, 11, 1, false⟩, ⟨4965, 5013, 1024, 44, 10, 1, false⟩,
   ⟨5013, 5061, 1024, 44, 10, 1, false⟩]
private theorem m8a_18bb_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_18bb_pPos m8a_18bb_pNeg m8a_18bb_pPosCol m8a_18bb_pNegCol
      2064 2068 4855 4860 4000 2 48 1 5061 1024 3253 1024 m8a_18bb_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od2_g0_42 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_18bb_od2_g0 :
    OnRect 2064 2068 4855 4860 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_18bb_alpha 48 1 2
        3253 1024 5061 1024) :=
  m8a_18bb_gOddSeg 2 3253 1024 (by decide) 5061 1024 (by decide)
    m8a_18bb_od2_g0_boxes rfl m8a_18bb_od2_g0_ok

private theorem m8a_18bb_od3_g0_0 :
    m8a_18bb_odBoxOk 3
      ⟨4281, 4345, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od3_g0_1 :
    m8a_18bb_odBoxOk 3
      ⟨4345, 4409, 1024, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od3_g0_2 :
    m8a_18bb_odBoxOk 3
      ⟨4409, 4441, 1024, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od3_g0_3 :
    m8a_18bb_odBoxOk 3
      ⟨4441, 4473, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od3_g0_4 :
    m8a_18bb_odBoxOk 3
      ⟨4473, 4505, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od3_g0_5 :
    m8a_18bb_odBoxOk 3
      ⟨4505, 4537, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od3_g0_6 :
    m8a_18bb_odBoxOk 3
      ⟨4537, 4569, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od3_g0_7 :
    m8a_18bb_odBoxOk 3
      ⟨4569, 4601, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od3_g0_8 :
    m8a_18bb_odBoxOk 3
      ⟨4601, 4633, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od3_g0_9 :
    m8a_18bb_odBoxOk 3
      ⟨4633, 4649, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od3_g0_10 :
    m8a_18bb_odBoxOk 3
      ⟨4649, 4665, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od3_g0_11 :
    m8a_18bb_odBoxOk 3
      ⟨4665, 4681, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od3_g0_12 :
    m8a_18bb_odBoxOk 3
      ⟨4681, 4697, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od3_g0_13 :
    m8a_18bb_odBoxOk 3
      ⟨4697, 4713, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od3_g0_14 :
    m8a_18bb_odBoxOk 3
      ⟨4713, 4729, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od3_g0_15 :
    m8a_18bb_odBoxOk 3
      ⟨4729, 4745, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od3_g0_16 :
    m8a_18bb_odBoxOk 3
      ⟨4745, 4777, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od3_g0_17 :
    m8a_18bb_odBoxOk 3
      ⟨4777, 4809, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od3_g0_18 :
    m8a_18bb_odBoxOk 3
      ⟨4809, 4841, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od3_g0_19 :
    m8a_18bb_odBoxOk 3
      ⟨4841, 4873, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od3_g0_20 :
    m8a_18bb_odBoxOk 3
      ⟨4873, 4905, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od3_g0_21 :
    m8a_18bb_odBoxOk 3
      ⟨4905, 4937, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od3_g0_22 :
    m8a_18bb_odBoxOk 3
      ⟨4937, 4969, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od3_g0_23 :
    m8a_18bb_odBoxOk 3
      ⟨4969, 5001, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od3_g0_24 :
    m8a_18bb_odBoxOk 3
      ⟨5001, 5033, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od3_g0_25 :
    m8a_18bb_odBoxOk 3
      ⟨5033, 5065, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
private def m8a_18bb_od3_g0_boxes : List OddFastBox :=
  [⟨4281, 4345, 1024, 44, 13, 1, true⟩, ⟨4345, 4409, 1024, 44, 13, 4, true⟩,
   ⟨4409, 4441, 1024, 44, 11, 1, true⟩, ⟨4441, 4473, 1024, 44, 12, 1, true⟩,
   ⟨4473, 4505, 1024, 44, 12, 1, true⟩, ⟨4505, 4537, 1024, 44, 12, 1, true⟩,
   ⟨4537, 4569, 1024, 44, 12, 1, true⟩, ⟨4569, 4601, 1024, 44, 12, 1, true⟩,
   ⟨4601, 4633, 1024, 44, 12, 1, true⟩, ⟨4633, 4649, 1024, 44, 12, 1, false⟩,
   ⟨4649, 4665, 1024, 44, 12, 1, false⟩, ⟨4665, 4681, 1024, 44, 12, 1, false⟩,
   ⟨4681, 4697, 1024, 44, 12, 1, false⟩, ⟨4697, 4713, 1024, 44, 12, 1, false⟩,
   ⟨4713, 4729, 1024, 44, 12, 1, false⟩, ⟨4729, 4745, 1024, 44, 11, 1, false⟩,
   ⟨4745, 4777, 1024, 44, 14, 1, false⟩, ⟨4777, 4809, 1024, 44, 13, 1, false⟩,
   ⟨4809, 4841, 1024, 44, 12, 1, false⟩, ⟨4841, 4873, 1024, 44, 12, 1, false⟩,
   ⟨4873, 4905, 1024, 44, 11, 1, false⟩, ⟨4905, 4937, 1024, 44, 11, 1, false⟩,
   ⟨4937, 4969, 1024, 44, 11, 1, false⟩, ⟨4969, 5001, 1024, 44, 10, 1, false⟩,
   ⟨5001, 5033, 1024, 44, 10, 1, false⟩, ⟨5033, 5065, 1024, 44, 10, 1, false⟩]
private theorem m8a_18bb_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_18bb_pPos m8a_18bb_pNeg m8a_18bb_pPosCol m8a_18bb_pNegCol
      2064 2068 4855 4860 4000 3 48 1 5065 1024 4281 1024 m8a_18bb_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od3_g0_25 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_18bb_od3_g0 :
    OnRect 2064 2068 4855 4860 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_18bb_alpha 48 1 3
        4281 1024 5065 1024) :=
  m8a_18bb_gOddSeg 3 4281 1024 (by decide) 5065 1024 (by decide)
    m8a_18bb_od3_g0_boxes rfl m8a_18bb_od3_g0_ok

private theorem m8a_18bb_od4_g0_0 :
    m8a_18bb_odBoxOk 4
      ⟨2951, 2971, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od4_g0_1 :
    m8a_18bb_odBoxOk 4
      ⟨2971, 2991, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
private def m8a_18bb_od4_g0_boxes : List OddFastBox :=
  [⟨2951, 2971, 512, 43, 10, 1, false⟩, ⟨2971, 2991, 512, 43, 10, 1, false⟩]
private theorem m8a_18bb_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_18bb_pPos m8a_18bb_pNeg m8a_18bb_pPosCol m8a_18bb_pNegCol
      2064 2068 4855 4860 4000 4 48 1 2991 512 2951 512 m8a_18bb_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od4_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_18bb_od4_g0 :
    OnRect 2064 2068 4855 4860 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_18bb_alpha 48 1 4
        2951 512 2991 512) :=
  m8a_18bb_gOddSeg 4 2951 512 (by decide) 2991 512 (by decide)
    m8a_18bb_od4_g0_boxes rfl m8a_18bb_od4_g0_ok

private theorem m8a_18bb_od5_g0_0 :
    m8a_18bb_odBoxOk 5
      ⟨6497, 6533, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od5_g0_1 :
    m8a_18bb_odBoxOk 5
      ⟨6533, 6551, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od5_g0_2 :
    m8a_18bb_odBoxOk 5
      ⟨6551, 6569, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od5_g0_3 :
    m8a_18bb_odBoxOk 5
      ⟨6569, 6587, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od5_g0_4 :
    m8a_18bb_odBoxOk 5
      ⟨6587, 6605, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od5_g0_5 :
    m8a_18bb_odBoxOk 5
      ⟨6605, 6623, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od5_g0_6 :
    m8a_18bb_odBoxOk 5
      ⟨6623, 6641, 1024, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od5_g0_7 :
    m8a_18bb_odBoxOk 5
      ⟨6641, 6659, 1024, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od5_g0_8 :
    m8a_18bb_odBoxOk 5
      ⟨6659, 6677, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od5_g0_9 :
    m8a_18bb_odBoxOk 5
      ⟨6677, 6695, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od5_g0_10 :
    m8a_18bb_odBoxOk 5
      ⟨6695, 6713, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od5_g0_11 :
    m8a_18bb_odBoxOk 5
      ⟨6713, 6749, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od5_g0_12 :
    m8a_18bb_odBoxOk 5
      ⟨6749, 6785, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private def m8a_18bb_od5_g0_boxes : List OddFastBox :=
  [⟨6497, 6533, 1024, 42, 12, 1, true⟩, ⟨6533, 6551, 1024, 42, 11, 1, true⟩,
   ⟨6551, 6569, 1024, 42, 11, 1, true⟩, ⟨6569, 6587, 1024, 42, 12, 1, true⟩,
   ⟨6587, 6605, 1024, 42, 12, 1, true⟩, ⟨6605, 6623, 1024, 42, 12, 1, true⟩,
   ⟨6623, 6641, 1024, 42, 12, 1, true⟩, ⟨6641, 6659, 1024, 42, 11, 1, true⟩,
   ⟨6659, 6677, 1024, 42, 11, 1, false⟩, ⟨6677, 6695, 1024, 42, 11, 1, false⟩,
   ⟨6695, 6713, 1024, 42, 10, 1, false⟩, ⟨6713, 6749, 1024, 42, 13, 1, false⟩,
   ⟨6749, 6785, 1024, 42, 11, 1, false⟩]
private theorem m8a_18bb_od5_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_18bb_pPos m8a_18bb_pNeg m8a_18bb_pPosCol m8a_18bb_pNegCol
      2064 2068 4855 4860 4000 5 48 1 6785 1024 6497 1024 m8a_18bb_od5_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od5_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od5_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od5_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od5_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od5_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od5_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od5_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od5_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od5_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od5_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od5_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od5_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od5_g0_12 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_18bb_od5_g0 :
    OnRect 2064 2068 4855 4860 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_18bb_alpha 48 1 5
        6497 1024 6785 1024) :=
  m8a_18bb_gOddSeg 5 6497 1024 (by decide) 6785 1024 (by decide)
    m8a_18bb_od5_g0_boxes rfl m8a_18bb_od5_g0_ok

private theorem m8a_18bb_od6_g0_0 :
    m8a_18bb_odBoxOk 6
      ⟨1847, 1854, 256, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od6_g0_1 :
    m8a_18bb_odBoxOk 6
      ⟨1854, 1861, 256, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od6_g0_2 :
    m8a_18bb_odBoxOk 6
      ⟨1861, 1868, 256, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od6_g0_3 :
    m8a_18bb_odBoxOk 6
      ⟨1868, 1875, 256, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od6_g0_4 :
    m8a_18bb_odBoxOk 6
      ⟨1875, 1882, 256, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od6_g0_5 :
    m8a_18bb_odBoxOk 6
      ⟨1882, 1889, 256, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od6_g0_6 :
    m8a_18bb_odBoxOk 6
      ⟨1889, 1896, 256, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18bb_od6_g0_7 :
    m8a_18bb_odBoxOk 6
      ⟨1896, 1903, 256, 41, 11, 1, true⟩ = true := by
  decide +kernel
private def m8a_18bb_od6_g0_boxes : List OddFastBox :=
  [⟨1847, 1854, 256, 41, 11, 1, true⟩, ⟨1854, 1861, 256, 41, 11, 1, true⟩,
   ⟨1861, 1868, 256, 41, 11, 1, true⟩, ⟨1868, 1875, 256, 41, 11, 1, true⟩,
   ⟨1875, 1882, 256, 41, 11, 1, true⟩, ⟨1882, 1889, 256, 41, 11, 1, true⟩,
   ⟨1889, 1896, 256, 41, 11, 1, true⟩, ⟨1896, 1903, 256, 41, 11, 1, true⟩]
private theorem m8a_18bb_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      m8a_18bb_pPos m8a_18bb_pNeg m8a_18bb_pPosCol m8a_18bb_pNegCol
      2064 2068 4855 4860 4000 6 48 1 1903 256 1847 256 m8a_18bb_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od6_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od6_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od6_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od6_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od6_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od6_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od6_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) m8a_18bb_od6_g0_7 <|
  checkOddSegFast_nil (by decide)

private theorem m8a_18bb_od6_g0 :
    OnRect 2064 2068 4855 4860 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 m8a_18bb_alpha 48 1 6
        1847 256 1903 256) :=
  m8a_18bb_gOddSeg 6 1847 256 (by decide) 1903 256 (by decide)
    m8a_18bb_od6_g0_boxes rfl m8a_18bb_od6_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
