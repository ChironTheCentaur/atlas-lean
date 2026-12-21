/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B07baCore

/-!
# Tile-level gap boxes for `b3b_07ba` (windows the parent `pcp059` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b3b_07ba_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b3b_07ba_m11 b3b_07ba_m12 b3b_07ba_m22
      b3b_07ba_m11Col b3b_07ba_m12Col b3b_07ba_m22Col
      b3b_07ba_hsI b3b_07ba_hσI b3b_07ba_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 5170 5184 13050 13065 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b3b_07ba_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b3b_07ba_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b3b_07ba_m11 b3b_07ba_m12 b3b_07ba_m22
    b3b_07ba_m11Col b3b_07ba_m12Col b3b_07ba_m22Col
    (by decide) (by decide) (by decide) b3b_07ba_mat_ok
    b3b_07ba_m11Col_ok b3b_07ba_m12Col_ok b3b_07ba_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b3b_07ba_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b3b_07ba_pPos b3b_07ba_pNeg
      b3b_07ba_pPosCol b3b_07ba_pNegCol
      5170 5184 13050 13065 10000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 5170 5184 13050 13065 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_07ba_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b3b_07ba_δ0I.Mem s35_scale
      (((13050 + 13065 - (5170 + 5184) : ℤ) : ℝ) / ((2 * 10000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b3b_07ba_hδI.Mem s35_scale
      (((13065 - 13050 + (5184 - 5170) : ℤ) : ℝ) / ((2 * 10000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b3b_07ba_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b3b_07ba_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b3b_07ba_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b3b_07ba_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b3b_07ba_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b3b_07ba_psi_ok
    b3b_07ba_pPosCol_ok b3b_07ba_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b3b_07ba_od0_g0_0 :
    b3b_07ba_odBoxOk 0
      ⟨192, 193, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private def b3b_07ba_od0_g0_boxes : List OddFastBox :=
  [⟨192, 193, 64, 45, 11, 1, false⟩]
private theorem b3b_07ba_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3b_07ba_pPos b3b_07ba_pNeg b3b_07ba_pPosCol b3b_07ba_pNegCol
      5170 5184 13050 13065 10000 0 48 1 193 64 192 64 b3b_07ba_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od0_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b3b_07ba_od0_g0 :
    OnRect 5170 5184 13050 13065 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_07ba_alpha 48 1 0
        192 64 193 64) :=
  b3b_07ba_gOddSeg 0 192 64 (by decide) 193 64 (by decide)
    b3b_07ba_od0_g0_boxes rfl b3b_07ba_od0_g0_ok

private theorem b3b_07ba_od1_g0_0 :
    b3b_07ba_odBoxOk 1
      ⟨64, 65, 32, 46, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od1_g0_1 :
    b3b_07ba_odBoxOk 1
      ⟨65, 66, 32, 46, 14, 1, true⟩ = true := by
  decide +kernel
private def b3b_07ba_od1_g0_boxes : List OddFastBox :=
  [⟨64, 65, 32, 46, 14, 4, true⟩, ⟨65, 66, 32, 46, 14, 1, true⟩]
private theorem b3b_07ba_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3b_07ba_pPos b3b_07ba_pNeg b3b_07ba_pPosCol b3b_07ba_pNegCol
      5170 5184 13050 13065 10000 1 48 1 66 32 64 32 b3b_07ba_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od1_g0_1 <|
  checkOddSegFast_nil (by decide)

private theorem b3b_07ba_od1_g0 :
    OnRect 5170 5184 13050 13065 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_07ba_alpha 48 1 1
        64 32 66 32) :=
  b3b_07ba_gOddSeg 1 64 32 (by decide) 66 32 (by decide)
    b3b_07ba_od1_g0_boxes rfl b3b_07ba_od1_g0_ok

private theorem b3b_07ba_od2_g0_0 :
    b3b_07ba_odBoxOk 2
      ⟨3387, 3419, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g0_1 :
    b3b_07ba_odBoxOk 2
      ⟨3419, 3451, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g0_2 :
    b3b_07ba_odBoxOk 2
      ⟨3451, 3483, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g0_3 :
    b3b_07ba_odBoxOk 2
      ⟨3483, 3499, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g0_4 :
    b3b_07ba_odBoxOk 2
      ⟨3499, 3515, 1024, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g0_5 :
    b3b_07ba_odBoxOk 2
      ⟨3515, 3531, 1024, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g0_6 :
    b3b_07ba_odBoxOk 2
      ⟨3531, 3539, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g0_7 :
    b3b_07ba_odBoxOk 2
      ⟨3539, 3547, 1024, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g0_8 :
    b3b_07ba_odBoxOk 2
      ⟨3547, 3555, 1024, 45, 17, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g0_9 :
    b3b_07ba_odBoxOk 2
      ⟨3555, 3559, 1024, 51, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g0_10 :
    b3b_07ba_odBoxOk 2
      ⟨3559, 3563, 1024, 51, 17, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g0_11 :
    b3b_07ba_odBoxOk 2
      ⟨3563, 3567, 1024, 51, 17, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g0_12 :
    b3b_07ba_odBoxOk 2
      ⟨3567, 3571, 1024, 51, 17, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g0_13 :
    b3b_07ba_odBoxOk 2
      ⟨3571, 3579, 1024, 45, 17, 5, true⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g0_14 :
    b3b_07ba_odBoxOk 2
      ⟨3579, 3587, 1024, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g0_15 :
    b3b_07ba_odBoxOk 2
      ⟨3587, 3591, 1024, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g0_16 :
    b3b_07ba_odBoxOk 2
      ⟨3591, 3595, 1024, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g0_17 :
    b3b_07ba_odBoxOk 2
      ⟨3595, 3603, 1024, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g0_18 :
    b3b_07ba_odBoxOk 2
      ⟨3603, 3611, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g0_19 :
    b3b_07ba_odBoxOk 2
      ⟨3611, 3619, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g0_20 :
    b3b_07ba_odBoxOk 2
      ⟨3619, 3627, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g0_21 :
    b3b_07ba_odBoxOk 2
      ⟨3627, 3635, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g0_22 :
    b3b_07ba_odBoxOk 2
      ⟨3635, 3651, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g0_23 :
    b3b_07ba_odBoxOk 2
      ⟨3651, 3667, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g0_24 :
    b3b_07ba_odBoxOk 2
      ⟨3667, 3683, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g0_25 :
    b3b_07ba_odBoxOk 2
      ⟨3683, 3699, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g0_26 :
    b3b_07ba_odBoxOk 2
      ⟨3699, 3715, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g0_27 :
    b3b_07ba_odBoxOk 2
      ⟨3715, 3731, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g0_28 :
    b3b_07ba_odBoxOk 2
      ⟨3731, 3747, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g0_29 :
    b3b_07ba_odBoxOk 2
      ⟨3747, 3779, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g0_30 :
    b3b_07ba_odBoxOk 2
      ⟨3779, 3811, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g0_31 :
    b3b_07ba_odBoxOk 2
      ⟨3811, 3843, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g0_32 :
    b3b_07ba_odBoxOk 2
      ⟨3843, 3875, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g0_33 :
    b3b_07ba_odBoxOk 2
      ⟨3875, 3907, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g0_34 :
    b3b_07ba_odBoxOk 2
      ⟨3907, 3939, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g0_35 :
    b3b_07ba_odBoxOk 2
      ⟨3939, 3979, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
private def b3b_07ba_od2_g0_boxes : List OddFastBox :=
  [⟨3387, 3419, 1024, 45, 12, 1, true⟩, ⟨3419, 3451, 1024, 45, 13, 1, true⟩,
   ⟨3451, 3483, 1024, 45, 15, 1, true⟩, ⟨3483, 3499, 1024, 45, 13, 1, true⟩,
   ⟨3499, 3515, 1024, 45, 14, 1, true⟩, ⟨3515, 3531, 1024, 45, 17, 1, true⟩,
   ⟨3531, 3539, 1024, 45, 15, 1, true⟩, ⟨3539, 3547, 1024, 45, 15, 4, true⟩,
   ⟨3547, 3555, 1024, 45, 17, 4, true⟩, ⟨3555, 3559, 1024, 51, 16, 4, true⟩,
   ⟨3559, 3563, 1024, 51, 17, 4, true⟩, ⟨3563, 3567, 1024, 51, 17, 4, true⟩,
   ⟨3567, 3571, 1024, 51, 17, 4, true⟩, ⟨3571, 3579, 1024, 45, 17, 5, true⟩,
   ⟨3579, 3587, 1024, 45, 15, 4, true⟩, ⟨3587, 3591, 1024, 51, 15, 1, false⟩,
   ⟨3591, 3595, 1024, 51, 15, 1, false⟩, ⟨3595, 3603, 1024, 45, 16, 1, false⟩,
   ⟨3603, 3611, 1024, 45, 15, 1, false⟩, ⟨3611, 3619, 1024, 45, 14, 1, false⟩,
   ⟨3619, 3627, 1024, 45, 13, 1, false⟩, ⟨3627, 3635, 1024, 45, 13, 1, false⟩,
   ⟨3635, 3651, 1024, 45, 15, 1, false⟩, ⟨3651, 3667, 1024, 45, 14, 1, false⟩,
   ⟨3667, 3683, 1024, 45, 13, 1, false⟩, ⟨3683, 3699, 1024, 45, 13, 1, false⟩,
   ⟨3699, 3715, 1024, 45, 12, 1, false⟩, ⟨3715, 3731, 1024, 45, 12, 1, false⟩,
   ⟨3731, 3747, 1024, 45, 12, 1, false⟩, ⟨3747, 3779, 1024, 45, 15, 1, false⟩,
   ⟨3779, 3811, 1024, 45, 13, 1, false⟩, ⟨3811, 3843, 1024, 45, 12, 1, false⟩,
   ⟨3843, 3875, 1024, 45, 12, 1, false⟩, ⟨3875, 3907, 1024, 45, 12, 1, false⟩,
   ⟨3907, 3939, 1024, 45, 11, 1, false⟩, ⟨3939, 3979, 1024, 45, 12, 1, false⟩]
private theorem b3b_07ba_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3b_07ba_pPos b3b_07ba_pNeg b3b_07ba_pPosCol b3b_07ba_pNegCol
      5170 5184 13050 13065 10000 2 48 1 3979 1024 3387 1024 b3b_07ba_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g0_35 <|
  checkOddSegFast_nil (by decide)

private theorem b3b_07ba_od2_g0 :
    OnRect 5170 5184 13050 13065 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_07ba_alpha 48 1 2
        3387 1024 3979 1024) :=
  b3b_07ba_gOddSeg 2 3387 1024 (by decide) 3979 1024 (by decide)
    b3b_07ba_od2_g0_boxes rfl b3b_07ba_od2_g0_ok

private theorem b3b_07ba_od2_g1_0 :
    b3b_07ba_odBoxOk 2
      ⟨4323, 4367, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g1_1 :
    b3b_07ba_odBoxOk 2
      ⟨4367, 4411, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g1_2 :
    b3b_07ba_odBoxOk 2
      ⟨4411, 4455, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g1_3 :
    b3b_07ba_odBoxOk 2
      ⟨4455, 4499, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g1_4 :
    b3b_07ba_odBoxOk 2
      ⟨4499, 4543, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g1_5 :
    b3b_07ba_odBoxOk 2
      ⟨4543, 4565, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g1_6 :
    b3b_07ba_odBoxOk 2
      ⟨4565, 4587, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g1_7 :
    b3b_07ba_odBoxOk 2
      ⟨4587, 4609, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g1_8 :
    b3b_07ba_odBoxOk 2
      ⟨4609, 4631, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g1_9 :
    b3b_07ba_odBoxOk 2
      ⟨4631, 4653, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g1_10 :
    b3b_07ba_odBoxOk 2
      ⟨4653, 4675, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g1_11 :
    b3b_07ba_odBoxOk 2
      ⟨4675, 4697, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g1_12 :
    b3b_07ba_odBoxOk 2
      ⟨4697, 4719, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g1_13 :
    b3b_07ba_odBoxOk 2
      ⟨4719, 4741, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g1_14 :
    b3b_07ba_odBoxOk 2
      ⟨4741, 4763, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g1_15 :
    b3b_07ba_odBoxOk 2
      ⟨4763, 4785, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g1_16 :
    b3b_07ba_odBoxOk 2
      ⟨4785, 4807, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g1_17 :
    b3b_07ba_odBoxOk 2
      ⟨4807, 4829, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g1_18 :
    b3b_07ba_odBoxOk 2
      ⟨4829, 4851, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g1_19 :
    b3b_07ba_odBoxOk 2
      ⟨4851, 4873, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g1_20 :
    b3b_07ba_odBoxOk 2
      ⟨4873, 4895, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g1_21 :
    b3b_07ba_odBoxOk 2
      ⟨4895, 4917, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g1_22 :
    b3b_07ba_odBoxOk 2
      ⟨4917, 4961, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g1_23 :
    b3b_07ba_odBoxOk 2
      ⟨4961, 4994, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od2_g1_24 :
    b3b_07ba_odBoxOk 2
      ⟨4994, 5027, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def b3b_07ba_od2_g1_boxes : List OddFastBox :=
  [⟨4323, 4367, 1024, 44, 12, 1, false⟩, ⟨4367, 4411, 1024, 44, 12, 1, false⟩,
   ⟨4411, 4455, 1024, 44, 12, 1, false⟩, ⟨4455, 4499, 1024, 44, 13, 1, false⟩,
   ⟨4499, 4543, 1024, 44, 13, 1, false⟩, ⟨4543, 4565, 1024, 44, 11, 1, false⟩,
   ⟨4565, 4587, 1024, 44, 11, 1, false⟩, ⟨4587, 4609, 1024, 44, 11, 1, false⟩,
   ⟨4609, 4631, 1024, 44, 11, 1, false⟩, ⟨4631, 4653, 1024, 44, 12, 1, false⟩,
   ⟨4653, 4675, 1024, 44, 12, 1, false⟩, ⟨4675, 4697, 1024, 44, 12, 1, false⟩,
   ⟨4697, 4719, 1024, 44, 12, 1, false⟩, ⟨4719, 4741, 1024, 44, 12, 1, false⟩,
   ⟨4741, 4763, 1024, 44, 12, 1, false⟩, ⟨4763, 4785, 1024, 44, 12, 1, false⟩,
   ⟨4785, 4807, 1024, 44, 12, 1, false⟩, ⟨4807, 4829, 1024, 44, 12, 1, false⟩,
   ⟨4829, 4851, 1024, 44, 12, 1, false⟩, ⟨4851, 4873, 1024, 44, 11, 1, false⟩,
   ⟨4873, 4895, 1024, 44, 11, 1, false⟩, ⟨4895, 4917, 1024, 44, 11, 1, false⟩,
   ⟨4917, 4961, 1024, 44, 14, 1, false⟩, ⟨4961, 4994, 1024, 44, 11, 1, false⟩,
   ⟨4994, 5027, 1024, 44, 11, 1, false⟩]
private theorem b3b_07ba_od2_g1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3b_07ba_pPos b3b_07ba_pNeg b3b_07ba_pPosCol b3b_07ba_pNegCol
      5170 5184 13050 13065 10000 2 48 1 5027 1024 4323 1024 b3b_07ba_od2_g1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g1_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g1_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g1_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g1_3 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g1_4 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g1_5 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g1_6 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g1_7 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g1_8 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g1_9 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g1_10 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g1_11 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g1_12 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g1_13 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g1_14 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g1_15 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g1_16 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g1_17 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g1_18 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g1_19 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g1_20 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g1_21 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g1_22 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g1_23 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od2_g1_24 <|
  checkOddSegFast_nil (by decide)

private theorem b3b_07ba_od2_g1 :
    OnRect 5170 5184 13050 13065 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_07ba_alpha 48 1 2
        4323 1024 5027 1024) :=
  b3b_07ba_gOddSeg 2 4323 1024 (by decide) 5027 1024 (by decide)
    b3b_07ba_od2_g1_boxes rfl b3b_07ba_od2_g1_ok

private theorem b3b_07ba_od3_g0_0 :
    b3b_07ba_odBoxOk 3
      ⟨4293, 4325, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_1 :
    b3b_07ba_odBoxOk 3
      ⟨4325, 4357, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_2 :
    b3b_07ba_odBoxOk 3
      ⟨4357, 4389, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_3 :
    b3b_07ba_odBoxOk 3
      ⟨4389, 4421, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_4 :
    b3b_07ba_odBoxOk 3
      ⟨4421, 4453, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_5 :
    b3b_07ba_odBoxOk 3
      ⟨4453, 4485, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_6 :
    b3b_07ba_odBoxOk 3
      ⟨4485, 4517, 1024, 44, 17, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_7 :
    b3b_07ba_odBoxOk 3
      ⟨4517, 4533, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_8 :
    b3b_07ba_odBoxOk 3
      ⟨4533, 4549, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_9 :
    b3b_07ba_odBoxOk 3
      ⟨4549, 4565, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_10 :
    b3b_07ba_odBoxOk 3
      ⟨4565, 4581, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_11 :
    b3b_07ba_odBoxOk 3
      ⟨4581, 4597, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_12 :
    b3b_07ba_odBoxOk 3
      ⟨4597, 4613, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_13 :
    b3b_07ba_odBoxOk 3
      ⟨4613, 4621, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_14 :
    b3b_07ba_odBoxOk 3
      ⟨4621, 4629, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_15 :
    b3b_07ba_odBoxOk 3
      ⟨4629, 4637, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_16 :
    b3b_07ba_odBoxOk 3
      ⟨4637, 4645, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_17 :
    b3b_07ba_odBoxOk 3
      ⟨4645, 4653, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_18 :
    b3b_07ba_odBoxOk 3
      ⟨4653, 4661, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_19 :
    b3b_07ba_odBoxOk 3
      ⟨4661, 4669, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_20 :
    b3b_07ba_odBoxOk 3
      ⟨4669, 4677, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_21 :
    b3b_07ba_odBoxOk 3
      ⟨4677, 4685, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_22 :
    b3b_07ba_odBoxOk 3
      ⟨4685, 4693, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_23 :
    b3b_07ba_odBoxOk 3
      ⟨4693, 4701, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_24 :
    b3b_07ba_odBoxOk 3
      ⟨4701, 4709, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_25 :
    b3b_07ba_odBoxOk 3
      ⟨4709, 4717, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_26 :
    b3b_07ba_odBoxOk 3
      ⟨4717, 4725, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_27 :
    b3b_07ba_odBoxOk 3
      ⟨4725, 4733, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_28 :
    b3b_07ba_odBoxOk 3
      ⟨4733, 4741, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_29 :
    b3b_07ba_odBoxOk 3
      ⟨4741, 4757, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_30 :
    b3b_07ba_odBoxOk 3
      ⟨4757, 4773, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_31 :
    b3b_07ba_odBoxOk 3
      ⟨4773, 4789, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_32 :
    b3b_07ba_odBoxOk 3
      ⟨4789, 4805, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_33 :
    b3b_07ba_odBoxOk 3
      ⟨4805, 4821, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_34 :
    b3b_07ba_odBoxOk 3
      ⟨4821, 4837, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_35 :
    b3b_07ba_odBoxOk 3
      ⟨4837, 4853, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_36 :
    b3b_07ba_odBoxOk 3
      ⟨4853, 4869, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_37 :
    b3b_07ba_odBoxOk 3
      ⟨4869, 4885, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_38 :
    b3b_07ba_odBoxOk 3
      ⟨4885, 4901, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_39 :
    b3b_07ba_odBoxOk 3
      ⟨4901, 4917, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_40 :
    b3b_07ba_odBoxOk 3
      ⟨4917, 4933, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_41 :
    b3b_07ba_odBoxOk 3
      ⟨4933, 4965, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_42 :
    b3b_07ba_odBoxOk 3
      ⟨4965, 4997, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_43 :
    b3b_07ba_odBoxOk 3
      ⟨4997, 5029, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_44 :
    b3b_07ba_odBoxOk 3
      ⟨5029, 5061, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_45 :
    b3b_07ba_odBoxOk 3
      ⟨5061, 5093, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_46 :
    b3b_07ba_odBoxOk 3
      ⟨5093, 5117, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od3_g0_47 :
    b3b_07ba_odBoxOk 3
      ⟨5117, 5141, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def b3b_07ba_od3_g0_boxes : List OddFastBox :=
  [⟨4293, 4325, 1024, 44, 12, 1, true⟩, ⟨4325, 4357, 1024, 44, 12, 1, true⟩,
   ⟨4357, 4389, 1024, 44, 12, 1, true⟩, ⟨4389, 4421, 1024, 44, 13, 1, true⟩,
   ⟨4421, 4453, 1024, 44, 13, 1, true⟩, ⟨4453, 4485, 1024, 44, 14, 1, true⟩,
   ⟨4485, 4517, 1024, 44, 17, 1, true⟩, ⟨4517, 4533, 1024, 44, 13, 1, true⟩,
   ⟨4533, 4549, 1024, 44, 13, 1, true⟩, ⟨4549, 4565, 1024, 44, 13, 1, true⟩,
   ⟨4565, 4581, 1024, 44, 14, 1, true⟩, ⟨4581, 4597, 1024, 44, 14, 1, true⟩,
   ⟨4597, 4613, 1024, 44, 14, 1, true⟩, ⟨4613, 4621, 1024, 44, 14, 1, false⟩,
   ⟨4621, 4629, 1024, 44, 14, 1, false⟩, ⟨4629, 4637, 1024, 44, 14, 1, false⟩,
   ⟨4637, 4645, 1024, 44, 14, 1, false⟩, ⟨4645, 4653, 1024, 44, 14, 1, false⟩,
   ⟨4653, 4661, 1024, 44, 14, 1, false⟩, ⟨4661, 4669, 1024, 44, 14, 1, false⟩,
   ⟨4669, 4677, 1024, 44, 14, 1, false⟩, ⟨4677, 4685, 1024, 44, 14, 1, false⟩,
   ⟨4685, 4693, 1024, 44, 14, 1, false⟩, ⟨4693, 4701, 1024, 44, 14, 1, false⟩,
   ⟨4701, 4709, 1024, 44, 14, 1, false⟩, ⟨4709, 4717, 1024, 44, 14, 1, false⟩,
   ⟨4717, 4725, 1024, 44, 14, 1, false⟩, ⟨4725, 4733, 1024, 44, 14, 1, false⟩,
   ⟨4733, 4741, 1024, 44, 13, 1, false⟩, ⟨4741, 4757, 1024, 44, 16, 1, false⟩,
   ⟨4757, 4773, 1024, 44, 14, 1, false⟩, ⟨4773, 4789, 1024, 44, 14, 1, false⟩,
   ⟨4789, 4805, 1024, 44, 13, 1, false⟩, ⟨4805, 4821, 1024, 44, 13, 1, false⟩,
   ⟨4821, 4837, 1024, 44, 13, 1, false⟩, ⟨4837, 4853, 1024, 44, 12, 1, false⟩,
   ⟨4853, 4869, 1024, 44, 12, 1, false⟩, ⟨4869, 4885, 1024, 44, 12, 1, false⟩,
   ⟨4885, 4901, 1024, 44, 12, 1, false⟩, ⟨4901, 4917, 1024, 44, 12, 1, false⟩,
   ⟨4917, 4933, 1024, 44, 12, 1, false⟩, ⟨4933, 4965, 1024, 44, 14, 1, false⟩,
   ⟨4965, 4997, 1024, 44, 13, 1, false⟩, ⟨4997, 5029, 1024, 44, 12, 1, false⟩,
   ⟨5029, 5061, 1024, 44, 12, 1, false⟩, ⟨5061, 5093, 1024, 44, 12, 1, false⟩,
   ⟨5093, 5117, 1024, 44, 11, 1, false⟩, ⟨5117, 5141, 1024, 44, 11, 1, false⟩]
private theorem b3b_07ba_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3b_07ba_pPos b3b_07ba_pNeg b3b_07ba_pPosCol b3b_07ba_pNegCol
      5170 5184 13050 13065 10000 3 48 1 5141 1024 4293 1024 b3b_07ba_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_28 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_29 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_30 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_31 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_32 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_33 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_34 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_35 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_36 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_37 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_38 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_39 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_40 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_41 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_42 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_43 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_44 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_45 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_46 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od3_g0_47 <|
  checkOddSegFast_nil (by decide)

private theorem b3b_07ba_od3_g0 :
    OnRect 5170 5184 13050 13065 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_07ba_alpha 48 1 3
        4293 1024 5141 1024) :=
  b3b_07ba_gOddSeg 3 4293 1024 (by decide) 5141 1024 (by decide)
    b3b_07ba_od3_g0_boxes rfl b3b_07ba_od3_g0_ok

private theorem b3b_07ba_od4_g0_0 :
    b3b_07ba_odBoxOk 4
      ⟨3061, 3073, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od4_g0_1 :
    b3b_07ba_odBoxOk 4
      ⟨3073, 3085, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od4_g0_2 :
    b3b_07ba_odBoxOk 4
      ⟨3085, 3097, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ba_od4_g0_3 :
    b3b_07ba_odBoxOk 4
      ⟨3097, 3109, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
private def b3b_07ba_od4_g0_boxes : List OddFastBox :=
  [⟨3061, 3073, 512, 43, 11, 1, false⟩, ⟨3073, 3085, 512, 42, 11, 1, false⟩,
   ⟨3085, 3097, 512, 42, 11, 1, false⟩, ⟨3097, 3109, 512, 42, 11, 1, false⟩]
private theorem b3b_07ba_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3b_07ba_pPos b3b_07ba_pNeg b3b_07ba_pPosCol b3b_07ba_pNegCol
      5170 5184 13050 13065 10000 4 48 1 3109 512 3061 512 b3b_07ba_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od4_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b3b_07ba_od4_g0 :
    OnRect 5170 5184 13050 13065 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_07ba_alpha 48 1 4
        3061 512 3109 512) :=
  b3b_07ba_gOddSeg 4 3061 512 (by decide) 3109 512 (by decide)
    b3b_07ba_od4_g0_boxes rfl b3b_07ba_od4_g0_ok

private theorem b3b_07ba_od6_g0_0 :
    b3b_07ba_odBoxOk 6
      ⟨7585, 7617, 1024, 41, 12, 1, true⟩ = true := by
  decide +kernel
private def b3b_07ba_od6_g0_boxes : List OddFastBox :=
  [⟨7585, 7617, 1024, 41, 12, 1, true⟩]
private theorem b3b_07ba_od6_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3b_07ba_pPos b3b_07ba_pNeg b3b_07ba_pPosCol b3b_07ba_pNegCol
      5170 5184 13050 13065 10000 6 48 1 7617 1024 7585 1024 b3b_07ba_od6_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3b_07ba_od6_g0_0 <|
  checkOddSegFast_nil (by decide)

private theorem b3b_07ba_od6_g0 :
    OnRect 5170 5184 13050 13065 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_07ba_alpha 48 1 6
        7585 1024 7617 1024) :=
  b3b_07ba_gOddSeg 6 7585 1024 (by decide) 7617 1024 (by decide)
    b3b_07ba_od6_g0_boxes rfl b3b_07ba_od6_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
