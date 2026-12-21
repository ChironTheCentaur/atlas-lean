/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B02abCore

/-!
# Tile-level gap boxes for `b3b_02ab` (windows the parent `pcp070` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b3b_02ab_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b3b_02ab_m11 b3b_02ab_m12 b3b_02ab_m22
      b3b_02ab_m11Col b3b_02ab_m12Col b3b_02ab_m22Col
      b3b_02ab_hsI b3b_02ab_hσI b3b_02ab_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 5170 5184 12735 12750 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b3b_02ab_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b3b_02ab_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b3b_02ab_m11 b3b_02ab_m12 b3b_02ab_m22
    b3b_02ab_m11Col b3b_02ab_m12Col b3b_02ab_m22Col
    (by decide) (by decide) (by decide) b3b_02ab_mat_ok
    b3b_02ab_m11Col_ok b3b_02ab_m12Col_ok b3b_02ab_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b3b_02ab_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b3b_02ab_pPos b3b_02ab_pNeg
      b3b_02ab_pPosCol b3b_02ab_pNegCol
      5170 5184 12735 12750 10000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 5170 5184 12735 12750 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_02ab_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b3b_02ab_δ0I.Mem s35_scale
      (((12735 + 12750 - (5170 + 5184) : ℤ) : ℝ) / ((2 * 10000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b3b_02ab_hδI.Mem s35_scale
      (((12750 - 12735 + (5184 - 5170) : ℤ) : ℝ) / ((2 * 10000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b3b_02ab_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b3b_02ab_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b3b_02ab_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b3b_02ab_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b3b_02ab_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b3b_02ab_psi_ok
    b3b_02ab_pPosCol_ok b3b_02ab_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b3b_02ab_od2_g0_0 :
    b3b_02ab_odBoxOk 2
      ⟨3425, 3448, 1024, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od2_g0_1 :
    b3b_02ab_odBoxOk 2
      ⟨3448, 3471, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od2_g0_2 :
    b3b_02ab_odBoxOk 2
      ⟨3471, 3494, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od2_g0_3 :
    b3b_02ab_odBoxOk 2
      ⟨3494, 3517, 1024, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od2_g0_4 :
    b3b_02ab_odBoxOk 2
      ⟨3517, 3540, 1024, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od2_g0_5 :
    b3b_02ab_odBoxOk 2
      ⟨7080, 7103, 2048, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od2_g0_6 :
    b3b_02ab_odBoxOk 2
      ⟨7103, 7126, 2048, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od2_g0_7 :
    b3b_02ab_odBoxOk 2
      ⟨7126, 7149, 2048, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od2_g0_8 :
    b3b_02ab_odBoxOk 2
      ⟨7149, 7195, 2048, 45, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od2_g0_9 :
    b3b_02ab_odBoxOk 2
      ⟨7195, 7218, 2048, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od2_g0_10 :
    b3b_02ab_odBoxOk 2
      ⟨7218, 7241, 2048, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od2_g0_11 :
    b3b_02ab_odBoxOk 2
      ⟨7241, 7264, 2048, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od2_g0_12 :
    b3b_02ab_odBoxOk 2
      ⟨7264, 7287, 2048, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od2_g0_13 :
    b3b_02ab_odBoxOk 2
      ⟨7287, 7310, 2048, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od2_g0_14 :
    b3b_02ab_odBoxOk 2
      ⟨7310, 7333, 2048, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od2_g0_15 :
    b3b_02ab_odBoxOk 2
      ⟨7333, 7379, 2048, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od2_g0_16 :
    b3b_02ab_odBoxOk 2
      ⟨7379, 7425, 2048, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od2_g0_17 :
    b3b_02ab_odBoxOk 2
      ⟨7425, 7471, 2048, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od2_g0_18 :
    b3b_02ab_odBoxOk 2
      ⟨7471, 7517, 2048, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od2_g0_19 :
    b3b_02ab_odBoxOk 2
      ⟨7517, 7586, 2048, 45, 14, 1, false⟩ = true := by
  decide +kernel
private def b3b_02ab_od2_g0_boxes : List OddFastBox :=
  [⟨3425, 3448, 1024, 45, 12, 1, true⟩, ⟨3448, 3471, 1024, 45, 13, 1, true⟩,
   ⟨3471, 3494, 1024, 45, 13, 1, true⟩, ⟨3494, 3517, 1024, 45, 15, 1, true⟩,
   ⟨3517, 3540, 1024, 45, 15, 4, true⟩, ⟨7080, 7103, 2048, 45, 14, 1, true⟩,
   ⟨7103, 7126, 2048, 45, 14, 1, true⟩, ⟨7126, 7149, 2048, 45, 14, 1, true⟩,
   ⟨7149, 7195, 2048, 45, 16, 4, true⟩, ⟨7195, 7218, 2048, 45, 14, 1, false⟩,
   ⟨7218, 7241, 2048, 45, 13, 1, false⟩, ⟨7241, 7264, 2048, 45, 13, 1, false⟩,
   ⟨7264, 7287, 2048, 45, 13, 1, false⟩, ⟨7287, 7310, 2048, 45, 13, 1, false⟩,
   ⟨7310, 7333, 2048, 45, 12, 1, false⟩, ⟨7333, 7379, 2048, 45, 14, 1, false⟩,
   ⟨7379, 7425, 2048, 45, 13, 1, false⟩, ⟨7425, 7471, 2048, 45, 12, 1, false⟩,
   ⟨7471, 7517, 2048, 45, 12, 1, false⟩, ⟨7517, 7586, 2048, 45, 14, 1, false⟩]
private theorem b3b_02ab_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3b_02ab_pPos b3b_02ab_pNeg b3b_02ab_pPosCol b3b_02ab_pNegCol
      5170 5184 12735 12750 10000 2 48 1 7586 2048 3425 1024 b3b_02ab_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od2_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od2_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od2_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od2_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od2_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od2_g0_19 <|
  checkOddSegFast_nil (by decide)

private theorem b3b_02ab_od2_g0 :
    OnRect 5170 5184 12735 12750 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_02ab_alpha 48 1 2
        3425 1024 7586 2048) :=
  b3b_02ab_gOddSeg 2 3425 1024 (by decide) 7586 2048 (by decide)
    b3b_02ab_od2_g0_boxes rfl b3b_02ab_od2_g0_ok

private theorem b3b_02ab_od3_g0_0 :
    b3b_02ab_odBoxOk 3
      ⟨4461, 4493, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od3_g0_1 :
    b3b_02ab_odBoxOk 3
      ⟨4493, 4525, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od3_g0_2 :
    b3b_02ab_odBoxOk 3
      ⟨4525, 4557, 1024, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od3_g0_3 :
    b3b_02ab_odBoxOk 3
      ⟨4557, 4589, 1024, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od3_g0_4 :
    b3b_02ab_odBoxOk 3
      ⟨4589, 4605, 1024, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od3_g0_5 :
    b3b_02ab_odBoxOk 3
      ⟨4605, 4621, 1024, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od3_g0_6 :
    b3b_02ab_odBoxOk 3
      ⟨4621, 4637, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od3_g0_7 :
    b3b_02ab_odBoxOk 3
      ⟨4637, 4653, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od3_g0_8 :
    b3b_02ab_odBoxOk 3
      ⟨4653, 4669, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od3_g0_9 :
    b3b_02ab_odBoxOk 3
      ⟨4669, 4685, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od3_g0_10 :
    b3b_02ab_odBoxOk 3
      ⟨4685, 4701, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od3_g0_11 :
    b3b_02ab_odBoxOk 3
      ⟨4701, 4717, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od3_g0_12 :
    b3b_02ab_odBoxOk 3
      ⟨4717, 4733, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od3_g0_13 :
    b3b_02ab_odBoxOk 3
      ⟨4733, 4749, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od3_g0_14 :
    b3b_02ab_odBoxOk 3
      ⟨4749, 4765, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od3_g0_15 :
    b3b_02ab_odBoxOk 3
      ⟨4765, 4781, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od3_g0_16 :
    b3b_02ab_odBoxOk 3
      ⟨4781, 4797, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od3_g0_17 :
    b3b_02ab_odBoxOk 3
      ⟨4797, 4813, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od3_g0_18 :
    b3b_02ab_odBoxOk 3
      ⟨4813, 4829, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od3_g0_19 :
    b3b_02ab_odBoxOk 3
      ⟨4829, 4845, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od3_g0_20 :
    b3b_02ab_odBoxOk 3
      ⟨4845, 4861, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od3_g0_21 :
    b3b_02ab_odBoxOk 3
      ⟨4861, 4877, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od3_g0_22 :
    b3b_02ab_odBoxOk 3
      ⟨4877, 4893, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od3_g0_23 :
    b3b_02ab_odBoxOk 3
      ⟨4893, 4909, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od3_g0_24 :
    b3b_02ab_odBoxOk 3
      ⟨4909, 4925, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od3_g0_25 :
    b3b_02ab_odBoxOk 3
      ⟨4925, 4957, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od3_g0_26 :
    b3b_02ab_odBoxOk 3
      ⟨4957, 4989, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od3_g0_27 :
    b3b_02ab_odBoxOk 3
      ⟨4989, 5013, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ab_od3_g0_28 :
    b3b_02ab_odBoxOk 3
      ⟨5013, 5037, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
private def b3b_02ab_od3_g0_boxes : List OddFastBox :=
  [⟨4461, 4493, 1024, 44, 13, 1, true⟩, ⟨4493, 4525, 1024, 44, 13, 1, true⟩,
   ⟨4525, 4557, 1024, 44, 14, 1, true⟩, ⟨4557, 4589, 1024, 44, 16, 1, true⟩,
   ⟨4589, 4605, 1024, 44, 12, 1, true⟩, ⟨4605, 4621, 1024, 44, 13, 1, true⟩,
   ⟨4621, 4637, 1024, 44, 14, 1, false⟩, ⟨4637, 4653, 1024, 44, 14, 1, false⟩,
   ⟨4653, 4669, 1024, 44, 14, 1, false⟩, ⟨4669, 4685, 1024, 44, 14, 1, false⟩,
   ⟨4685, 4701, 1024, 44, 14, 1, false⟩, ⟨4701, 4717, 1024, 44, 14, 1, false⟩,
   ⟨4717, 4733, 1024, 44, 14, 1, false⟩, ⟨4733, 4749, 1024, 44, 14, 1, false⟩,
   ⟨4749, 4765, 1024, 44, 13, 1, false⟩, ⟨4765, 4781, 1024, 44, 13, 1, false⟩,
   ⟨4781, 4797, 1024, 44, 13, 1, false⟩, ⟨4797, 4813, 1024, 44, 13, 1, false⟩,
   ⟨4813, 4829, 1024, 44, 12, 1, false⟩, ⟨4829, 4845, 1024, 44, 12, 1, false⟩,
   ⟨4845, 4861, 1024, 44, 12, 1, false⟩, ⟨4861, 4877, 1024, 44, 12, 1, false⟩,
   ⟨4877, 4893, 1024, 44, 12, 1, false⟩, ⟨4893, 4909, 1024, 44, 12, 1, false⟩,
   ⟨4909, 4925, 1024, 44, 12, 1, false⟩, ⟨4925, 4957, 1024, 44, 14, 1, false⟩,
   ⟨4957, 4989, 1024, 44, 13, 1, false⟩, ⟨4989, 5013, 1024, 44, 12, 1, false⟩,
   ⟨5013, 5037, 1024, 44, 11, 1, false⟩]
private theorem b3b_02ab_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b3b_02ab_pPos b3b_02ab_pNeg b3b_02ab_pPosCol b3b_02ab_pNegCol
      5170 5184 12735 12750 10000 3 48 1 5037 1024 4461 1024 b3b_02ab_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od3_g0_15 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od3_g0_16 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od3_g0_17 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od3_g0_18 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od3_g0_19 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od3_g0_20 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od3_g0_21 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od3_g0_22 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od3_g0_23 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od3_g0_24 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od3_g0_25 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od3_g0_26 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od3_g0_27 <|
  checkOddSegFast_cons (by decide) (by decide) b3b_02ab_od3_g0_28 <|
  checkOddSegFast_nil (by decide)

private theorem b3b_02ab_od3_g0 :
    OnRect 5170 5184 12735 12750 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b3b_02ab_alpha 48 1 3
        4461 1024 5037 1024) :=
  b3b_02ab_gOddSeg 3 4461 1024 (by decide) 5037 1024 (by decide)
    b3b_02ab_od3_g0_boxes rfl b3b_02ab_od3_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
