/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DParentContinuumCert
import all PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B02bCore

/-!
# Tile-level gap boxes for `b6r7b_02b` (windows the parent `pcp038` could not cover)
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap


private theorem b6r7b_02b_gEvenSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List EvenFastBox) (hne : boxes.isEmpty = false)
    (h : checkEvenSegFast s35_scale 11 s35_sqrt2I b6r7b_02b_m11 b6r7b_02b_m12 b6r7b_02b_m22
      b6r7b_02b_m11Col b6r7b_02b_m12Col b6r7b_02b_m22Col
      b6r7b_02b_hsI b6r7b_02b_hσI b6r7b_02b_heI
      ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 103645 103680 279970 279983 200000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 b6r7b_02b_alpha
        48 1 ℓ aN aD bN bD) :=
  evenSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6r7b_02b_alpha
    e11s35_eqTableW e11s35_eqTableW_encloses
    b6r7b_02b_m11 b6r7b_02b_m12 b6r7b_02b_m22
    b6r7b_02b_m11Col b6r7b_02b_m12Col b6r7b_02b_m22Col
    (by decide) (by decide) (by decide) b6r7b_02b_mat_ok
    b6r7b_02b_m11Col_ok b6r7b_02b_m12Col_ok b6r7b_02b_m22Col_ok
    (by decide) (by decide) ℓ aN aD haD bN bD hbD boxes hne h

private theorem b6r7b_02b_gOddSeg (ℓ : ℕ) (aN : ℤ) (aD : ℕ) (haD : 0 < aD) (bN : ℤ) (bD : ℕ)
    (hbD : 0 < bD) (boxes : List OddFastBox) (hne : boxes.isEmpty = false)
    (h : checkOddSegFast s35_scale 11 s35_sqrt2I b6r7b_02b_pPos b6r7b_02b_pNeg
      b6r7b_02b_pPosCol b6r7b_02b_pNegCol
      103645 103680 279970 279983 200000 ℓ 48 1 bN bD aN aD boxes = true) :
    OnRect 103645 103680 279970 279983 200000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r7b_02b_alpha
        48 1 ℓ aN aD bN bD) := by
  have hδ0M : b6r7b_02b_δ0I.Mem s35_scale
      (((279970 + 279983 - (103645 + 103680) : ℤ) : ℝ) / ((2 * 200000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hhδM : b6r7b_02b_hδI.Mem s35_scale
      (((279983 - 279970 + (103680 - 103645) : ℤ) : ℝ) / ((2 * 200000 : ℕ) : ℝ)) :=
    SInterval.mem_ofRat (by decide) _ (by decide)
  have hpmT := checkPmTableC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r7b_02b_pmT_ok
  have hst := checkStripC3_encloses (by decide) hδ0M hhδM e11s35_radTaylor_encloses
    b6r7b_02b_strip_ok
  have hddT := checkDdTableC3_encloses (by decide) hδ0M hhδM hst b6r7b_02b_ddT_ok
  have hrpT := checkRpTableC3_encloses (by decide) hδ0M hhδM hddT b6r7b_02b_rpT_ok
  exact oddSegOn_of_check_list (by decide) (by decide) s35_sqrt2I_mem (by decide) b6r7b_02b_alpha
    (by decide) (by decide) (by decide) hpmT hrpT b6r7b_02b_psi_ok
    b6r7b_02b_pPosCol_ok b6r7b_02b_pNegCol_ok
    (by decide) ℓ aN aD haD bN bD hbD boxes hne h
private theorem b6r7b_02b_od0_g0_0 :
    b6r7b_02b_odBoxOk 0
      ⟨768, 769, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od0_g0_1 :
    b6r7b_02b_odBoxOk 0
      ⟨769, 771, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od0_g0_2 :
    b6r7b_02b_odBoxOk 0
      ⟨771, 772, 256, 51, 9, 1, false⟩ = true := by
  decide +kernel
private def b6r7b_02b_od0_g0_boxes : List OddFastBox :=
  [⟨768, 769, 256, 51, 16, 1, false⟩, ⟨769, 771, 256, 45, 11, 1, false⟩,
   ⟨771, 772, 256, 51, 9, 1, false⟩]
private theorem b6r7b_02b_od0_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r7b_02b_pPos b6r7b_02b_pNeg b6r7b_02b_pPosCol b6r7b_02b_pNegCol
      103645 103680 279970 279983 200000 0 48 1 772 256 768 256 b6r7b_02b_od0_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od0_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od0_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od0_g0_2 <|
  checkOddSegFast_nil (by decide)

private theorem b6r7b_02b_od0_g0 :
    OnRect 103645 103680 279970 279983 200000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r7b_02b_alpha 48 1 0
        768 256 772 256) :=
  b6r7b_02b_gOddSeg 0 768 256 (by decide) 772 256 (by decide)
    b6r7b_02b_od0_g0_boxes rfl b6r7b_02b_od0_g0_ok

private theorem b6r7b_02b_od1_g0_0 :
    b6r7b_02b_odBoxOk 1
      ⟨512, 513, 256, 52, 18, 4, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od1_g0_1 :
    b6r7b_02b_odBoxOk 1
      ⟨513, 515, 256, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od1_g0_2 :
    b6r7b_02b_odBoxOk 1
      ⟨515, 516, 256, 52, 8, 1, true⟩ = true := by
  decide +kernel
private def b6r7b_02b_od1_g0_boxes : List OddFastBox :=
  [⟨512, 513, 256, 52, 18, 4, true⟩, ⟨513, 515, 256, 46, 10, 1, true⟩,
   ⟨515, 516, 256, 52, 8, 1, true⟩]
private theorem b6r7b_02b_od1_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r7b_02b_pPos b6r7b_02b_pNeg b6r7b_02b_pPosCol b6r7b_02b_pNegCol
      103645 103680 279970 279983 200000 1 48 1 516 256 512 256 b6r7b_02b_od1_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od1_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od1_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od1_g0_2 <|
  checkOddSegFast_nil (by decide)

private theorem b6r7b_02b_od1_g0 :
    OnRect 103645 103680 279970 279983 200000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r7b_02b_alpha 48 1 1
        512 256 516 256) :=
  b6r7b_02b_gOddSeg 1 512 256 (by decide) 516 256 (by decide)
    b6r7b_02b_od1_g0_boxes rfl b6r7b_02b_od1_g0_ok

private theorem b6r7b_02b_od2_g0_0 :
    b6r7b_02b_odBoxOk 2
      ⟨4160, 4163, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_g0_1 :
    b6r7b_02b_odBoxOk 2
      ⟨4163, 4166, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_g0_2 :
    b6r7b_02b_odBoxOk 2
      ⟨4166, 4169, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_g0_3 :
    b6r7b_02b_odBoxOk 2
      ⟨4169, 4172, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_g0_4 :
    b6r7b_02b_odBoxOk 2
      ⟨4172, 4175, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_g0_5 :
    b6r7b_02b_odBoxOk 2
      ⟨4175, 4178, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_g0_6 :
    b6r7b_02b_odBoxOk 2
      ⟨4178, 4181, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_g0_7 :
    b6r7b_02b_odBoxOk 2
      ⟨4181, 4184, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_g0_8 :
    b6r7b_02b_odBoxOk 2
      ⟨4184, 4187, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_g0_9 :
    b6r7b_02b_odBoxOk 2
      ⟨4187, 4190, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_g0_10 :
    b6r7b_02b_odBoxOk 2
      ⟨4190, 4193, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_g0_11 :
    b6r7b_02b_odBoxOk 2
      ⟨4193, 4196, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_g0_12 :
    b6r7b_02b_odBoxOk 2
      ⟨4196, 4199, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_g0_13 :
    b6r7b_02b_odBoxOk 2
      ⟨4199, 4202, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od2_g0_14 :
    b6r7b_02b_odBoxOk 2
      ⟨2101, 2104, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private def b6r7b_02b_od2_g0_boxes : List OddFastBox :=
  [⟨4160, 4163, 1024, 50, 16, 1, false⟩, ⟨4163, 4166, 1024, 50, 16, 1, false⟩,
   ⟨4166, 4169, 1024, 50, 17, 1, false⟩, ⟨4169, 4172, 1024, 50, 17, 1, false⟩,
   ⟨4172, 4175, 1024, 50, 17, 1, false⟩, ⟨4175, 4178, 1024, 50, 17, 1, false⟩,
   ⟨4178, 4181, 1024, 50, 17, 1, false⟩, ⟨4181, 4184, 1024, 50, 17, 1, false⟩,
   ⟨4184, 4187, 1024, 50, 17, 1, false⟩, ⟨4187, 4190, 1024, 50, 16, 1, false⟩,
   ⟨4190, 4193, 1024, 50, 16, 1, false⟩, ⟨4193, 4196, 1024, 50, 15, 1, false⟩,
   ⟨4196, 4199, 1024, 50, 15, 1, false⟩, ⟨4199, 4202, 1024, 50, 15, 1, false⟩,
   ⟨2101, 2104, 512, 50, 17, 1, false⟩]
private theorem b6r7b_02b_od2_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r7b_02b_pPos b6r7b_02b_pNeg b6r7b_02b_pPosCol b6r7b_02b_pNegCol
      103645 103680 279970 279983 200000 2 48 1 2104 512 4160 1024 b6r7b_02b_od2_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od2_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od2_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od2_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od2_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od2_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od2_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od2_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od2_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od2_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od2_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od2_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od2_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od2_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od2_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od2_g0_14 <|
  checkOddSegFast_nil (by decide)

private theorem b6r7b_02b_od2_g0 :
    OnRect 103645 103680 279970 279983 200000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r7b_02b_alpha 48 1 2
        4160 1024 2104 512) :=
  b6r7b_02b_gOddSeg 2 4160 1024 (by decide) 2104 512 (by decide)
    b6r7b_02b_od2_g0_boxes rfl b6r7b_02b_od2_g0_ok

private theorem b6r7b_02b_od3_g0_0 :
    b6r7b_02b_odBoxOk 3
      ⟨4717, 4719, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od3_g0_1 :
    b6r7b_02b_odBoxOk 3
      ⟨4719, 4721, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od3_g0_2 :
    b6r7b_02b_odBoxOk 3
      ⟨4721, 4723, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od3_g0_3 :
    b6r7b_02b_odBoxOk 3
      ⟨4723, 4725, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od3_g0_4 :
    b6r7b_02b_odBoxOk 3
      ⟨4725, 4727, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od3_g0_5 :
    b6r7b_02b_odBoxOk 3
      ⟨4727, 4729, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od3_g0_6 :
    b6r7b_02b_odBoxOk 3
      ⟨4729, 4731, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od3_g0_7 :
    b6r7b_02b_odBoxOk 3
      ⟨4731, 4733, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od3_g0_8 :
    b6r7b_02b_odBoxOk 3
      ⟨4733, 4735, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od3_g0_9 :
    b6r7b_02b_odBoxOk 3
      ⟨4735, 4737, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od3_g0_10 :
    b6r7b_02b_odBoxOk 3
      ⟨4737, 4739, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od3_g0_11 :
    b6r7b_02b_odBoxOk 3
      ⟨4739, 4741, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od3_g0_12 :
    b6r7b_02b_odBoxOk 3
      ⟨4741, 4743, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od3_g0_13 :
    b6r7b_02b_odBoxOk 3
      ⟨4743, 4745, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od3_g0_14 :
    b6r7b_02b_odBoxOk 3
      ⟨4745, 4747, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od3_g0_15 :
    b6r7b_02b_odBoxOk 3
      ⟨4747, 4749, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private def b6r7b_02b_od3_g0_boxes : List OddFastBox :=
  [⟨4717, 4719, 1024, 50, 16, 1, false⟩, ⟨4719, 4721, 1024, 50, 16, 1, false⟩,
   ⟨4721, 4723, 1024, 50, 16, 1, false⟩, ⟨4723, 4725, 1024, 50, 16, 1, false⟩,
   ⟨4725, 4727, 1024, 50, 17, 1, false⟩, ⟨4727, 4729, 1024, 50, 18, 1, false⟩,
   ⟨4729, 4731, 1024, 50, 18, 1, false⟩, ⟨4731, 4733, 1024, 50, 18, 1, false⟩,
   ⟨4733, 4735, 1024, 50, 18, 1, false⟩, ⟨4735, 4737, 1024, 50, 18, 1, false⟩,
   ⟨4737, 4739, 1024, 50, 17, 1, false⟩, ⟨4739, 4741, 1024, 50, 16, 1, false⟩,
   ⟨4741, 4743, 1024, 50, 16, 1, false⟩, ⟨4743, 4745, 1024, 50, 16, 1, false⟩,
   ⟨4745, 4747, 1024, 50, 16, 1, false⟩, ⟨4747, 4749, 1024, 50, 16, 1, false⟩]
private theorem b6r7b_02b_od3_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r7b_02b_pPos b6r7b_02b_pNeg b6r7b_02b_pPosCol b6r7b_02b_pNegCol
      103645 103680 279970 279983 200000 3 48 1 4749 1024 4717 1024 b6r7b_02b_od3_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od3_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od3_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od3_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od3_g0_3 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od3_g0_4 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od3_g0_5 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od3_g0_6 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od3_g0_7 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od3_g0_8 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od3_g0_9 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od3_g0_10 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od3_g0_11 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od3_g0_12 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od3_g0_13 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od3_g0_14 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od3_g0_15 <|
  checkOddSegFast_nil (by decide)

private theorem b6r7b_02b_od3_g0 :
    OnRect 103645 103680 279970 279983 200000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r7b_02b_alpha 48 1 3
        4717 1024 4749 1024) :=
  b6r7b_02b_gOddSeg 3 4717 1024 (by decide) 4749 1024 (by decide)
    b6r7b_02b_od3_g0_boxes rfl b6r7b_02b_od3_g0_ok

private theorem b6r7b_02b_od4_g0_0 :
    b6r7b_02b_odBoxOk 4
      ⟨6291, 6295, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od4_g0_1 :
    b6r7b_02b_odBoxOk 4
      ⟨6295, 6299, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od4_g0_2 :
    b6r7b_02b_odBoxOk 4
      ⟨6299, 6303, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od4_g0_3 :
    b6r7b_02b_odBoxOk 4
      ⟨6303, 6307, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
private def b6r7b_02b_od4_g0_boxes : List OddFastBox :=
  [⟨6291, 6295, 1024, 48, 15, 1, false⟩, ⟨6295, 6299, 1024, 48, 15, 1, false⟩,
   ⟨6299, 6303, 1024, 48, 14, 1, false⟩, ⟨6303, 6307, 1024, 48, 13, 1, false⟩]
private theorem b6r7b_02b_od4_g0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      b6r7b_02b_pPos b6r7b_02b_pNeg b6r7b_02b_pPosCol b6r7b_02b_pNegCol
      103645 103680 279970 279983 200000 4 48 1 6307 1024 6291 1024 b6r7b_02b_od4_g0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od4_g0_0 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od4_g0_1 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od4_g0_2 <|
  checkOddSegFast_cons (by decide) (by decide) b6r7b_02b_od4_g0_3 <|
  checkOddSegFast_nil (by decide)

private theorem b6r7b_02b_od4_g0 :
    OnRect 103645 103680 279970 279983 200000
      (OddSegSem 11 (by decide) 10000000000000000000000000 b6r7b_02b_alpha 48 1 4
        6291 1024 6307 1024) :=
  b6r7b_02b_gOddSeg 4 6291 1024 (by decide) 6307 1024 (by decide)
    b6r7b_02b_od4_g0_boxes rfl b6r7b_02b_od4_g0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
