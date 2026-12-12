/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02bCore

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5120, 0.5145] x [1.0250, 1.0500]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..5]` for `lm6HiA02b` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiA02b_od0_0 :
    lm6HiA02b_odBoxOk 0 ⟨48, 49, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od0_1 :
    lm6HiA02b_odBoxOk 0 ⟨49, 51, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od0_2 :
    lm6HiA02b_odBoxOk 0 ⟨51, 55, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od0_3 :
    lm6HiA02b_odBoxOk 0 ⟨55, 59, 16, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od0_4 :
    lm6HiA02b_odBoxOk 0 ⟨59, 63, 16, 37, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od0_5 :
    lm6HiA02b_odBoxOk 0 ⟨63, 71, 16, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od0_6 :
    lm6HiA02b_odBoxOk 0 ⟨71, 79, 16, 36, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od0_7 :
    lm6HiA02b_odBoxOk 0 ⟨79, 87, 16, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od0_8 :
    lm6HiA02b_odBoxOk 0 ⟨87, 95, 16, 35, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od0_9 :
    lm6HiA02b_odBoxOk 0 ⟨95, 111, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od0_10 :
    lm6HiA02b_odBoxOk 0 ⟨111, 127, 16, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od0_11 :
    lm6HiA02b_odBoxOk 0 ⟨127, 143, 16, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od0_12 :
    lm6HiA02b_odBoxOk 0 ⟨143, 159, 16, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od0_13 :
    lm6HiA02b_odBoxOk 0 ⟨159, 175, 16, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od0_14 :
    lm6HiA02b_odBoxOk 0 ⟨175, 191, 16, 30, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od0_15 :
    lm6HiA02b_odBoxOk 0 ⟨191, 223, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od0_16 :
    lm6HiA02b_odBoxOk 0 ⟨223, 255, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od0_17 :
    lm6HiA02b_odBoxOk 0 ⟨255, 287, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od0_18 :
    lm6HiA02b_odBoxOk 0 ⟨287, 319, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od0_19 :
    lm6HiA02b_odBoxOk 0 ⟨319, 351, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od0_20 :
    lm6HiA02b_odBoxOk 0 ⟨351, 383, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od0_21 :
    lm6HiA02b_odBoxOk 0 ⟨383, 447, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od0_22 :
    lm6HiA02b_odBoxOk 0 ⟨447, 511, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od0_23 :
    lm6HiA02b_odBoxOk 0 ⟨511, 575, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od0_24 :
    lm6HiA02b_odBoxOk 0 ⟨575, 639, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od0_25 :
    lm6HiA02b_odBoxOk 0 ⟨639, 640, 16, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA02b_od0_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA02b_pPos lm6HiA02b_pNeg
      lm6HiA02b_pPosCol lm6HiA02b_pNegCol 1024 1029 2050 2100 2000 0
      40 1 3 1 lm6HiA02b_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od0_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od0_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od0_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od0_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA02b_od1_0 :
    lm6HiA02b_odBoxOk 1 ⟨64, 65, 32, 38, 13, 4, true⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od1_1 :
    lm6HiA02b_odBoxOk 1 ⟨65, 67, 32, 38, 11, 4, true⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od1_2 :
    lm6HiA02b_odBoxOk 1 ⟨67, 69, 32, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od1_3 :
    lm6HiA02b_odBoxOk 1 ⟨69, 71, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od1_4 :
    lm6HiA02b_odBoxOk 1 ⟨71, 75, 32, 38, 11, 4, true⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od1_5 :
    lm6HiA02b_odBoxOk 1 ⟨75, 79, 32, 38, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od1_6 :
    lm6HiA02b_odBoxOk 1 ⟨79, 83, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od1_7 :
    lm6HiA02b_odBoxOk 1 ⟨83, 87, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od1_8 :
    lm6HiA02b_odBoxOk 1 ⟨87, 91, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od1_9 :
    lm6HiA02b_odBoxOk 1 ⟨91, 95, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od1_10 :
    lm6HiA02b_odBoxOk 1 ⟨95, 99, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od1_11 :
    lm6HiA02b_odBoxOk 1 ⟨99, 107, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od1_12 :
    lm6HiA02b_odBoxOk 1 ⟨107, 115, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od1_13 :
    lm6HiA02b_odBoxOk 1 ⟨115, 123, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od1_14 :
    lm6HiA02b_odBoxOk 1 ⟨123, 131, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od1_15 :
    lm6HiA02b_odBoxOk 1 ⟨131, 147, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od1_16 :
    lm6HiA02b_odBoxOk 1 ⟨147, 163, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od1_17 :
    lm6HiA02b_odBoxOk 1 ⟨163, 179, 32, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od1_18 :
    lm6HiA02b_odBoxOk 1 ⟨179, 195, 32, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od1_19 :
    lm6HiA02b_odBoxOk 1 ⟨195, 211, 32, 34, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od1_20 :
    lm6HiA02b_odBoxOk 1 ⟨211, 243, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od1_21 :
    lm6HiA02b_odBoxOk 1 ⟨243, 275, 32, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od1_22 :
    lm6HiA02b_odBoxOk 1 ⟨275, 307, 32, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od1_23 :
    lm6HiA02b_odBoxOk 1 ⟨307, 339, 32, 31, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od1_24 :
    lm6HiA02b_odBoxOk 1 ⟨339, 371, 32, 30, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od1_25 :
    lm6HiA02b_odBoxOk 1 ⟨371, 435, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od1_26 :
    lm6HiA02b_odBoxOk 1 ⟨435, 499, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od1_27 :
    lm6HiA02b_odBoxOk 1 ⟨499, 563, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od1_28 :
    lm6HiA02b_odBoxOk 1 ⟨563, 627, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od1_29 :
    lm6HiA02b_odBoxOk 1 ⟨627, 691, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od1_30 :
    lm6HiA02b_odBoxOk 1 ⟨691, 819, 32, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od1_31 :
    lm6HiA02b_odBoxOk 1 ⟨819, 947, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od1_32 :
    lm6HiA02b_odBoxOk 1 ⟨947, 1075, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od1_33 :
    lm6HiA02b_odBoxOk 1 ⟨1075, 1203, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od1_34 :
    lm6HiA02b_odBoxOk 1 ⟨1203, 1280, 32, 3, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA02b_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA02b_pPos lm6HiA02b_pNeg
      lm6HiA02b_pPosCol lm6HiA02b_pNegCol 1024 1029 2050 2100 2000 1
      40 1 2 1 lm6HiA02b_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od1_34 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA02b_od2_0 :
    lm6HiA02b_odBoxOk 2 ⟨24, 25, 8, 37, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od2_1 :
    lm6HiA02b_odBoxOk 2 ⟨50, 51, 16, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od2_2 :
    lm6HiA02b_odBoxOk 2 ⟨51, 52, 16, 37, 14, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od2_3 :
    lm6HiA02b_odBoxOk 2 ⟨26, 27, 8, 37, 11, 4, true⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od2_4 :
    lm6HiA02b_odBoxOk 2 ⟨27, 28, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od2_5 :
    lm6HiA02b_odBoxOk 2 ⟨28, 29, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od2_6 :
    lm6HiA02b_odBoxOk 2 ⟨29, 31, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od2_7 :
    lm6HiA02b_odBoxOk 2 ⟨31, 33, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od2_8 :
    lm6HiA02b_odBoxOk 2 ⟨33, 35, 8, 36, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od2_9 :
    lm6HiA02b_odBoxOk 2 ⟨35, 39, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od2_10 :
    lm6HiA02b_odBoxOk 2 ⟨39, 43, 8, 36, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od2_11 :
    lm6HiA02b_odBoxOk 2 ⟨43, 47, 8, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od2_12 :
    lm6HiA02b_odBoxOk 2 ⟨47, 51, 8, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od2_13 :
    lm6HiA02b_odBoxOk 2 ⟨51, 59, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od2_14 :
    lm6HiA02b_odBoxOk 2 ⟨59, 67, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od2_15 :
    lm6HiA02b_odBoxOk 2 ⟨67, 75, 8, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od2_16 :
    lm6HiA02b_odBoxOk 2 ⟨75, 83, 8, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od2_17 :
    lm6HiA02b_odBoxOk 2 ⟨83, 91, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od2_18 :
    lm6HiA02b_odBoxOk 2 ⟨91, 99, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od2_19 :
    lm6HiA02b_odBoxOk 2 ⟨99, 115, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od2_20 :
    lm6HiA02b_odBoxOk 2 ⟨115, 131, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od2_21 :
    lm6HiA02b_odBoxOk 2 ⟨131, 147, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od2_22 :
    lm6HiA02b_odBoxOk 2 ⟨147, 163, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od2_23 :
    lm6HiA02b_odBoxOk 2 ⟨163, 179, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od2_24 :
    lm6HiA02b_odBoxOk 2 ⟨179, 195, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od2_25 :
    lm6HiA02b_odBoxOk 2 ⟨195, 227, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od2_26 :
    lm6HiA02b_odBoxOk 2 ⟨227, 259, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od2_27 :
    lm6HiA02b_odBoxOk 2 ⟨259, 291, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od2_28 :
    lm6HiA02b_odBoxOk 2 ⟨291, 320, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA02b_od2_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA02b_pPos lm6HiA02b_pNeg
      lm6HiA02b_pPosCol lm6HiA02b_pNegCol 1024 1029 2050 2100 2000 2
      40 1 3 1 lm6HiA02b_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od2_28 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA02b_od3_0 :
    lm6HiA02b_odBoxOk 3 ⟨16, 17, 4, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od3_1 :
    lm6HiA02b_odBoxOk 3 ⟨17, 18, 4, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od3_2 :
    lm6HiA02b_odBoxOk 3 ⟨36, 37, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od3_3 :
    lm6HiA02b_odBoxOk 3 ⟨37, 38, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od3_4 :
    lm6HiA02b_odBoxOk 3 ⟨19, 20, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od3_5 :
    lm6HiA02b_odBoxOk 3 ⟨20, 21, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od3_6 :
    lm6HiA02b_odBoxOk 3 ⟨21, 22, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od3_7 :
    lm6HiA02b_odBoxOk 3 ⟨11, 12, 2, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od3_8 :
    lm6HiA02b_odBoxOk 3 ⟨12, 13, 2, 34, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od3_9 :
    lm6HiA02b_odBoxOk 3 ⟨13, 14, 2, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od3_10 :
    lm6HiA02b_odBoxOk 3 ⟨14, 15, 2, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od3_11 :
    lm6HiA02b_odBoxOk 3 ⟨15, 17, 2, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od3_12 :
    lm6HiA02b_odBoxOk 3 ⟨17, 19, 2, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od3_13 :
    lm6HiA02b_odBoxOk 3 ⟨19, 21, 2, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od3_14 :
    lm6HiA02b_odBoxOk 3 ⟨21, 23, 2, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od3_15 :
    lm6HiA02b_odBoxOk 3 ⟨23, 27, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od3_16 :
    lm6HiA02b_odBoxOk 3 ⟨27, 31, 2, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od3_17 :
    lm6HiA02b_odBoxOk 3 ⟨31, 35, 2, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od3_18 :
    lm6HiA02b_odBoxOk 3 ⟨35, 39, 2, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od3_19 :
    lm6HiA02b_odBoxOk 3 ⟨39, 43, 2, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od3_20 :
    lm6HiA02b_odBoxOk 3 ⟨43, 47, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od3_21 :
    lm6HiA02b_odBoxOk 3 ⟨47, 55, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od3_22 :
    lm6HiA02b_odBoxOk 3 ⟨55, 63, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od3_23 :
    lm6HiA02b_odBoxOk 3 ⟨63, 71, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od3_24 :
    lm6HiA02b_odBoxOk 3 ⟨71, 79, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od3_25 :
    lm6HiA02b_odBoxOk 3 ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA02b_od3_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA02b_pPos lm6HiA02b_pNeg
      lm6HiA02b_pPosCol lm6HiA02b_pNegCol 1024 1029 2050 2100 2000 3
      40 1 4 1 lm6HiA02b_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od3_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA02b_od4_0 :
    lm6HiA02b_odBoxOk 4 ⟨20, 21, 4, 35, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od4_1 :
    lm6HiA02b_odBoxOk 4 ⟨21, 23, 4, 35, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od4_2 :
    lm6HiA02b_odBoxOk 4 ⟨23, 25, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od4_3 :
    lm6HiA02b_odBoxOk 4 ⟨25, 27, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od4_4 :
    lm6HiA02b_odBoxOk 4 ⟨27, 29, 4, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od4_5 :
    lm6HiA02b_odBoxOk 4 ⟨29, 33, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od4_6 :
    lm6HiA02b_odBoxOk 4 ⟨33, 37, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od4_7 :
    lm6HiA02b_odBoxOk 4 ⟨37, 41, 4, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od4_8 :
    lm6HiA02b_odBoxOk 4 ⟨41, 45, 4, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od4_9 :
    lm6HiA02b_odBoxOk 4 ⟨45, 49, 4, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od4_10 :
    lm6HiA02b_odBoxOk 4 ⟨49, 53, 4, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od4_11 :
    lm6HiA02b_odBoxOk 4 ⟨53, 61, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od4_12 :
    lm6HiA02b_odBoxOk 4 ⟨61, 69, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od4_13 :
    lm6HiA02b_odBoxOk 4 ⟨69, 77, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od4_14 :
    lm6HiA02b_odBoxOk 4 ⟨77, 85, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od4_15 :
    lm6HiA02b_odBoxOk 4 ⟨85, 93, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od4_16 :
    lm6HiA02b_odBoxOk 4 ⟨93, 101, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od4_17 :
    lm6HiA02b_odBoxOk 4 ⟨101, 117, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od4_18 :
    lm6HiA02b_odBoxOk 4 ⟨117, 133, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od4_19 :
    lm6HiA02b_odBoxOk 4 ⟨133, 149, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od4_20 :
    lm6HiA02b_odBoxOk 4 ⟨149, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA02b_od4_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA02b_pPos lm6HiA02b_pNeg
      lm6HiA02b_pPosCol lm6HiA02b_pNegCol 1024 1029 2050 2100 2000 4
      40 1 5 1 lm6HiA02b_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od4_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA02b_od5_0 :
    lm6HiA02b_odBoxOk 5 ⟨24, 25, 4, 34, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od5_1 :
    lm6HiA02b_odBoxOk 5 ⟨25, 26, 4, 34, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od5_2 :
    lm6HiA02b_odBoxOk 5 ⟨26, 27, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od5_3 :
    lm6HiA02b_odBoxOk 5 ⟨27, 28, 4, 34, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od5_4 :
    lm6HiA02b_odBoxOk 5 ⟨14, 15, 2, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od5_5 :
    lm6HiA02b_odBoxOk 5 ⟨15, 16, 2, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od5_6 :
    lm6HiA02b_odBoxOk 5 ⟨16, 17, 2, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od5_7 :
    lm6HiA02b_odBoxOk 5 ⟨17, 19, 2, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od5_8 :
    lm6HiA02b_odBoxOk 5 ⟨19, 21, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od5_9 :
    lm6HiA02b_odBoxOk 5 ⟨21, 23, 2, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od5_10 :
    lm6HiA02b_odBoxOk 5 ⟨23, 25, 2, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od5_11 :
    lm6HiA02b_odBoxOk 5 ⟨25, 29, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od5_12 :
    lm6HiA02b_odBoxOk 5 ⟨29, 33, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od5_13 :
    lm6HiA02b_odBoxOk 5 ⟨33, 37, 2, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od5_14 :
    lm6HiA02b_odBoxOk 5 ⟨37, 41, 2, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od5_15 :
    lm6HiA02b_odBoxOk 5 ⟨41, 45, 2, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od5_16 :
    lm6HiA02b_odBoxOk 5 ⟨45, 53, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od5_17 :
    lm6HiA02b_odBoxOk 5 ⟨53, 61, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od5_18 :
    lm6HiA02b_odBoxOk 5 ⟨61, 69, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od5_19 :
    lm6HiA02b_odBoxOk 5 ⟨69, 77, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02b_od5_20 :
    lm6HiA02b_odBoxOk 5 ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA02b_od5_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA02b_pPos lm6HiA02b_pNeg
      lm6HiA02b_pPosCol lm6HiA02b_pNegCol 1024 1029 2050 2100 2000 5
      40 1 6 1 lm6HiA02b_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02b_od5_20 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
