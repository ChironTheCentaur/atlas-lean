/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA00Core

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5060, 0.5090] x [0.9000, 0.9625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..6]` for `lm3HiA00` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiA00_od0_0 :
    lm3HiA00_odBoxOk 0 ⟨12, 13, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od0_1 :
    lm3HiA00_odBoxOk 0 ⟨13, 14, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od0_2 :
    lm3HiA00_odBoxOk 0 ⟨14, 15, 4, 33, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od0_3 :
    lm3HiA00_odBoxOk 0 ⟨15, 17, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od0_4 :
    lm3HiA00_odBoxOk 0 ⟨17, 19, 4, 32, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od0_5 :
    lm3HiA00_odBoxOk 0 ⟨19, 21, 4, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od0_6 :
    lm3HiA00_odBoxOk 0 ⟨21, 23, 4, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od0_7 :
    lm3HiA00_odBoxOk 0 ⟨23, 27, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od0_8 :
    lm3HiA00_odBoxOk 0 ⟨27, 31, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od0_9 :
    lm3HiA00_odBoxOk 0 ⟨31, 35, 4, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od0_10 :
    lm3HiA00_odBoxOk 0 ⟨35, 39, 4, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od0_11 :
    lm3HiA00_odBoxOk 0 ⟨39, 43, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od0_12 :
    lm3HiA00_odBoxOk 0 ⟨43, 47, 4, 26, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od0_13 :
    lm3HiA00_odBoxOk 0 ⟨47, 55, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od0_14 :
    lm3HiA00_odBoxOk 0 ⟨55, 63, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od0_15 :
    lm3HiA00_odBoxOk 0 ⟨63, 71, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od0_16 :
    lm3HiA00_odBoxOk 0 ⟨71, 79, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od0_17 :
    lm3HiA00_odBoxOk 0 ⟨79, 87, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od0_18 :
    lm3HiA00_odBoxOk 0 ⟨87, 95, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od0_19 :
    lm3HiA00_odBoxOk 0 ⟨95, 111, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od0_20 :
    lm3HiA00_odBoxOk 0 ⟨111, 127, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od0_21 :
    lm3HiA00_odBoxOk 0 ⟨127, 143, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od0_22 :
    lm3HiA00_odBoxOk 0 ⟨143, 144, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiA00_od0_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA00_pPos lm3HiA00_pNeg
      lm3HiA00_pPosCol lm3HiA00_pNegCol 1012 1018 1800 1925 2000 0
      36 1 3 1 lm3HiA00_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od0_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiA00_od1_0 :
    lm3HiA00_odBoxOk 1 ⟨16, 17, 8, 34, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od1_1 :
    lm3HiA00_odBoxOk 1 ⟨17, 18, 8, 34, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od1_2 :
    lm3HiA00_odBoxOk 1 ⟨18, 19, 8, 34, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od1_3 :
    lm3HiA00_odBoxOk 1 ⟨19, 20, 8, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od1_4 :
    lm3HiA00_odBoxOk 1 ⟨20, 21, 8, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od1_5 :
    lm3HiA00_odBoxOk 1 ⟨21, 22, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od1_6 :
    lm3HiA00_odBoxOk 1 ⟨22, 23, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od1_7 :
    lm3HiA00_odBoxOk 1 ⟨23, 24, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od1_8 :
    lm3HiA00_odBoxOk 1 ⟨24, 25, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od1_9 :
    lm3HiA00_odBoxOk 1 ⟨25, 27, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od1_10 :
    lm3HiA00_odBoxOk 1 ⟨27, 29, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od1_11 :
    lm3HiA00_odBoxOk 1 ⟨29, 31, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od1_12 :
    lm3HiA00_odBoxOk 1 ⟨31, 33, 8, 33, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od1_13 :
    lm3HiA00_odBoxOk 1 ⟨33, 37, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od1_14 :
    lm3HiA00_odBoxOk 1 ⟨37, 41, 8, 32, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od1_15 :
    lm3HiA00_odBoxOk 1 ⟨41, 45, 8, 31, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od1_16 :
    lm3HiA00_odBoxOk 1 ⟨45, 49, 8, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od1_17 :
    lm3HiA00_odBoxOk 1 ⟨49, 57, 8, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od1_18 :
    lm3HiA00_odBoxOk 1 ⟨57, 65, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od1_19 :
    lm3HiA00_odBoxOk 1 ⟨65, 73, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od1_20 :
    lm3HiA00_odBoxOk 1 ⟨73, 81, 8, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od1_21 :
    lm3HiA00_odBoxOk 1 ⟨81, 89, 8, 26, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od1_22 :
    lm3HiA00_odBoxOk 1 ⟨89, 105, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od1_23 :
    lm3HiA00_odBoxOk 1 ⟨105, 121, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od1_24 :
    lm3HiA00_odBoxOk 1 ⟨121, 137, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od1_25 :
    lm3HiA00_odBoxOk 1 ⟨137, 153, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od1_26 :
    lm3HiA00_odBoxOk 1 ⟨153, 169, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od1_27 :
    lm3HiA00_odBoxOk 1 ⟨169, 201, 8, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od1_28 :
    lm3HiA00_odBoxOk 1 ⟨201, 233, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od1_29 :
    lm3HiA00_odBoxOk 1 ⟨233, 265, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od1_30 :
    lm3HiA00_odBoxOk 1 ⟨265, 288, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiA00_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA00_pPos lm3HiA00_pNeg
      lm3HiA00_pPosCol lm3HiA00_pNegCol 1012 1018 1800 1925 2000 1
      36 1 2 1 lm3HiA00_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od1_30 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiA00_od2_0 :
    lm3HiA00_odBoxOk 2 ⟨24, 25, 8, 33, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od2_1 :
    lm3HiA00_odBoxOk 2 ⟨25, 26, 8, 33, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od2_2 :
    lm3HiA00_odBoxOk 2 ⟨26, 27, 8, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od2_3 :
    lm3HiA00_odBoxOk 2 ⟨27, 29, 8, 33, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od2_4 :
    lm3HiA00_odBoxOk 2 ⟨29, 31, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od2_5 :
    lm3HiA00_odBoxOk 2 ⟨31, 33, 8, 33, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od2_6 :
    lm3HiA00_odBoxOk 2 ⟨33, 35, 8, 32, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od2_7 :
    lm3HiA00_odBoxOk 2 ⟨35, 39, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od2_8 :
    lm3HiA00_odBoxOk 2 ⟨39, 43, 8, 32, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od2_9 :
    lm3HiA00_odBoxOk 2 ⟨43, 47, 8, 31, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od2_10 :
    lm3HiA00_odBoxOk 2 ⟨47, 51, 8, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od2_11 :
    lm3HiA00_odBoxOk 2 ⟨51, 59, 8, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od2_12 :
    lm3HiA00_odBoxOk 2 ⟨59, 67, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od2_13 :
    lm3HiA00_odBoxOk 2 ⟨67, 75, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od2_14 :
    lm3HiA00_odBoxOk 2 ⟨75, 83, 8, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od2_15 :
    lm3HiA00_odBoxOk 2 ⟨83, 91, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od2_16 :
    lm3HiA00_odBoxOk 2 ⟨91, 107, 8, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od2_17 :
    lm3HiA00_odBoxOk 2 ⟨107, 123, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od2_18 :
    lm3HiA00_odBoxOk 2 ⟨123, 139, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od2_19 :
    lm3HiA00_odBoxOk 2 ⟨139, 155, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od2_20 :
    lm3HiA00_odBoxOk 2 ⟨155, 171, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od2_21 :
    lm3HiA00_odBoxOk 2 ⟨171, 187, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od2_22 :
    lm3HiA00_odBoxOk 2 ⟨187, 219, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od2_23 :
    lm3HiA00_odBoxOk 2 ⟨219, 251, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od2_24 :
    lm3HiA00_odBoxOk 2 ⟨251, 283, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od2_25 :
    lm3HiA00_odBoxOk 2 ⟨283, 288, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiA00_od2_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA00_pPos lm3HiA00_pNeg
      lm3HiA00_pPosCol lm3HiA00_pNegCol 1012 1018 1800 1925 2000 2
      36 1 3 1 lm3HiA00_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od2_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiA00_od3_0 :
    lm3HiA00_odBoxOk 3 ⟨16, 17, 4, 32, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od3_1 :
    lm3HiA00_odBoxOk 3 ⟨17, 18, 4, 32, 15, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od3_2 :
    lm3HiA00_odBoxOk 3 ⟨36, 37, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od3_3 :
    lm3HiA00_odBoxOk 3 ⟨37, 38, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od3_4 :
    lm3HiA00_odBoxOk 3 ⟨19, 20, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od3_5 :
    lm3HiA00_odBoxOk 3 ⟨20, 21, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od3_6 :
    lm3HiA00_odBoxOk 3 ⟨21, 22, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od3_7 :
    lm3HiA00_odBoxOk 3 ⟨11, 12, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od3_8 :
    lm3HiA00_odBoxOk 3 ⟨12, 13, 2, 30, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od3_9 :
    lm3HiA00_odBoxOk 3 ⟨13, 14, 2, 30, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od3_10 :
    lm3HiA00_odBoxOk 3 ⟨7, 8, 1, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od3_11 :
    lm3HiA00_odBoxOk 3 ⟨8, 9, 1, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od3_12 :
    lm3HiA00_odBoxOk 3 ⟨9, 10, 1, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od3_13 :
    lm3HiA00_odBoxOk 3 ⟨10, 11, 1, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od3_14 :
    lm3HiA00_odBoxOk 3 ⟨11, 12, 1, 25, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od3_15 :
    lm3HiA00_odBoxOk 3 ⟨12, 14, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od3_16 :
    lm3HiA00_odBoxOk 3 ⟨14, 16, 1, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od3_17 :
    lm3HiA00_odBoxOk 3 ⟨16, 18, 1, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od3_18 :
    lm3HiA00_odBoxOk 3 ⟨18, 20, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od3_19 :
    lm3HiA00_odBoxOk 3 ⟨20, 22, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od3_20 :
    lm3HiA00_odBoxOk 3 ⟨22, 26, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od3_21 :
    lm3HiA00_odBoxOk 3 ⟨26, 30, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od3_22 :
    lm3HiA00_odBoxOk 3 ⟨30, 34, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od3_23 :
    lm3HiA00_odBoxOk 3 ⟨34, 36, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiA00_od3_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA00_pPos lm3HiA00_pNeg
      lm3HiA00_pPosCol lm3HiA00_pNegCol 1012 1018 1800 1925 2000 3
      36 1 4 1 lm3HiA00_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od3_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiA00_od4_0 :
    lm3HiA00_odBoxOk 4 ⟨20, 21, 4, 31, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od4_1 :
    lm3HiA00_odBoxOk 4 ⟨21, 23, 4, 31, 5, 4, true⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od4_2 :
    lm3HiA00_odBoxOk 4 ⟨23, 25, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od4_3 :
    lm3HiA00_odBoxOk 4 ⟨25, 27, 4, 30, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od4_4 :
    lm3HiA00_odBoxOk 4 ⟨27, 29, 4, 30, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od4_5 :
    lm3HiA00_odBoxOk 4 ⟨29, 31, 4, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od4_6 :
    lm3HiA00_odBoxOk 4 ⟨31, 35, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od4_7 :
    lm3HiA00_odBoxOk 4 ⟨35, 39, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od4_8 :
    lm3HiA00_odBoxOk 4 ⟨39, 43, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od4_9 :
    lm3HiA00_odBoxOk 4 ⟨43, 47, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od4_10 :
    lm3HiA00_odBoxOk 4 ⟨47, 51, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od4_11 :
    lm3HiA00_odBoxOk 4 ⟨51, 59, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od4_12 :
    lm3HiA00_odBoxOk 4 ⟨59, 67, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od4_13 :
    lm3HiA00_odBoxOk 4 ⟨67, 75, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od4_14 :
    lm3HiA00_odBoxOk 4 ⟨75, 83, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od4_15 :
    lm3HiA00_odBoxOk 4 ⟨83, 91, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od4_16 :
    lm3HiA00_odBoxOk 4 ⟨91, 99, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od4_17 :
    lm3HiA00_odBoxOk 4 ⟨99, 115, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od4_18 :
    lm3HiA00_odBoxOk 4 ⟨115, 131, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od4_19 :
    lm3HiA00_odBoxOk 4 ⟨131, 144, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiA00_od4_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA00_pPos lm3HiA00_pNeg
      lm3HiA00_pPosCol lm3HiA00_pNegCol 1012 1018 1800 1925 2000 4
      36 1 5 1 lm3HiA00_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od4_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiA00_od5_0 :
    lm3HiA00_odBoxOk 5 ⟨24, 25, 4, 30, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od5_1 :
    lm3HiA00_odBoxOk 5 ⟨25, 26, 4, 30, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od5_2 :
    lm3HiA00_odBoxOk 5 ⟨26, 27, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od5_3 :
    lm3HiA00_odBoxOk 5 ⟨27, 28, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od5_4 :
    lm3HiA00_odBoxOk 5 ⟨14, 15, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od5_5 :
    lm3HiA00_odBoxOk 5 ⟨15, 16, 2, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od5_6 :
    lm3HiA00_odBoxOk 5 ⟨16, 17, 2, 28, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od5_7 :
    lm3HiA00_odBoxOk 5 ⟨17, 19, 2, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od5_8 :
    lm3HiA00_odBoxOk 5 ⟨19, 21, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od5_9 :
    lm3HiA00_odBoxOk 5 ⟨21, 23, 2, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od5_10 :
    lm3HiA00_odBoxOk 5 ⟨23, 25, 2, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od5_11 :
    lm3HiA00_odBoxOk 5 ⟨25, 29, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od5_12 :
    lm3HiA00_odBoxOk 5 ⟨29, 33, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od5_13 :
    lm3HiA00_odBoxOk 5 ⟨33, 37, 2, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od5_14 :
    lm3HiA00_odBoxOk 5 ⟨37, 41, 2, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od5_15 :
    lm3HiA00_odBoxOk 5 ⟨41, 45, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od5_16 :
    lm3HiA00_odBoxOk 5 ⟨45, 53, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od5_17 :
    lm3HiA00_odBoxOk 5 ⟨53, 61, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od5_18 :
    lm3HiA00_odBoxOk 5 ⟨61, 69, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od5_19 :
    lm3HiA00_odBoxOk 5 ⟨69, 72, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiA00_od5_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA00_pPos lm3HiA00_pNeg
      lm3HiA00_pPosCol lm3HiA00_pNegCol 1012 1018 1800 1925 2000 5
      36 1 6 1 lm3HiA00_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od5_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiA00_od6_0 :
    lm3HiA00_odBoxOk 6 ⟨14, 15, 2, 29, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od6_1 :
    lm3HiA00_odBoxOk 6 ⟨15, 16, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od6_2 :
    lm3HiA00_odBoxOk 6 ⟨16, 17, 2, 28, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od6_3 :
    lm3HiA00_odBoxOk 6 ⟨17, 18, 2, 28, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od6_4 :
    lm3HiA00_odBoxOk 6 ⟨9, 10, 1, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od6_5 :
    lm3HiA00_odBoxOk 6 ⟨10, 11, 1, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od6_6 :
    lm3HiA00_odBoxOk 6 ⟨11, 12, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od6_7 :
    lm3HiA00_odBoxOk 6 ⟨12, 13, 1, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od6_8 :
    lm3HiA00_odBoxOk 6 ⟨13, 14, 1, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od6_9 :
    lm3HiA00_odBoxOk 6 ⟨14, 16, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od6_10 :
    lm3HiA00_odBoxOk 6 ⟨16, 18, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od6_11 :
    lm3HiA00_odBoxOk 6 ⟨18, 20, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od6_12 :
    lm3HiA00_odBoxOk 6 ⟨20, 22, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od6_13 :
    lm3HiA00_odBoxOk 6 ⟨22, 24, 1, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od6_14 :
    lm3HiA00_odBoxOk 6 ⟨24, 28, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od6_15 :
    lm3HiA00_odBoxOk 6 ⟨28, 32, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od6_16 :
    lm3HiA00_odBoxOk 6 ⟨32, 36, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiA00_od6_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA00_pPos lm3HiA00_pNeg
      lm3HiA00_pPosCol lm3HiA00_pNegCol 1012 1018 1800 1925 2000 6
      36 1 7 1 lm3HiA00_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od6_16 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
