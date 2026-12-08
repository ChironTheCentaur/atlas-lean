/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi02Core

/-!
# Mixed Odd Continuum Chunk 2 for `[0.5000, 0.5030] x [1.0000, 1.0450]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [13..21]` for `lm1Hi02` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi02_od13_0 :
    lm1Hi02_odBoxOk 13 ⟨56, 57, 4, 26, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od13_1 :
    lm1Hi02_odBoxOk 13 ⟨57, 59, 4, 26, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od13_2 :
    lm1Hi02_odBoxOk 13 ⟨59, 60, 4, 26, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od13_3 :
    lm1Hi02_odBoxOk 13 ⟨30, 31, 2, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od13_4 :
    lm1Hi02_odBoxOk 13 ⟨31, 32, 2, 25, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od13_5 :
    lm1Hi02_odBoxOk 13 ⟨32, 33, 2, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od13_6 :
    lm1Hi02_odBoxOk 13 ⟨33, 35, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od13_7 :
    lm1Hi02_odBoxOk 13 ⟨35, 37, 2, 23, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od13_8 :
    lm1Hi02_odBoxOk 13 ⟨37, 39, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od13_9 :
    lm1Hi02_odBoxOk 13 ⟨39, 43, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od13_10 :
    lm1Hi02_odBoxOk 13 ⟨43, 47, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od13_11 :
    lm1Hi02_odBoxOk 13 ⟨47, 51, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od13_12 :
    lm1Hi02_odBoxOk 13 ⟨51, 55, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od13_13 :
    lm1Hi02_odBoxOk 13 ⟨55, 63, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od13_14 :
    lm1Hi02_odBoxOk 13 ⟨63, 71, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od13_15 :
    lm1Hi02_odBoxOk 13 ⟨71, 79, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od13_16 :
    lm1Hi02_odBoxOk 13 ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi02_od13_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi02_pPos lm1Hi02_pNeg
      lm1Hi02_pPosCol lm1Hi02_pNegCol 500 503 1000 1045 1000 13
      40 1 14 1 lm1Hi02_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od13_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi02_od14_0 :
    lm1Hi02_odBoxOk 14 ⟨30, 31, 2, 25, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od14_1 :
    lm1Hi02_odBoxOk 14 ⟨31, 32, 2, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od14_2 :
    lm1Hi02_odBoxOk 14 ⟨32, 33, 2, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od14_3 :
    lm1Hi02_odBoxOk 14 ⟨33, 35, 2, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od14_4 :
    lm1Hi02_odBoxOk 14 ⟨35, 37, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od14_5 :
    lm1Hi02_odBoxOk 14 ⟨37, 39, 2, 22, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od14_6 :
    lm1Hi02_odBoxOk 14 ⟨39, 41, 2, 21, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od14_7 :
    lm1Hi02_odBoxOk 14 ⟨41, 45, 2, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od14_8 :
    lm1Hi02_odBoxOk 14 ⟨45, 49, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od14_9 :
    lm1Hi02_odBoxOk 14 ⟨49, 53, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od14_10 :
    lm1Hi02_odBoxOk 14 ⟨53, 57, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od14_11 :
    lm1Hi02_odBoxOk 14 ⟨57, 61, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od14_12 :
    lm1Hi02_odBoxOk 14 ⟨61, 69, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od14_13 :
    lm1Hi02_odBoxOk 14 ⟨69, 77, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od14_14 :
    lm1Hi02_odBoxOk 14 ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi02_od14_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi02_pPos lm1Hi02_pNeg
      lm1Hi02_pPosCol lm1Hi02_pNegCol 500 503 1000 1045 1000 14
      40 1 15 1 lm1Hi02_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od14_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi02_od15_0 :
    lm1Hi02_odBoxOk 15 ⟨32, 33, 2, 24, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od15_1 :
    lm1Hi02_odBoxOk 15 ⟨66, 67, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od15_2 :
    lm1Hi02_odBoxOk 15 ⟨67, 69, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od15_3 :
    lm1Hi02_odBoxOk 15 ⟨69, 71, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od15_4 :
    lm1Hi02_odBoxOk 15 ⟨71, 73, 4, 23, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od15_5 :
    lm1Hi02_odBoxOk 15 ⟨73, 77, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od15_6 :
    lm1Hi02_odBoxOk 15 ⟨77, 81, 4, 21, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od15_7 :
    lm1Hi02_odBoxOk 15 ⟨81, 85, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od15_8 :
    lm1Hi02_odBoxOk 15 ⟨85, 93, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od15_9 :
    lm1Hi02_odBoxOk 15 ⟨93, 101, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od15_10 :
    lm1Hi02_odBoxOk 15 ⟨101, 109, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od15_11 :
    lm1Hi02_odBoxOk 15 ⟨109, 117, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od15_12 :
    lm1Hi02_odBoxOk 15 ⟨117, 133, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od15_13 :
    lm1Hi02_odBoxOk 15 ⟨133, 149, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od15_14 :
    lm1Hi02_odBoxOk 15 ⟨149, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi02_od15_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi02_pPos lm1Hi02_pNeg
      lm1Hi02_pPosCol lm1Hi02_pNegCol 500 503 1000 1045 1000 15
      40 1 16 1 lm1Hi02_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od15_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi02_od16_0 :
    lm1Hi02_odBoxOk 16 ⟨34, 35, 2, 23, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od16_1 :
    lm1Hi02_odBoxOk 16 ⟨35, 36, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od16_2 :
    lm1Hi02_odBoxOk 16 ⟨36, 37, 2, 22, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od16_3 :
    lm1Hi02_odBoxOk 16 ⟨37, 39, 2, 22, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od16_4 :
    lm1Hi02_odBoxOk 16 ⟨39, 41, 2, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od16_5 :
    lm1Hi02_odBoxOk 16 ⟨41, 43, 2, 20, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od16_6 :
    lm1Hi02_odBoxOk 16 ⟨43, 45, 2, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od16_7 :
    lm1Hi02_odBoxOk 16 ⟨45, 49, 2, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od16_8 :
    lm1Hi02_odBoxOk 16 ⟨49, 53, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od16_9 :
    lm1Hi02_odBoxOk 16 ⟨53, 57, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od16_10 :
    lm1Hi02_odBoxOk 16 ⟨57, 61, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od16_11 :
    lm1Hi02_odBoxOk 16 ⟨61, 69, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od16_12 :
    lm1Hi02_odBoxOk 16 ⟨69, 77, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od16_13 :
    lm1Hi02_odBoxOk 16 ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi02_od16_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi02_pPos lm1Hi02_pNeg
      lm1Hi02_pPosCol lm1Hi02_pNegCol 500 503 1000 1045 1000 16
      40 1 17 1 lm1Hi02_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od16_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi02_od17_0 :
    lm1Hi02_odBoxOk 17 ⟨36, 37, 2, 22, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od17_1 :
    lm1Hi02_odBoxOk 17 ⟨74, 75, 4, 22, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od17_2 :
    lm1Hi02_odBoxOk 17 ⟨75, 77, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od17_3 :
    lm1Hi02_odBoxOk 17 ⟨77, 79, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od17_4 :
    lm1Hi02_odBoxOk 17 ⟨79, 81, 4, 21, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od17_5 :
    lm1Hi02_odBoxOk 17 ⟨81, 85, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od17_6 :
    lm1Hi02_odBoxOk 17 ⟨85, 89, 4, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od17_7 :
    lm1Hi02_odBoxOk 17 ⟨89, 97, 4, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od17_8 :
    lm1Hi02_odBoxOk 17 ⟨97, 105, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od17_9 :
    lm1Hi02_odBoxOk 17 ⟨105, 113, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od17_10 :
    lm1Hi02_odBoxOk 17 ⟨113, 121, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od17_11 :
    lm1Hi02_odBoxOk 17 ⟨121, 137, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od17_12 :
    lm1Hi02_odBoxOk 17 ⟨137, 153, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od17_13 :
    lm1Hi02_odBoxOk 17 ⟨153, 160, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi02_od17_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi02_pPos lm1Hi02_pNeg
      lm1Hi02_pPosCol lm1Hi02_pNegCol 500 503 1000 1045 1000 17
      40 1 18 1 lm1Hi02_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od17_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi02_od18_0 :
    lm1Hi02_odBoxOk 18 ⟨38, 39, 2, 21, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od18_1 :
    lm1Hi02_odBoxOk 18 ⟨39, 40, 2, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od18_2 :
    lm1Hi02_odBoxOk 18 ⟨40, 41, 2, 20, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od18_3 :
    lm1Hi02_odBoxOk 18 ⟨41, 43, 2, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od18_4 :
    lm1Hi02_odBoxOk 18 ⟨43, 45, 2, 19, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od18_5 :
    lm1Hi02_odBoxOk 18 ⟨45, 47, 2, 18, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od18_6 :
    lm1Hi02_odBoxOk 18 ⟨47, 49, 2, 17, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od18_7 :
    lm1Hi02_odBoxOk 18 ⟨49, 53, 2, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od18_8 :
    lm1Hi02_odBoxOk 18 ⟨53, 57, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od18_9 :
    lm1Hi02_odBoxOk 18 ⟨57, 61, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od18_10 :
    lm1Hi02_odBoxOk 18 ⟨61, 65, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od18_11 :
    lm1Hi02_odBoxOk 18 ⟨65, 73, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od18_12 :
    lm1Hi02_odBoxOk 18 ⟨73, 80, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi02_od18_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi02_pPos lm1Hi02_pNeg
      lm1Hi02_pPosCol lm1Hi02_pNegCol 500 503 1000 1045 1000 18
      40 1 19 1 lm1Hi02_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od18_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi02_od19_0 :
    lm1Hi02_odBoxOk 19 ⟨40, 41, 2, 20, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od19_1 :
    lm1Hi02_odBoxOk 19 ⟨82, 83, 4, 20, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od19_2 :
    lm1Hi02_odBoxOk 19 ⟨83, 85, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od19_3 :
    lm1Hi02_odBoxOk 19 ⟨85, 87, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od19_4 :
    lm1Hi02_odBoxOk 19 ⟨87, 91, 4, 19, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od19_5 :
    lm1Hi02_odBoxOk 19 ⟨91, 95, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od19_6 :
    lm1Hi02_odBoxOk 19 ⟨95, 99, 4, 17, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od19_7 :
    lm1Hi02_odBoxOk 19 ⟨99, 107, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od19_8 :
    lm1Hi02_odBoxOk 19 ⟨107, 115, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od19_9 :
    lm1Hi02_odBoxOk 19 ⟨115, 123, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od19_10 :
    lm1Hi02_odBoxOk 19 ⟨123, 139, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od19_11 :
    lm1Hi02_odBoxOk 19 ⟨139, 155, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od19_12 :
    lm1Hi02_odBoxOk 19 ⟨155, 160, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi02_od19_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi02_pPos lm1Hi02_pNeg
      lm1Hi02_pPosCol lm1Hi02_pNegCol 500 503 1000 1045 1000 19
      40 1 20 1 lm1Hi02_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od19_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi02_od20_0 :
    lm1Hi02_odBoxOk 20 ⟨42, 43, 2, 19, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od20_1 :
    lm1Hi02_odBoxOk 20 ⟨43, 44, 2, 19, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od20_2 :
    lm1Hi02_odBoxOk 20 ⟨44, 45, 2, 18, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od20_3 :
    lm1Hi02_odBoxOk 20 ⟨45, 47, 2, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od20_4 :
    lm1Hi02_odBoxOk 20 ⟨47, 49, 2, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od20_5 :
    lm1Hi02_odBoxOk 20 ⟨49, 51, 2, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od20_6 :
    lm1Hi02_odBoxOk 20 ⟨51, 53, 2, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od20_7 :
    lm1Hi02_odBoxOk 20 ⟨53, 57, 2, 14, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od20_8 :
    lm1Hi02_odBoxOk 20 ⟨57, 61, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od20_9 :
    lm1Hi02_odBoxOk 20 ⟨61, 65, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od20_10 :
    lm1Hi02_odBoxOk 20 ⟨65, 69, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od20_11 :
    lm1Hi02_odBoxOk 20 ⟨69, 77, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od20_12 :
    lm1Hi02_odBoxOk 20 ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi02_od20_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi02_pPos lm1Hi02_pNeg
      lm1Hi02_pPosCol lm1Hi02_pNegCol 500 503 1000 1045 1000 20
      40 1 21 1 lm1Hi02_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od20_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi02_od21_0 :
    lm1Hi02_odBoxOk 21 ⟨44, 45, 2, 18, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od21_1 :
    lm1Hi02_odBoxOk 21 ⟨90, 91, 4, 18, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od21_2 :
    lm1Hi02_odBoxOk 21 ⟨91, 93, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od21_3 :
    lm1Hi02_odBoxOk 21 ⟨93, 95, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od21_4 :
    lm1Hi02_odBoxOk 21 ⟨95, 99, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od21_5 :
    lm1Hi02_odBoxOk 21 ⟨99, 103, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od21_6 :
    lm1Hi02_odBoxOk 21 ⟨103, 107, 4, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od21_7 :
    lm1Hi02_odBoxOk 21 ⟨107, 115, 4, 14, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od21_8 :
    lm1Hi02_odBoxOk 21 ⟨115, 123, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od21_9 :
    lm1Hi02_odBoxOk 21 ⟨123, 131, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od21_10 :
    lm1Hi02_odBoxOk 21 ⟨131, 147, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od21_11 :
    lm1Hi02_odBoxOk 21 ⟨147, 160, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi02_od21_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi02_pPos lm1Hi02_pNeg
      lm1Hi02_pPosCol lm1Hi02_pNegCol 500 503 1000 1045 1000 21
      40 1 22 1 lm1Hi02_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od21_11 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
