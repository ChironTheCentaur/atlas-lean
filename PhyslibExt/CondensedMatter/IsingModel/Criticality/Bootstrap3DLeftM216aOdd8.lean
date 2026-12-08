/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM216aCore

/-!
# Mixed Odd Continuum Chunk 8 for `[0.5045, 0.5060] x [1.1650, 1.17125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [13..21]` for `lm216a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm216a_od13_0 :
    lm216a_odBoxOk 13 ⟨28, 29, 2, 26, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm216a_od13_1 :
    lm216a_odBoxOk 13 ⟨29, 30, 2, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od13_2 :
    lm216a_odBoxOk 13 ⟨30, 31, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od13_3 :
    lm216a_odBoxOk 13 ⟨31, 33, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od13_4 :
    lm216a_odBoxOk 13 ⟨33, 35, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od13_5 :
    lm216a_odBoxOk 13 ⟨35, 37, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od13_6 :
    lm216a_odBoxOk 13 ⟨37, 39, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od13_7 :
    lm216a_odBoxOk 13 ⟨39, 41, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od13_8 :
    lm216a_odBoxOk 13 ⟨41, 43, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od13_9 :
    lm216a_odBoxOk 13 ⟨43, 47, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od13_10 :
    lm216a_odBoxOk 13 ⟨47, 51, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od13_11 :
    lm216a_odBoxOk 13 ⟨51, 55, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od13_12 :
    lm216a_odBoxOk 13 ⟨55, 59, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od13_13 :
    lm216a_odBoxOk 13 ⟨59, 63, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od13_14 :
    lm216a_odBoxOk 13 ⟨63, 67, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od13_15 :
    lm216a_odBoxOk 13 ⟨67, 71, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od13_16 :
    lm216a_odBoxOk 13 ⟨71, 79, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od13_17 :
    lm216a_odBoxOk 13 ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm216a_od13_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216a_pPos lm216a_pNeg
      lm216a_pPosCol lm216a_pNegCol 2018 2024 4660 4685 4000 13
      40 1 14 1 lm216a_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od13_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm216a_od14_0 :
    lm216a_odBoxOk 14 ⟨30, 31, 2, 25, 5, 4, true⟩ = true := by
  decide +kernel
private theorem lm216a_od14_1 :
    lm216a_odBoxOk 14 ⟨62, 63, 4, 25, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od14_2 :
    lm216a_odBoxOk 14 ⟨63, 65, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od14_3 :
    lm216a_odBoxOk 14 ⟨65, 67, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od14_4 :
    lm216a_odBoxOk 14 ⟨67, 69, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od14_5 :
    lm216a_odBoxOk 14 ⟨69, 71, 4, 23, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od14_6 :
    lm216a_odBoxOk 14 ⟨71, 73, 4, 23, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od14_7 :
    lm216a_odBoxOk 14 ⟨73, 75, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od14_8 :
    lm216a_odBoxOk 14 ⟨75, 77, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od14_9 :
    lm216a_odBoxOk 14 ⟨77, 81, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od14_10 :
    lm216a_odBoxOk 14 ⟨81, 85, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od14_11 :
    lm216a_odBoxOk 14 ⟨85, 89, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od14_12 :
    lm216a_odBoxOk 14 ⟨89, 93, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od14_13 :
    lm216a_odBoxOk 14 ⟨93, 97, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od14_14 :
    lm216a_odBoxOk 14 ⟨97, 101, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od14_15 :
    lm216a_odBoxOk 14 ⟨101, 105, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od14_16 :
    lm216a_odBoxOk 14 ⟨105, 109, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od14_17 :
    lm216a_odBoxOk 14 ⟨109, 117, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od14_18 :
    lm216a_odBoxOk 14 ⟨117, 125, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od14_19 :
    lm216a_odBoxOk 14 ⟨125, 133, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od14_20 :
    lm216a_odBoxOk 14 ⟨133, 141, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od14_21 :
    lm216a_odBoxOk 14 ⟨141, 149, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od14_22 :
    lm216a_odBoxOk 14 ⟨149, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm216a_od14_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216a_pPos lm216a_pNeg
      lm216a_pPosCol lm216a_pNegCol 2018 2024 4660 4685 4000 14
      40 1 15 1 lm216a_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od14_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm216a_od15_0 :
    lm216a_odBoxOk 15 ⟨32, 33, 2, 24, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm216a_od15_1 :
    lm216a_odBoxOk 15 ⟨33, 34, 2, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od15_2 :
    lm216a_odBoxOk 15 ⟨34, 35, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od15_3 :
    lm216a_odBoxOk 15 ⟨35, 37, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od15_4 :
    lm216a_odBoxOk 15 ⟨37, 39, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od15_5 :
    lm216a_odBoxOk 15 ⟨39, 41, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od15_6 :
    lm216a_odBoxOk 15 ⟨41, 43, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od15_7 :
    lm216a_odBoxOk 15 ⟨43, 47, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od15_8 :
    lm216a_odBoxOk 15 ⟨47, 51, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od15_9 :
    lm216a_odBoxOk 15 ⟨51, 55, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od15_10 :
    lm216a_odBoxOk 15 ⟨55, 59, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od15_11 :
    lm216a_odBoxOk 15 ⟨59, 63, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od15_12 :
    lm216a_odBoxOk 15 ⟨63, 67, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od15_13 :
    lm216a_odBoxOk 15 ⟨67, 71, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od15_14 :
    lm216a_odBoxOk 15 ⟨71, 79, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od15_15 :
    lm216a_odBoxOk 15 ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm216a_od15_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216a_pPos lm216a_pNeg
      lm216a_pPosCol lm216a_pNegCol 2018 2024 4660 4685 4000 15
      40 1 16 1 lm216a_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od15_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm216a_od16_0 :
    lm216a_odBoxOk 16 ⟨34, 35, 2, 23, 7, 0, true⟩ = true := by
  decide +kernel
private theorem lm216a_od16_1 :
    lm216a_odBoxOk 16 ⟨70, 71, 4, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od16_2 :
    lm216a_odBoxOk 16 ⟨71, 73, 4, 23, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od16_3 :
    lm216a_odBoxOk 16 ⟨73, 75, 4, 22, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od16_4 :
    lm216a_odBoxOk 16 ⟨75, 77, 4, 22, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od16_5 :
    lm216a_odBoxOk 16 ⟨77, 79, 4, 21, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od16_6 :
    lm216a_odBoxOk 16 ⟨79, 81, 4, 21, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od16_7 :
    lm216a_odBoxOk 16 ⟨81, 83, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od16_8 :
    lm216a_odBoxOk 16 ⟨83, 87, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od16_9 :
    lm216a_odBoxOk 16 ⟨87, 91, 4, 19, 12, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od16_10 :
    lm216a_odBoxOk 16 ⟨91, 95, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od16_11 :
    lm216a_odBoxOk 16 ⟨95, 99, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od16_12 :
    lm216a_odBoxOk 16 ⟨99, 103, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od16_13 :
    lm216a_odBoxOk 16 ⟨103, 107, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od16_14 :
    lm216a_odBoxOk 16 ⟨107, 111, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od16_15 :
    lm216a_odBoxOk 16 ⟨111, 115, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od16_16 :
    lm216a_odBoxOk 16 ⟨115, 123, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od16_17 :
    lm216a_odBoxOk 16 ⟨123, 131, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od16_18 :
    lm216a_odBoxOk 16 ⟨131, 139, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od16_19 :
    lm216a_odBoxOk 16 ⟨139, 147, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od16_20 :
    lm216a_odBoxOk 16 ⟨294, 307, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od16_21 :
    lm216a_odBoxOk 16 ⟨307, 320, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm216a_od16_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216a_pPos lm216a_pNeg
      lm216a_pPosCol lm216a_pNegCol 2018 2024 4660 4685 4000 16
      40 1 17 1 lm216a_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od16_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm216a_od17_0 :
    lm216a_odBoxOk 17 ⟨36, 37, 2, 22, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm216a_od17_1 :
    lm216a_odBoxOk 17 ⟨37, 38, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od17_2 :
    lm216a_odBoxOk 17 ⟨19, 20, 1, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od17_3 :
    lm216a_odBoxOk 17 ⟨20, 21, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od17_4 :
    lm216a_odBoxOk 17 ⟨21, 22, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od17_5 :
    lm216a_odBoxOk 17 ⟨22, 24, 1, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od17_6 :
    lm216a_odBoxOk 17 ⟨24, 26, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od17_7 :
    lm216a_odBoxOk 17 ⟨26, 28, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od17_8 :
    lm216a_odBoxOk 17 ⟨28, 30, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od17_9 :
    lm216a_odBoxOk 17 ⟨30, 32, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od17_10 :
    lm216a_odBoxOk 17 ⟨32, 34, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od17_11 :
    lm216a_odBoxOk 17 ⟨34, 36, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od17_12 :
    lm216a_odBoxOk 17 ⟨36, 40, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm216a_od17_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216a_pPos lm216a_pNeg
      lm216a_pPosCol lm216a_pNegCol 2018 2024 4660 4685 4000 17
      40 1 18 1 lm216a_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od17_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm216a_od18_0 :
    lm216a_odBoxOk 18 ⟨38, 39, 2, 21, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm216a_od18_1 :
    lm216a_odBoxOk 18 ⟨39, 40, 2, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od18_2 :
    lm216a_odBoxOk 18 ⟨40, 41, 2, 20, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od18_3 :
    lm216a_odBoxOk 18 ⟨41, 42, 2, 20, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od18_4 :
    lm216a_odBoxOk 18 ⟨42, 43, 2, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od18_5 :
    lm216a_odBoxOk 18 ⟨43, 44, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od18_6 :
    lm216a_odBoxOk 18 ⟨22, 23, 1, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od18_7 :
    lm216a_odBoxOk 18 ⟨23, 24, 1, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od18_8 :
    lm216a_odBoxOk 18 ⟨24, 25, 1, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od18_9 :
    lm216a_odBoxOk 18 ⟨25, 26, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od18_10 :
    lm216a_odBoxOk 18 ⟨26, 27, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od18_11 :
    lm216a_odBoxOk 18 ⟨27, 28, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od18_12 :
    lm216a_odBoxOk 18 ⟨28, 29, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od18_13 :
    lm216a_odBoxOk 18 ⟨29, 30, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od18_14 :
    lm216a_odBoxOk 18 ⟨30, 32, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od18_15 :
    lm216a_odBoxOk 18 ⟨32, 34, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od18_16 :
    lm216a_odBoxOk 18 ⟨34, 36, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od18_17 :
    lm216a_odBoxOk 18 ⟨36, 38, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od18_18 :
    lm216a_odBoxOk 18 ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm216a_od18_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216a_pPos lm216a_pNeg
      lm216a_pPosCol lm216a_pNegCol 2018 2024 4660 4685 4000 18
      40 1 19 1 lm216a_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od18_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm216a_od19_0 :
    lm216a_odBoxOk 19 ⟨40, 41, 2, 20, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm216a_od19_1 :
    lm216a_odBoxOk 19 ⟨41, 42, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od19_2 :
    lm216a_odBoxOk 19 ⟨21, 22, 1, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od19_3 :
    lm216a_odBoxOk 19 ⟨22, 23, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od19_4 :
    lm216a_odBoxOk 19 ⟨23, 24, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od19_5 :
    lm216a_odBoxOk 19 ⟨24, 26, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od19_6 :
    lm216a_odBoxOk 19 ⟨26, 28, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od19_7 :
    lm216a_odBoxOk 19 ⟨28, 30, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od19_8 :
    lm216a_odBoxOk 19 ⟨30, 32, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od19_9 :
    lm216a_odBoxOk 19 ⟨32, 34, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od19_10 :
    lm216a_odBoxOk 19 ⟨34, 36, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od19_11 :
    lm216a_odBoxOk 19 ⟨36, 40, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm216a_od19_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216a_pPos lm216a_pNeg
      lm216a_pPosCol lm216a_pNegCol 2018 2024 4660 4685 4000 19
      40 1 20 1 lm216a_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od19_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm216a_od20_0 :
    lm216a_odBoxOk 20 ⟨42, 43, 2, 19, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm216a_od20_1 :
    lm216a_odBoxOk 20 ⟨43, 44, 2, 19, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od20_2 :
    lm216a_odBoxOk 20 ⟨44, 45, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od20_3 :
    lm216a_odBoxOk 20 ⟨45, 47, 2, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od20_4 :
    lm216a_odBoxOk 20 ⟨47, 49, 2, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od20_5 :
    lm216a_odBoxOk 20 ⟨49, 51, 2, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od20_6 :
    lm216a_odBoxOk 20 ⟨51, 53, 2, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm216a_od20_7 :
    lm216a_odBoxOk 20 ⟨53, 55, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od20_8 :
    lm216a_odBoxOk 20 ⟨55, 57, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od20_9 :
    lm216a_odBoxOk 20 ⟨57, 59, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od20_10 :
    lm216a_odBoxOk 20 ⟨59, 61, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od20_11 :
    lm216a_odBoxOk 20 ⟨61, 63, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od20_12 :
    lm216a_odBoxOk 20 ⟨63, 67, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od20_13 :
    lm216a_odBoxOk 20 ⟨67, 71, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od20_14 :
    lm216a_odBoxOk 20 ⟨71, 75, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od20_15 :
    lm216a_odBoxOk 20 ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm216a_od20_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216a_pPos lm216a_pNeg
      lm216a_pPosCol lm216a_pNegCol 2018 2024 4660 4685 4000 20
      40 1 21 1 lm216a_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od20_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm216a_od21_0 :
    lm216a_odBoxOk 21 ⟨44, 45, 2, 18, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm216a_od21_1 :
    lm216a_odBoxOk 21 ⟨45, 46, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od21_2 :
    lm216a_odBoxOk 21 ⟨23, 24, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od21_3 :
    lm216a_odBoxOk 21 ⟨24, 25, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od21_4 :
    lm216a_odBoxOk 21 ⟨25, 27, 1, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od21_5 :
    lm216a_odBoxOk 21 ⟨27, 29, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od21_6 :
    lm216a_odBoxOk 21 ⟨29, 31, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od21_7 :
    lm216a_odBoxOk 21 ⟨31, 33, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od21_8 :
    lm216a_odBoxOk 21 ⟨33, 35, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od21_9 :
    lm216a_odBoxOk 21 ⟨35, 37, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm216a_od21_10 :
    lm216a_odBoxOk 21 ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm216a_od21_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216a_pPos lm216a_pNeg
      lm216a_pPosCol lm216a_pNegCol 2018 2024 4660 4685 4000 21
      40 1 22 1 lm216a_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216a_od21_10 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
