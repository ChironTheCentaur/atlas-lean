/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB03bbaCore

/-!
# Mixed Odd Continuum Chunk 2 for `[0.5120, 0.5132] x [1.190625, 1.200000]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [14..24]` for `lm6HiB03bba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiB03bba_od14_0 :
    lm6HiB03bba_odBoxOk 14 ⟨30, 31, 2, 25, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od14_1 :
    lm6HiB03bba_odBoxOk 14 ⟨62, 63, 4, 25, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od14_2 :
    lm6HiB03bba_odBoxOk 14 ⟨63, 65, 4, 25, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od14_3 :
    lm6HiB03bba_odBoxOk 14 ⟨65, 67, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od14_4 :
    lm6HiB03bba_odBoxOk 14 ⟨67, 71, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od14_5 :
    lm6HiB03bba_odBoxOk 14 ⟨71, 75, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od14_6 :
    lm6HiB03bba_odBoxOk 14 ⟨75, 79, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od14_7 :
    lm6HiB03bba_odBoxOk 14 ⟨79, 87, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od14_8 :
    lm6HiB03bba_odBoxOk 14 ⟨87, 95, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od14_9 :
    lm6HiB03bba_odBoxOk 14 ⟨95, 103, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od14_10 :
    lm6HiB03bba_odBoxOk 14 ⟨103, 111, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od14_11 :
    lm6HiB03bba_odBoxOk 14 ⟨111, 127, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od14_12 :
    lm6HiB03bba_odBoxOk 14 ⟨127, 143, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od14_13 :
    lm6HiB03bba_odBoxOk 14 ⟨143, 159, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od14_14 :
    lm6HiB03bba_odBoxOk 14 ⟨159, 160, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB03bba_od14_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB03bba_pPos lm6HiB03bba_pNeg
      lm6HiB03bba_pPosCol lm6HiB03bba_pNegCol 4096 4106 9525 9600 8000 14
      40 1 15 1 lm6HiB03bba_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od14_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB03bba_od15_0 :
    lm6HiB03bba_odBoxOk 15 ⟨32, 33, 2, 24, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od15_1 :
    lm6HiB03bba_odBoxOk 15 ⟨66, 67, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od15_2 :
    lm6HiB03bba_odBoxOk 15 ⟨67, 68, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od15_3 :
    lm6HiB03bba_odBoxOk 15 ⟨34, 35, 2, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od15_4 :
    lm6HiB03bba_odBoxOk 15 ⟨35, 36, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od15_5 :
    lm6HiB03bba_odBoxOk 15 ⟨36, 37, 2, 22, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od15_6 :
    lm6HiB03bba_odBoxOk 15 ⟨37, 39, 2, 22, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od15_7 :
    lm6HiB03bba_odBoxOk 15 ⟨39, 41, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od15_8 :
    lm6HiB03bba_odBoxOk 15 ⟨41, 43, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od15_9 :
    lm6HiB03bba_odBoxOk 15 ⟨43, 47, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od15_10 :
    lm6HiB03bba_odBoxOk 15 ⟨47, 51, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od15_11 :
    lm6HiB03bba_odBoxOk 15 ⟨51, 55, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od15_12 :
    lm6HiB03bba_odBoxOk 15 ⟨55, 59, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od15_13 :
    lm6HiB03bba_odBoxOk 15 ⟨59, 67, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od15_14 :
    lm6HiB03bba_odBoxOk 15 ⟨67, 75, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od15_15 :
    lm6HiB03bba_odBoxOk 15 ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB03bba_od15_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB03bba_pPos lm6HiB03bba_pNeg
      lm6HiB03bba_pPosCol lm6HiB03bba_pNegCol 4096 4106 9525 9600 8000 15
      40 1 16 1 lm6HiB03bba_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od15_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB03bba_od16_0 :
    lm6HiB03bba_odBoxOk 16 ⟨34, 35, 2, 23, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od16_1 :
    lm6HiB03bba_odBoxOk 16 ⟨70, 71, 4, 23, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od16_2 :
    lm6HiB03bba_odBoxOk 16 ⟨71, 73, 4, 23, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od16_3 :
    lm6HiB03bba_odBoxOk 16 ⟨73, 75, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od16_4 :
    lm6HiB03bba_odBoxOk 16 ⟨75, 79, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od16_5 :
    lm6HiB03bba_odBoxOk 16 ⟨79, 83, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od16_6 :
    lm6HiB03bba_odBoxOk 16 ⟨83, 87, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od16_7 :
    lm6HiB03bba_odBoxOk 16 ⟨87, 95, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od16_8 :
    lm6HiB03bba_odBoxOk 16 ⟨95, 103, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od16_9 :
    lm6HiB03bba_odBoxOk 16 ⟨103, 111, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od16_10 :
    lm6HiB03bba_odBoxOk 16 ⟨111, 119, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od16_11 :
    lm6HiB03bba_odBoxOk 16 ⟨119, 135, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od16_12 :
    lm6HiB03bba_odBoxOk 16 ⟨135, 151, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od16_13 :
    lm6HiB03bba_odBoxOk 16 ⟨151, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB03bba_od16_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB03bba_pPos lm6HiB03bba_pNeg
      lm6HiB03bba_pPosCol lm6HiB03bba_pNegCol 4096 4106 9525 9600 8000 16
      40 1 17 1 lm6HiB03bba_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od16_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB03bba_od17_0 :
    lm6HiB03bba_odBoxOk 17 ⟨36, 37, 2, 22, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od17_1 :
    lm6HiB03bba_odBoxOk 17 ⟨74, 75, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od17_2 :
    lm6HiB03bba_odBoxOk 17 ⟨75, 76, 4, 22, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od17_3 :
    lm6HiB03bba_odBoxOk 17 ⟨38, 39, 2, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od17_4 :
    lm6HiB03bba_odBoxOk 17 ⟨39, 40, 2, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od17_5 :
    lm6HiB03bba_odBoxOk 17 ⟨40, 41, 2, 20, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od17_6 :
    lm6HiB03bba_odBoxOk 17 ⟨41, 43, 2, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od17_7 :
    lm6HiB03bba_odBoxOk 17 ⟨43, 45, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od17_8 :
    lm6HiB03bba_odBoxOk 17 ⟨45, 47, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od17_9 :
    lm6HiB03bba_odBoxOk 17 ⟨47, 51, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od17_10 :
    lm6HiB03bba_odBoxOk 17 ⟨51, 55, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od17_11 :
    lm6HiB03bba_odBoxOk 17 ⟨55, 59, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od17_12 :
    lm6HiB03bba_odBoxOk 17 ⟨59, 63, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od17_13 :
    lm6HiB03bba_odBoxOk 17 ⟨63, 71, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od17_14 :
    lm6HiB03bba_odBoxOk 17 ⟨71, 79, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od17_15 :
    lm6HiB03bba_odBoxOk 17 ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB03bba_od17_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB03bba_pPos lm6HiB03bba_pNeg
      lm6HiB03bba_pPosCol lm6HiB03bba_pNegCol 4096 4106 9525 9600 8000 17
      40 1 18 1 lm6HiB03bba_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od17_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB03bba_od18_0 :
    lm6HiB03bba_odBoxOk 18 ⟨38, 39, 2, 21, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od18_1 :
    lm6HiB03bba_odBoxOk 18 ⟨78, 79, 4, 21, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od18_2 :
    lm6HiB03bba_odBoxOk 18 ⟨79, 81, 4, 21, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od18_3 :
    lm6HiB03bba_odBoxOk 18 ⟨81, 83, 4, 20, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od18_4 :
    lm6HiB03bba_odBoxOk 18 ⟨83, 87, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od18_5 :
    lm6HiB03bba_odBoxOk 18 ⟨87, 91, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od18_6 :
    lm6HiB03bba_odBoxOk 18 ⟨91, 95, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od18_7 :
    lm6HiB03bba_odBoxOk 18 ⟨95, 103, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od18_8 :
    lm6HiB03bba_odBoxOk 18 ⟨103, 111, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od18_9 :
    lm6HiB03bba_odBoxOk 18 ⟨111, 119, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od18_10 :
    lm6HiB03bba_odBoxOk 18 ⟨119, 127, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od18_11 :
    lm6HiB03bba_odBoxOk 18 ⟨127, 143, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od18_12 :
    lm6HiB03bba_odBoxOk 18 ⟨143, 159, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od18_13 :
    lm6HiB03bba_odBoxOk 18 ⟨159, 160, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB03bba_od18_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB03bba_pPos lm6HiB03bba_pNeg
      lm6HiB03bba_pPosCol lm6HiB03bba_pNegCol 4096 4106 9525 9600 8000 18
      40 1 19 1 lm6HiB03bba_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od18_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB03bba_od19_0 :
    lm6HiB03bba_odBoxOk 19 ⟨40, 41, 2, 20, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od19_1 :
    lm6HiB03bba_odBoxOk 19 ⟨82, 83, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od19_2 :
    lm6HiB03bba_odBoxOk 19 ⟨83, 84, 4, 20, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od19_3 :
    lm6HiB03bba_odBoxOk 19 ⟨42, 43, 2, 19, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od19_4 :
    lm6HiB03bba_odBoxOk 19 ⟨43, 44, 2, 19, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od19_5 :
    lm6HiB03bba_odBoxOk 19 ⟨44, 45, 2, 18, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od19_6 :
    lm6HiB03bba_odBoxOk 19 ⟨45, 47, 2, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od19_7 :
    lm6HiB03bba_odBoxOk 19 ⟨47, 49, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od19_8 :
    lm6HiB03bba_odBoxOk 19 ⟨49, 51, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od19_9 :
    lm6HiB03bba_odBoxOk 19 ⟨51, 55, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od19_10 :
    lm6HiB03bba_odBoxOk 19 ⟨55, 59, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od19_11 :
    lm6HiB03bba_odBoxOk 19 ⟨59, 63, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od19_12 :
    lm6HiB03bba_odBoxOk 19 ⟨63, 67, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od19_13 :
    lm6HiB03bba_odBoxOk 19 ⟨67, 75, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od19_14 :
    lm6HiB03bba_odBoxOk 19 ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB03bba_od19_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB03bba_pPos lm6HiB03bba_pNeg
      lm6HiB03bba_pPosCol lm6HiB03bba_pNegCol 4096 4106 9525 9600 8000 19
      40 1 20 1 lm6HiB03bba_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od19_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB03bba_od20_0 :
    lm6HiB03bba_odBoxOk 20 ⟨42, 43, 2, 19, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od20_1 :
    lm6HiB03bba_odBoxOk 20 ⟨86, 87, 4, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od20_2 :
    lm6HiB03bba_odBoxOk 20 ⟨87, 89, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od20_3 :
    lm6HiB03bba_odBoxOk 20 ⟨89, 91, 4, 18, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od20_4 :
    lm6HiB03bba_odBoxOk 20 ⟨91, 95, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od20_5 :
    lm6HiB03bba_odBoxOk 20 ⟨95, 99, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od20_6 :
    lm6HiB03bba_odBoxOk 20 ⟨99, 103, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od20_7 :
    lm6HiB03bba_odBoxOk 20 ⟨103, 111, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od20_8 :
    lm6HiB03bba_odBoxOk 20 ⟨111, 119, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od20_9 :
    lm6HiB03bba_odBoxOk 20 ⟨119, 127, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od20_10 :
    lm6HiB03bba_odBoxOk 20 ⟨127, 135, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od20_11 :
    lm6HiB03bba_odBoxOk 20 ⟨135, 151, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od20_12 :
    lm6HiB03bba_odBoxOk 20 ⟨151, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB03bba_od20_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB03bba_pPos lm6HiB03bba_pNeg
      lm6HiB03bba_pPosCol lm6HiB03bba_pNegCol 4096 4106 9525 9600 8000 20
      40 1 21 1 lm6HiB03bba_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od20_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB03bba_od21_0 :
    lm6HiB03bba_odBoxOk 21 ⟨44, 45, 2, 18, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od21_1 :
    lm6HiB03bba_odBoxOk 21 ⟨90, 91, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od21_2 :
    lm6HiB03bba_odBoxOk 21 ⟨91, 93, 4, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od21_3 :
    lm6HiB03bba_odBoxOk 21 ⟨93, 95, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od21_4 :
    lm6HiB03bba_odBoxOk 21 ⟨95, 97, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od21_5 :
    lm6HiB03bba_odBoxOk 21 ⟨97, 101, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od21_6 :
    lm6HiB03bba_odBoxOk 21 ⟨101, 105, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od21_7 :
    lm6HiB03bba_odBoxOk 21 ⟨105, 109, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od21_8 :
    lm6HiB03bba_odBoxOk 21 ⟨109, 117, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od21_9 :
    lm6HiB03bba_odBoxOk 21 ⟨117, 125, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od21_10 :
    lm6HiB03bba_odBoxOk 21 ⟨125, 133, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od21_11 :
    lm6HiB03bba_odBoxOk 21 ⟨133, 141, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od21_12 :
    lm6HiB03bba_odBoxOk 21 ⟨141, 157, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od21_13 :
    lm6HiB03bba_odBoxOk 21 ⟨157, 160, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB03bba_od21_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB03bba_pPos lm6HiB03bba_pNeg
      lm6HiB03bba_pPosCol lm6HiB03bba_pNegCol 4096 4106 9525 9600 8000 21
      40 1 22 1 lm6HiB03bba_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od21_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB03bba_od22_0 :
    lm6HiB03bba_odBoxOk 22 ⟨46, 47, 2, 17, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od22_1 :
    lm6HiB03bba_odBoxOk 22 ⟨47, 48, 2, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od22_2 :
    lm6HiB03bba_odBoxOk 22 ⟨48, 49, 2, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od22_3 :
    lm6HiB03bba_odBoxOk 22 ⟨49, 51, 2, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od22_4 :
    lm6HiB03bba_odBoxOk 22 ⟨51, 53, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od22_5 :
    lm6HiB03bba_odBoxOk 22 ⟨53, 55, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od22_6 :
    lm6HiB03bba_odBoxOk 22 ⟨55, 59, 2, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od22_7 :
    lm6HiB03bba_odBoxOk 22 ⟨59, 63, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od22_8 :
    lm6HiB03bba_odBoxOk 22 ⟨63, 67, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od22_9 :
    lm6HiB03bba_odBoxOk 22 ⟨67, 75, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od22_10 :
    lm6HiB03bba_odBoxOk 22 ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB03bba_od22_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB03bba_pPos lm6HiB03bba_pNeg
      lm6HiB03bba_pPosCol lm6HiB03bba_pNegCol 4096 4106 9525 9600 8000 22
      40 1 23 1 lm6HiB03bba_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od22_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB03bba_od23_0 :
    lm6HiB03bba_odBoxOk 23 ⟨48, 49, 2, 16, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od23_1 :
    lm6HiB03bba_odBoxOk 23 ⟨98, 99, 4, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od23_2 :
    lm6HiB03bba_odBoxOk 23 ⟨99, 101, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od23_3 :
    lm6HiB03bba_odBoxOk 23 ⟨101, 103, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od23_4 :
    lm6HiB03bba_odBoxOk 23 ⟨103, 105, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od23_5 :
    lm6HiB03bba_odBoxOk 23 ⟨105, 109, 4, 14, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od23_6 :
    lm6HiB03bba_odBoxOk 23 ⟨109, 113, 4, 13, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od23_7 :
    lm6HiB03bba_odBoxOk 23 ⟨113, 117, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od23_8 :
    lm6HiB03bba_odBoxOk 23 ⟨117, 125, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od23_9 :
    lm6HiB03bba_odBoxOk 23 ⟨125, 133, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od23_10 :
    lm6HiB03bba_odBoxOk 23 ⟨133, 141, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od23_11 :
    lm6HiB03bba_odBoxOk 23 ⟨141, 157, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od23_12 :
    lm6HiB03bba_odBoxOk 23 ⟨157, 160, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB03bba_od23_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB03bba_pPos lm6HiB03bba_pNeg
      lm6HiB03bba_pPosCol lm6HiB03bba_pNegCol 4096 4106 9525 9600 8000 23
      40 1 24 1 lm6HiB03bba_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od23_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od23_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB03bba_od24_0 :
    lm6HiB03bba_odBoxOk 24 ⟨50, 51, 2, 15, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od24_1 :
    lm6HiB03bba_odBoxOk 24 ⟨51, 52, 2, 15, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od24_2 :
    lm6HiB03bba_odBoxOk 24 ⟨52, 53, 2, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od24_3 :
    lm6HiB03bba_odBoxOk 24 ⟨53, 55, 2, 14, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od24_4 :
    lm6HiB03bba_odBoxOk 24 ⟨55, 57, 2, 13, 9, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od24_5 :
    lm6HiB03bba_odBoxOk 24 ⟨57, 59, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od24_6 :
    lm6HiB03bba_odBoxOk 24 ⟨59, 63, 2, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od24_7 :
    lm6HiB03bba_odBoxOk 24 ⟨63, 67, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od24_8 :
    lm6HiB03bba_odBoxOk 24 ⟨67, 71, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od24_9 :
    lm6HiB03bba_odBoxOk 24 ⟨71, 79, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB03bba_od24_10 :
    lm6HiB03bba_odBoxOk 24 ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB03bba_od24_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB03bba_pPos lm6HiB03bba_pNeg
      lm6HiB03bba_pPosCol lm6HiB03bba_pNegCol 4096 4106 9525 9600 8000 24
      40 1 25 1 lm6HiB03bba_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB03bba_od24_10 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
