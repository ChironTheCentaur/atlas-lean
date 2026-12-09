/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi01bbbCore

/-!
# Mixed Odd Continuum Chunk 1 for `[0.5000, 0.5030] x [0.99375, 1.0000]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [12..26]` for `lm1Hi01bbb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi01bbb_od12_0 :
    lm1Hi01bbb_odBoxOk 12 ⟨26, 27, 2, 23, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od12_1 :
    lm1Hi01bbb_odBoxOk 12 ⟨27, 28, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od12_2 :
    lm1Hi01bbb_odBoxOk 12 ⟨28, 29, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od12_3 :
    lm1Hi01bbb_odBoxOk 12 ⟨29, 30, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od12_4 :
    lm1Hi01bbb_odBoxOk 12 ⟨15, 16, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od12_5 :
    lm1Hi01bbb_odBoxOk 12 ⟨16, 17, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od12_6 :
    lm1Hi01bbb_odBoxOk 12 ⟨17, 18, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od12_7 :
    lm1Hi01bbb_odBoxOk 12 ⟨18, 19, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od12_8 :
    lm1Hi01bbb_odBoxOk 12 ⟨19, 21, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od12_9 :
    lm1Hi01bbb_odBoxOk 12 ⟨21, 23, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od12_10 :
    lm1Hi01bbb_odBoxOk 12 ⟨23, 25, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od12_11 :
    lm1Hi01bbb_odBoxOk 12 ⟨25, 27, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od12_12 :
    lm1Hi01bbb_odBoxOk 12 ⟨27, 29, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od12_13 :
    lm1Hi01bbb_odBoxOk 12 ⟨29, 33, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od12_14 :
    lm1Hi01bbb_odBoxOk 12 ⟨33, 36, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi01bbb_od12_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01bbb_pPos lm1Hi01bbb_pNeg
      lm1Hi01bbb_pPosCol lm1Hi01bbb_pNegCol 2000 2012 3975 4000 4000 12
      36 1 13 1 lm1Hi01bbb_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od12_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi01bbb_od13_0 :
    lm1Hi01bbb_odBoxOk 13 ⟨56, 57, 4, 22, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od13_1 :
    lm1Hi01bbb_odBoxOk 13 ⟨57, 59, 4, 22, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od13_2 :
    lm1Hi01bbb_odBoxOk 13 ⟨59, 61, 4, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od13_3 :
    lm1Hi01bbb_odBoxOk 13 ⟨61, 63, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od13_4 :
    lm1Hi01bbb_odBoxOk 13 ⟨63, 65, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od13_5 :
    lm1Hi01bbb_odBoxOk 13 ⟨65, 69, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od13_6 :
    lm1Hi01bbb_odBoxOk 13 ⟨69, 73, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od13_7 :
    lm1Hi01bbb_odBoxOk 13 ⟨73, 77, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od13_8 :
    lm1Hi01bbb_odBoxOk 13 ⟨77, 85, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od13_9 :
    lm1Hi01bbb_odBoxOk 13 ⟨85, 93, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od13_10 :
    lm1Hi01bbb_odBoxOk 13 ⟨93, 101, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od13_11 :
    lm1Hi01bbb_odBoxOk 13 ⟨101, 109, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od13_12 :
    lm1Hi01bbb_odBoxOk 13 ⟨109, 125, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od13_13 :
    lm1Hi01bbb_odBoxOk 13 ⟨125, 141, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od13_14 :
    lm1Hi01bbb_odBoxOk 13 ⟨141, 144, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi01bbb_od13_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01bbb_pPos lm1Hi01bbb_pNeg
      lm1Hi01bbb_pPosCol lm1Hi01bbb_pNegCol 2000 2012 3975 4000 4000 13
      36 1 14 1 lm1Hi01bbb_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od13_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi01bbb_od14_0 :
    lm1Hi01bbb_odBoxOk 14 ⟨30, 31, 2, 21, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od14_1 :
    lm1Hi01bbb_odBoxOk 14 ⟨31, 32, 2, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od14_2 :
    lm1Hi01bbb_odBoxOk 14 ⟨32, 33, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od14_3 :
    lm1Hi01bbb_odBoxOk 14 ⟨33, 35, 2, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od14_4 :
    lm1Hi01bbb_odBoxOk 14 ⟨35, 37, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od14_5 :
    lm1Hi01bbb_odBoxOk 14 ⟨37, 39, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od14_6 :
    lm1Hi01bbb_odBoxOk 14 ⟨39, 41, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od14_7 :
    lm1Hi01bbb_odBoxOk 14 ⟨41, 45, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od14_8 :
    lm1Hi01bbb_odBoxOk 14 ⟨45, 49, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od14_9 :
    lm1Hi01bbb_odBoxOk 14 ⟨49, 53, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od14_10 :
    lm1Hi01bbb_odBoxOk 14 ⟨53, 57, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od14_11 :
    lm1Hi01bbb_odBoxOk 14 ⟨57, 65, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od14_12 :
    lm1Hi01bbb_odBoxOk 14 ⟨65, 72, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi01bbb_od14_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01bbb_pPos lm1Hi01bbb_pNeg
      lm1Hi01bbb_pPosCol lm1Hi01bbb_pNegCol 2000 2012 3975 4000 4000 14
      36 1 15 1 lm1Hi01bbb_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od14_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi01bbb_od15_0 :
    lm1Hi01bbb_odBoxOk 15 ⟨32, 33, 2, 20, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od15_1 :
    lm1Hi01bbb_odBoxOk 15 ⟨66, 67, 4, 20, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od15_2 :
    lm1Hi01bbb_odBoxOk 15 ⟨67, 69, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od15_3 :
    lm1Hi01bbb_odBoxOk 15 ⟨69, 71, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od15_4 :
    lm1Hi01bbb_odBoxOk 15 ⟨71, 73, 4, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od15_5 :
    lm1Hi01bbb_odBoxOk 15 ⟨73, 77, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od15_6 :
    lm1Hi01bbb_odBoxOk 15 ⟨77, 81, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od15_7 :
    lm1Hi01bbb_odBoxOk 15 ⟨81, 85, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od15_8 :
    lm1Hi01bbb_odBoxOk 15 ⟨85, 93, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od15_9 :
    lm1Hi01bbb_odBoxOk 15 ⟨93, 101, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od15_10 :
    lm1Hi01bbb_odBoxOk 15 ⟨101, 109, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od15_11 :
    lm1Hi01bbb_odBoxOk 15 ⟨109, 117, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od15_12 :
    lm1Hi01bbb_odBoxOk 15 ⟨117, 133, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od15_13 :
    lm1Hi01bbb_odBoxOk 15 ⟨133, 144, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi01bbb_od15_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01bbb_pPos lm1Hi01bbb_pNeg
      lm1Hi01bbb_pPosCol lm1Hi01bbb_pNegCol 2000 2012 3975 4000 4000 15
      36 1 16 1 lm1Hi01bbb_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od15_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi01bbb_od16_0 :
    lm1Hi01bbb_odBoxOk 16 ⟨34, 35, 2, 19, 8, 3, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od16_1 :
    lm1Hi01bbb_odBoxOk 16 ⟨35, 36, 2, 19, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od16_2 :
    lm1Hi01bbb_odBoxOk 16 ⟨36, 37, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od16_3 :
    lm1Hi01bbb_odBoxOk 16 ⟨37, 39, 2, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od16_4 :
    lm1Hi01bbb_odBoxOk 16 ⟨39, 41, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od16_5 :
    lm1Hi01bbb_odBoxOk 16 ⟨41, 43, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od16_6 :
    lm1Hi01bbb_odBoxOk 16 ⟨43, 45, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od16_7 :
    lm1Hi01bbb_odBoxOk 16 ⟨45, 49, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od16_8 :
    lm1Hi01bbb_odBoxOk 16 ⟨49, 53, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od16_9 :
    lm1Hi01bbb_odBoxOk 16 ⟨53, 57, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od16_10 :
    lm1Hi01bbb_odBoxOk 16 ⟨57, 61, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od16_11 :
    lm1Hi01bbb_odBoxOk 16 ⟨61, 69, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od16_12 :
    lm1Hi01bbb_odBoxOk 16 ⟨69, 72, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi01bbb_od16_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01bbb_pPos lm1Hi01bbb_pNeg
      lm1Hi01bbb_pPosCol lm1Hi01bbb_pNegCol 2000 2012 3975 4000 4000 16
      36 1 17 1 lm1Hi01bbb_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od16_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi01bbb_od17_0 :
    lm1Hi01bbb_odBoxOk 17 ⟨36, 37, 2, 18, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od17_1 :
    lm1Hi01bbb_odBoxOk 17 ⟨74, 75, 4, 18, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od17_2 :
    lm1Hi01bbb_odBoxOk 17 ⟨75, 77, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od17_3 :
    lm1Hi01bbb_odBoxOk 17 ⟨77, 79, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od17_4 :
    lm1Hi01bbb_odBoxOk 17 ⟨79, 81, 4, 17, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od17_5 :
    lm1Hi01bbb_odBoxOk 17 ⟨81, 85, 4, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od17_6 :
    lm1Hi01bbb_odBoxOk 17 ⟨85, 89, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od17_7 :
    lm1Hi01bbb_odBoxOk 17 ⟨89, 97, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od17_8 :
    lm1Hi01bbb_odBoxOk 17 ⟨97, 105, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od17_9 :
    lm1Hi01bbb_odBoxOk 17 ⟨105, 113, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od17_10 :
    lm1Hi01bbb_odBoxOk 17 ⟨113, 121, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od17_11 :
    lm1Hi01bbb_odBoxOk 17 ⟨121, 137, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od17_12 :
    lm1Hi01bbb_odBoxOk 17 ⟨137, 144, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi01bbb_od17_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01bbb_pPos lm1Hi01bbb_pNeg
      lm1Hi01bbb_pPosCol lm1Hi01bbb_pNegCol 2000 2012 3975 4000 4000 17
      36 1 18 1 lm1Hi01bbb_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od17_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi01bbb_od18_0 :
    lm1Hi01bbb_odBoxOk 18 ⟨38, 39, 2, 17, 9, 3, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od18_1 :
    lm1Hi01bbb_odBoxOk 18 ⟨39, 40, 2, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od18_2 :
    lm1Hi01bbb_odBoxOk 18 ⟨40, 41, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od18_3 :
    lm1Hi01bbb_odBoxOk 18 ⟨41, 43, 2, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od18_4 :
    lm1Hi01bbb_odBoxOk 18 ⟨43, 45, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od18_5 :
    lm1Hi01bbb_odBoxOk 18 ⟨45, 47, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od18_6 :
    lm1Hi01bbb_odBoxOk 18 ⟨47, 49, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od18_7 :
    lm1Hi01bbb_odBoxOk 18 ⟨49, 53, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od18_8 :
    lm1Hi01bbb_odBoxOk 18 ⟨53, 57, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od18_9 :
    lm1Hi01bbb_odBoxOk 18 ⟨57, 61, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od18_10 :
    lm1Hi01bbb_odBoxOk 18 ⟨61, 65, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od18_11 :
    lm1Hi01bbb_odBoxOk 18 ⟨65, 72, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi01bbb_od18_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01bbb_pPos lm1Hi01bbb_pNeg
      lm1Hi01bbb_pPosCol lm1Hi01bbb_pNegCol 2000 2012 3975 4000 4000 18
      36 1 19 1 lm1Hi01bbb_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od18_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi01bbb_od19_0 :
    lm1Hi01bbb_odBoxOk 19 ⟨40, 41, 2, 16, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od19_1 :
    lm1Hi01bbb_odBoxOk 19 ⟨82, 83, 4, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od19_2 :
    lm1Hi01bbb_odBoxOk 19 ⟨83, 85, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od19_3 :
    lm1Hi01bbb_odBoxOk 19 ⟨85, 87, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od19_4 :
    lm1Hi01bbb_odBoxOk 19 ⟨87, 91, 4, 15, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od19_5 :
    lm1Hi01bbb_odBoxOk 19 ⟨91, 95, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od19_6 :
    lm1Hi01bbb_odBoxOk 19 ⟨95, 99, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od19_7 :
    lm1Hi01bbb_odBoxOk 19 ⟨99, 107, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od19_8 :
    lm1Hi01bbb_odBoxOk 19 ⟨107, 115, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od19_9 :
    lm1Hi01bbb_odBoxOk 19 ⟨115, 123, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od19_10 :
    lm1Hi01bbb_odBoxOk 19 ⟨123, 139, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od19_11 :
    lm1Hi01bbb_odBoxOk 19 ⟨139, 144, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi01bbb_od19_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01bbb_pPos lm1Hi01bbb_pNeg
      lm1Hi01bbb_pPosCol lm1Hi01bbb_pNegCol 2000 2012 3975 4000 4000 19
      36 1 20 1 lm1Hi01bbb_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od19_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi01bbb_od20_0 :
    lm1Hi01bbb_odBoxOk 20 ⟨42, 43, 2, 15, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od20_1 :
    lm1Hi01bbb_odBoxOk 20 ⟨43, 44, 2, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od20_2 :
    lm1Hi01bbb_odBoxOk 20 ⟨44, 45, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od20_3 :
    lm1Hi01bbb_odBoxOk 20 ⟨45, 47, 2, 14, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od20_4 :
    lm1Hi01bbb_odBoxOk 20 ⟨47, 49, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od20_5 :
    lm1Hi01bbb_odBoxOk 20 ⟨49, 51, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od20_6 :
    lm1Hi01bbb_odBoxOk 20 ⟨51, 55, 2, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od20_7 :
    lm1Hi01bbb_odBoxOk 20 ⟨55, 59, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od20_8 :
    lm1Hi01bbb_odBoxOk 20 ⟨59, 63, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od20_9 :
    lm1Hi01bbb_odBoxOk 20 ⟨63, 67, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od20_10 :
    lm1Hi01bbb_odBoxOk 20 ⟨67, 72, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi01bbb_od20_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01bbb_pPos lm1Hi01bbb_pNeg
      lm1Hi01bbb_pPosCol lm1Hi01bbb_pNegCol 2000 2012 3975 4000 4000 20
      36 1 21 1 lm1Hi01bbb_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od20_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi01bbb_od21_0 :
    lm1Hi01bbb_odBoxOk 21 ⟨44, 45, 2, 14, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od21_1 :
    lm1Hi01bbb_odBoxOk 21 ⟨90, 91, 4, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od21_2 :
    lm1Hi01bbb_odBoxOk 21 ⟨91, 93, 4, 14, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od21_3 :
    lm1Hi01bbb_odBoxOk 21 ⟨93, 95, 4, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od21_4 :
    lm1Hi01bbb_odBoxOk 21 ⟨95, 99, 4, 13, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od21_5 :
    lm1Hi01bbb_odBoxOk 21 ⟨99, 103, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od21_6 :
    lm1Hi01bbb_odBoxOk 21 ⟨103, 107, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od21_7 :
    lm1Hi01bbb_odBoxOk 21 ⟨107, 115, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od21_8 :
    lm1Hi01bbb_odBoxOk 21 ⟨115, 123, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od21_9 :
    lm1Hi01bbb_odBoxOk 21 ⟨123, 131, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od21_10 :
    lm1Hi01bbb_odBoxOk 21 ⟨131, 144, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi01bbb_od21_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01bbb_pPos lm1Hi01bbb_pNeg
      lm1Hi01bbb_pPosCol lm1Hi01bbb_pNegCol 2000 2012 3975 4000 4000 21
      36 1 22 1 lm1Hi01bbb_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od21_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi01bbb_od22_0 :
    lm1Hi01bbb_odBoxOk 22 ⟨46, 47, 2, 13, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od22_1 :
    lm1Hi01bbb_odBoxOk 22 ⟨47, 48, 2, 13, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od22_2 :
    lm1Hi01bbb_odBoxOk 22 ⟨48, 49, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od22_3 :
    lm1Hi01bbb_odBoxOk 22 ⟨49, 51, 2, 12, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od22_4 :
    lm1Hi01bbb_odBoxOk 22 ⟨51, 53, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od22_5 :
    lm1Hi01bbb_odBoxOk 22 ⟨53, 55, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od22_6 :
    lm1Hi01bbb_odBoxOk 22 ⟨55, 59, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od22_7 :
    lm1Hi01bbb_odBoxOk 22 ⟨59, 63, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od22_8 :
    lm1Hi01bbb_odBoxOk 22 ⟨63, 67, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od22_9 :
    lm1Hi01bbb_odBoxOk 22 ⟨67, 72, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi01bbb_od22_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01bbb_pPos lm1Hi01bbb_pNeg
      lm1Hi01bbb_pPosCol lm1Hi01bbb_pNegCol 2000 2012 3975 4000 4000 22
      36 1 23 1 lm1Hi01bbb_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od22_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi01bbb_od23_0 :
    lm1Hi01bbb_odBoxOk 23 ⟨48, 49, 2, 12, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od23_1 :
    lm1Hi01bbb_odBoxOk 23 ⟨49, 50, 2, 12, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od23_2 :
    lm1Hi01bbb_odBoxOk 23 ⟨50, 51, 2, 11, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od23_3 :
    lm1Hi01bbb_odBoxOk 23 ⟨51, 53, 2, 11, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od23_4 :
    lm1Hi01bbb_odBoxOk 23 ⟨53, 55, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od23_5 :
    lm1Hi01bbb_odBoxOk 23 ⟨55, 57, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od23_6 :
    lm1Hi01bbb_odBoxOk 23 ⟨57, 61, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od23_7 :
    lm1Hi01bbb_odBoxOk 23 ⟨61, 65, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od23_8 :
    lm1Hi01bbb_odBoxOk 23 ⟨65, 72, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi01bbb_od23_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01bbb_pPos lm1Hi01bbb_pNeg
      lm1Hi01bbb_pPosCol lm1Hi01bbb_pNegCol 2000 2012 3975 4000 4000 23
      36 1 24 1 lm1Hi01bbb_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od23_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi01bbb_od24_0 :
    lm1Hi01bbb_odBoxOk 24 ⟨50, 51, 2, 11, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od24_1 :
    lm1Hi01bbb_odBoxOk 24 ⟨51, 52, 2, 11, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od24_2 :
    lm1Hi01bbb_odBoxOk 24 ⟨52, 53, 2, 10, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od24_3 :
    lm1Hi01bbb_odBoxOk 24 ⟨53, 55, 2, 10, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od24_4 :
    lm1Hi01bbb_odBoxOk 24 ⟨55, 57, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od24_5 :
    lm1Hi01bbb_odBoxOk 24 ⟨57, 59, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od24_6 :
    lm1Hi01bbb_odBoxOk 24 ⟨59, 63, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od24_7 :
    lm1Hi01bbb_odBoxOk 24 ⟨63, 67, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od24_8 :
    lm1Hi01bbb_odBoxOk 24 ⟨67, 72, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi01bbb_od24_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01bbb_pPos lm1Hi01bbb_pNeg
      lm1Hi01bbb_pPosCol lm1Hi01bbb_pNegCol 2000 2012 3975 4000 4000 24
      36 1 25 1 lm1Hi01bbb_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od24_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi01bbb_od25_0 :
    lm1Hi01bbb_odBoxOk 25 ⟨52, 53, 2, 10, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od25_1 :
    lm1Hi01bbb_odBoxOk 25 ⟨53, 54, 2, 10, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od25_2 :
    lm1Hi01bbb_odBoxOk 25 ⟨54, 55, 2, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od25_3 :
    lm1Hi01bbb_odBoxOk 25 ⟨55, 57, 2, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od25_4 :
    lm1Hi01bbb_odBoxOk 25 ⟨57, 59, 2, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od25_5 :
    lm1Hi01bbb_odBoxOk 25 ⟨59, 61, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od25_6 :
    lm1Hi01bbb_odBoxOk 25 ⟨61, 65, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od25_7 :
    lm1Hi01bbb_odBoxOk 25 ⟨130, 137, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od25_8 :
    lm1Hi01bbb_odBoxOk 25 ⟨137, 144, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi01bbb_od25_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01bbb_pPos lm1Hi01bbb_pNeg
      lm1Hi01bbb_pPosCol lm1Hi01bbb_pNegCol 2000 2012 3975 4000 4000 25
      36 1 26 1 lm1Hi01bbb_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od25_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi01bbb_od26_0 :
    lm1Hi01bbb_odBoxOk 26 ⟨54, 55, 2, 9, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od26_1 :
    lm1Hi01bbb_odBoxOk 26 ⟨55, 56, 2, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od26_2 :
    lm1Hi01bbb_odBoxOk 26 ⟨28, 29, 1, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od26_3 :
    lm1Hi01bbb_odBoxOk 26 ⟨29, 30, 1, 7, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od26_4 :
    lm1Hi01bbb_odBoxOk 26 ⟨30, 31, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od26_5 :
    lm1Hi01bbb_odBoxOk 26 ⟨31, 33, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od26_6 :
    lm1Hi01bbb_odBoxOk 26 ⟨66, 69, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od26_7 :
    lm1Hi01bbb_odBoxOk 26 ⟨69, 72, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi01bbb_od26_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01bbb_pPos lm1Hi01bbb_pNeg
      lm1Hi01bbb_pPosCol lm1Hi01bbb_pNegCol 2000 2012 3975 4000 4000 26
      36 1 27 1 lm1Hi01bbb_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od26_7 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
