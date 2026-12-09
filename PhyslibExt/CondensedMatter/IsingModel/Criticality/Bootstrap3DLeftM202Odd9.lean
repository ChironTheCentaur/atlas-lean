/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM202Core

/-!
# Mixed Odd Continuum Chunk 9 for `[0.5030, 0.5045] x [1.1150, 1.1275]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [18..27]` for `lm202` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm202_od18_0 :
    lm202_odBoxOk 18 ⟨38, 39, 2, 21, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm202_od18_1 :
    lm202_odBoxOk 18 ⟨39, 40, 2, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od18_2 :
    lm202_odBoxOk 18 ⟨40, 41, 2, 20, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od18_3 :
    lm202_odBoxOk 18 ⟨41, 42, 2, 20, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od18_4 :
    lm202_odBoxOk 18 ⟨42, 43, 2, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od18_5 :
    lm202_odBoxOk 18 ⟨43, 44, 2, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od18_6 :
    lm202_odBoxOk 18 ⟨22, 23, 1, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od18_7 :
    lm202_odBoxOk 18 ⟨23, 24, 1, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od18_8 :
    lm202_odBoxOk 18 ⟨24, 25, 1, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od18_9 :
    lm202_odBoxOk 18 ⟨25, 26, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od18_10 :
    lm202_odBoxOk 18 ⟨26, 27, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od18_11 :
    lm202_odBoxOk 18 ⟨27, 28, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od18_12 :
    lm202_odBoxOk 18 ⟨28, 29, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od18_13 :
    lm202_odBoxOk 18 ⟨29, 30, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od18_14 :
    lm202_odBoxOk 18 ⟨30, 32, 1, 10, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od18_15 :
    lm202_odBoxOk 18 ⟨32, 34, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od18_16 :
    lm202_odBoxOk 18 ⟨34, 36, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od18_17 :
    lm202_odBoxOk 18 ⟨36, 38, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od18_18 :
    lm202_odBoxOk 18 ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm202_od18_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm202_pPos lm202_pNeg
      lm202_pPosCol lm202_pNegCol 1006 1009 2230 2255 2000 18
      40 1 19 1 lm202_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od18_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm202_od19_0 :
    lm202_odBoxOk 19 ⟨40, 41, 2, 20, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm202_od19_1 :
    lm202_odBoxOk 19 ⟨41, 42, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od19_2 :
    lm202_odBoxOk 19 ⟨21, 22, 1, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od19_3 :
    lm202_odBoxOk 19 ⟨22, 23, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od19_4 :
    lm202_odBoxOk 19 ⟨23, 24, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od19_5 :
    lm202_odBoxOk 19 ⟨24, 26, 1, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od19_6 :
    lm202_odBoxOk 19 ⟨26, 28, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od19_7 :
    lm202_odBoxOk 19 ⟨28, 30, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od19_8 :
    lm202_odBoxOk 19 ⟨30, 32, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od19_9 :
    lm202_odBoxOk 19 ⟨32, 34, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od19_10 :
    lm202_odBoxOk 19 ⟨34, 36, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od19_11 :
    lm202_odBoxOk 19 ⟨36, 40, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm202_od19_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm202_pPos lm202_pNeg
      lm202_pPosCol lm202_pNegCol 1006 1009 2230 2255 2000 19
      40 1 20 1 lm202_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od19_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm202_od20_0 :
    lm202_odBoxOk 20 ⟨42, 43, 2, 19, 7, 0, true⟩ = true := by
  decide +kernel
private theorem lm202_od20_1 :
    lm202_odBoxOk 20 ⟨43, 44, 2, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od20_2 :
    lm202_odBoxOk 20 ⟨44, 45, 2, 18, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od20_3 :
    lm202_odBoxOk 20 ⟨45, 47, 2, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od20_4 :
    lm202_odBoxOk 20 ⟨47, 49, 2, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od20_5 :
    lm202_odBoxOk 20 ⟨49, 51, 2, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od20_6 :
    lm202_odBoxOk 20 ⟨51, 53, 2, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od20_7 :
    lm202_odBoxOk 20 ⟨53, 55, 2, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od20_8 :
    lm202_odBoxOk 20 ⟨55, 57, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od20_9 :
    lm202_odBoxOk 20 ⟨57, 59, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od20_10 :
    lm202_odBoxOk 20 ⟨59, 61, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od20_11 :
    lm202_odBoxOk 20 ⟨61, 63, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od20_12 :
    lm202_odBoxOk 20 ⟨63, 67, 2, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od20_13 :
    lm202_odBoxOk 20 ⟨67, 71, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od20_14 :
    lm202_odBoxOk 20 ⟨71, 75, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od20_15 :
    lm202_odBoxOk 20 ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm202_od20_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm202_pPos lm202_pNeg
      lm202_pPosCol lm202_pNegCol 1006 1009 2230 2255 2000 20
      40 1 21 1 lm202_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od20_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm202_od21_0 :
    lm202_odBoxOk 21 ⟨44, 45, 2, 18, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm202_od21_1 :
    lm202_odBoxOk 21 ⟨45, 46, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od21_2 :
    lm202_odBoxOk 21 ⟨23, 24, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od21_3 :
    lm202_odBoxOk 21 ⟨24, 25, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od21_4 :
    lm202_odBoxOk 21 ⟨25, 27, 1, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od21_5 :
    lm202_odBoxOk 21 ⟨27, 29, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od21_6 :
    lm202_odBoxOk 21 ⟨29, 31, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od21_7 :
    lm202_odBoxOk 21 ⟨31, 33, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od21_8 :
    lm202_odBoxOk 21 ⟨33, 35, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od21_9 :
    lm202_odBoxOk 21 ⟨35, 37, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od21_10 :
    lm202_odBoxOk 21 ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm202_od21_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm202_pPos lm202_pNeg
      lm202_pPosCol lm202_pNegCol 1006 1009 2230 2255 2000 21
      40 1 22 1 lm202_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od21_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm202_od22_0 :
    lm202_odBoxOk 22 ⟨46, 47, 2, 17, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm202_od22_1 :
    lm202_odBoxOk 22 ⟨47, 48, 2, 17, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od22_2 :
    lm202_odBoxOk 22 ⟨48, 49, 2, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od22_3 :
    lm202_odBoxOk 22 ⟨49, 51, 2, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od22_4 :
    lm202_odBoxOk 22 ⟨51, 53, 2, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od22_5 :
    lm202_odBoxOk 22 ⟨53, 55, 2, 14, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od22_6 :
    lm202_odBoxOk 22 ⟨55, 57, 2, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od22_7 :
    lm202_odBoxOk 22 ⟨57, 59, 2, 12, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od22_8 :
    lm202_odBoxOk 22 ⟨59, 61, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od22_9 :
    lm202_odBoxOk 22 ⟨61, 63, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od22_10 :
    lm202_odBoxOk 22 ⟨63, 65, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od22_11 :
    lm202_odBoxOk 22 ⟨65, 69, 2, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od22_12 :
    lm202_odBoxOk 22 ⟨69, 73, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od22_13 :
    lm202_odBoxOk 22 ⟨146, 153, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od22_14 :
    lm202_odBoxOk 22 ⟨153, 160, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm202_od22_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm202_pPos lm202_pNeg
      lm202_pPosCol lm202_pNegCol 1006 1009 2230 2255 2000 22
      40 1 23 1 lm202_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od22_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm202_od23_0 :
    lm202_odBoxOk 23 ⟨48, 49, 2, 16, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm202_od23_1 :
    lm202_odBoxOk 23 ⟨49, 50, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od23_2 :
    lm202_odBoxOk 23 ⟨25, 26, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od23_3 :
    lm202_odBoxOk 23 ⟨26, 27, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od23_4 :
    lm202_odBoxOk 23 ⟨27, 29, 1, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od23_5 :
    lm202_odBoxOk 23 ⟨29, 31, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od23_6 :
    lm202_odBoxOk 23 ⟨31, 33, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od23_7 :
    lm202_odBoxOk 23 ⟨33, 35, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od23_8 :
    lm202_odBoxOk 23 ⟨35, 37, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od23_9 :
    lm202_odBoxOk 23 ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm202_od23_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm202_pPos lm202_pNeg
      lm202_pPosCol lm202_pNegCol 1006 1009 2230 2255 2000 23
      40 1 24 1 lm202_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od23_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm202_od24_0 :
    lm202_odBoxOk 24 ⟨50, 51, 2, 15, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm202_od24_1 :
    lm202_odBoxOk 24 ⟨51, 52, 2, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od24_2 :
    lm202_odBoxOk 24 ⟨26, 27, 1, 14, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od24_3 :
    lm202_odBoxOk 24 ⟨27, 28, 1, 13, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od24_4 :
    lm202_odBoxOk 24 ⟨28, 29, 1, 12, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od24_5 :
    lm202_odBoxOk 24 ⟨29, 30, 1, 11, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od24_6 :
    lm202_odBoxOk 24 ⟨30, 31, 1, 10, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od24_7 :
    lm202_odBoxOk 24 ⟨31, 32, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od24_8 :
    lm202_odBoxOk 24 ⟨32, 33, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od24_9 :
    lm202_odBoxOk 24 ⟨33, 34, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od24_10 :
    lm202_odBoxOk 24 ⟨34, 35, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od24_11 :
    lm202_odBoxOk 24 ⟨35, 37, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od24_12 :
    lm202_odBoxOk 24 ⟨74, 77, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od24_13 :
    lm202_odBoxOk 24 ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm202_od24_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm202_pPos lm202_pNeg
      lm202_pPosCol lm202_pNegCol 1006 1009 2230 2255 2000 24
      40 1 25 1 lm202_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od24_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od24_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm202_od25_0 :
    lm202_odBoxOk 25 ⟨52, 53, 2, 14, 8, 3, true⟩ = true := by
  decide +kernel
private theorem lm202_od25_1 :
    lm202_odBoxOk 25 ⟨53, 54, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od25_2 :
    lm202_odBoxOk 25 ⟨27, 28, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od25_3 :
    lm202_odBoxOk 25 ⟨28, 29, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od25_4 :
    lm202_odBoxOk 25 ⟨29, 31, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od25_5 :
    lm202_odBoxOk 25 ⟨31, 33, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od25_6 :
    lm202_odBoxOk 25 ⟨33, 35, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od25_7 :
    lm202_odBoxOk 25 ⟨35, 37, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od25_8 :
    lm202_odBoxOk 25 ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm202_od25_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm202_pPos lm202_pNeg
      lm202_pPosCol lm202_pNegCol 1006 1009 2230 2255 2000 25
      40 1 26 1 lm202_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od25_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm202_od26_0 :
    lm202_odBoxOk 26 ⟨54, 55, 2, 13, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm202_od26_1 :
    lm202_odBoxOk 26 ⟨55, 56, 2, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od26_2 :
    lm202_odBoxOk 26 ⟨28, 29, 1, 12, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od26_3 :
    lm202_odBoxOk 26 ⟨29, 30, 1, 11, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od26_4 :
    lm202_odBoxOk 26 ⟨30, 31, 1, 10, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od26_5 :
    lm202_odBoxOk 26 ⟨31, 32, 1, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od26_6 :
    lm202_odBoxOk 26 ⟨32, 33, 1, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od26_7 :
    lm202_odBoxOk 26 ⟨33, 34, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od26_8 :
    lm202_odBoxOk 26 ⟨34, 35, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od26_9 :
    lm202_odBoxOk 26 ⟨35, 36, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od26_10 :
    lm202_odBoxOk 26 ⟨36, 38, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od26_11 :
    lm202_odBoxOk 26 ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm202_od26_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm202_pPos lm202_pNeg
      lm202_pPosCol lm202_pNegCol 1006 1009 2230 2255 2000 26
      40 1 27 1 lm202_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od26_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm202_od27_0 :
    lm202_odBoxOk 27 ⟨56, 57, 2, 12, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm202_od27_1 :
    lm202_odBoxOk 27 ⟨57, 58, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od27_2 :
    lm202_odBoxOk 27 ⟨29, 30, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od27_3 :
    lm202_odBoxOk 27 ⟨30, 32, 1, 10, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od27_4 :
    lm202_odBoxOk 27 ⟨32, 34, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od27_5 :
    lm202_odBoxOk 27 ⟨34, 36, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od27_6 :
    lm202_odBoxOk 27 ⟨36, 38, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od27_7 :
    lm202_odBoxOk 27 ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm202_od27_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm202_pPos lm202_pNeg
      lm202_pPosCol lm202_pNegCol 1006 1009 2230 2255 2000 27
      40 1 28 1 lm202_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od27_7 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
