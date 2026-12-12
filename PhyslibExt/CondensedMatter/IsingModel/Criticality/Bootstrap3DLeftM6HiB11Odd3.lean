/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB11Core

/-!
# Mixed Odd Continuum Chunk 3 for `[0.5145, 0.5170] x [1.08750, 1.12500]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [19..27]` for `lm6HiB11` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiB11_od19_0 :
    lm6HiB11_odBoxOk 19 ⟨80, 81, 4, 20, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od19_1 :
    lm6HiB11_odBoxOk 19 ⟨81, 83, 4, 20, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od19_2 :
    lm6HiB11_odBoxOk 19 ⟨83, 84, 4, 20, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od19_3 :
    lm6HiB11_odBoxOk 19 ⟨42, 43, 2, 19, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od19_4 :
    lm6HiB11_odBoxOk 19 ⟨43, 44, 2, 19, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od19_5 :
    lm6HiB11_odBoxOk 19 ⟨44, 45, 2, 18, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od19_6 :
    lm6HiB11_odBoxOk 19 ⟨45, 47, 2, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od19_7 :
    lm6HiB11_odBoxOk 19 ⟨47, 49, 2, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od19_8 :
    lm6HiB11_odBoxOk 19 ⟨49, 51, 2, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od19_9 :
    lm6HiB11_odBoxOk 19 ⟨51, 55, 2, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od19_10 :
    lm6HiB11_odBoxOk 19 ⟨55, 59, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od19_11 :
    lm6HiB11_odBoxOk 19 ⟨59, 63, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od19_12 :
    lm6HiB11_odBoxOk 19 ⟨63, 67, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od19_13 :
    lm6HiB11_odBoxOk 19 ⟨67, 75, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od19_14 :
    lm6HiB11_odBoxOk 19 ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB11_od19_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB11_pPos lm6HiB11_pNeg
      lm6HiB11_pPosCol lm6HiB11_pNegCol 1029 1034 2175 2250 2000 19
      40 1 20 1 lm6HiB11_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od19_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB11_od20_0 :
    lm6HiB11_odBoxOk 20 ⟨42, 43, 2, 19, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od20_1 :
    lm6HiB11_odBoxOk 20 ⟨43, 44, 2, 19, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od20_2 :
    lm6HiB11_odBoxOk 20 ⟨44, 45, 2, 18, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od20_3 :
    lm6HiB11_odBoxOk 20 ⟨45, 47, 2, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od20_4 :
    lm6HiB11_odBoxOk 20 ⟨47, 49, 2, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od20_5 :
    lm6HiB11_odBoxOk 20 ⟨49, 51, 2, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od20_6 :
    lm6HiB11_odBoxOk 20 ⟨51, 55, 2, 15, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od20_7 :
    lm6HiB11_odBoxOk 20 ⟨55, 59, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od20_8 :
    lm6HiB11_odBoxOk 20 ⟨59, 63, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od20_9 :
    lm6HiB11_odBoxOk 20 ⟨63, 67, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od20_10 :
    lm6HiB11_odBoxOk 20 ⟨67, 75, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od20_11 :
    lm6HiB11_odBoxOk 20 ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB11_od20_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB11_pPos lm6HiB11_pNeg
      lm6HiB11_pPosCol lm6HiB11_pNegCol 1029 1034 2175 2250 2000 20
      40 1 21 1 lm6HiB11_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od20_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB11_od21_0 :
    lm6HiB11_odBoxOk 21 ⟨88, 89, 4, 18, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od21_1 :
    lm6HiB11_odBoxOk 21 ⟨89, 91, 4, 18, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od21_2 :
    lm6HiB11_odBoxOk 21 ⟨91, 93, 4, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od21_3 :
    lm6HiB11_odBoxOk 21 ⟨93, 95, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od21_4 :
    lm6HiB11_odBoxOk 21 ⟨95, 97, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od21_5 :
    lm6HiB11_odBoxOk 21 ⟨97, 101, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od21_6 :
    lm6HiB11_odBoxOk 21 ⟨101, 105, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od21_7 :
    lm6HiB11_odBoxOk 21 ⟨105, 109, 4, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od21_8 :
    lm6HiB11_odBoxOk 21 ⟨109, 117, 4, 13, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od21_9 :
    lm6HiB11_odBoxOk 21 ⟨117, 125, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od21_10 :
    lm6HiB11_odBoxOk 21 ⟨125, 133, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od21_11 :
    lm6HiB11_odBoxOk 21 ⟨133, 141, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od21_12 :
    lm6HiB11_odBoxOk 21 ⟨141, 157, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od21_13 :
    lm6HiB11_odBoxOk 21 ⟨157, 160, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB11_od21_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB11_pPos lm6HiB11_pNeg
      lm6HiB11_pPosCol lm6HiB11_pNegCol 1029 1034 2175 2250 2000 21
      40 1 22 1 lm6HiB11_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od21_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB11_od22_0 :
    lm6HiB11_odBoxOk 22 ⟨46, 47, 2, 17, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od22_1 :
    lm6HiB11_odBoxOk 22 ⟨47, 48, 2, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od22_2 :
    lm6HiB11_odBoxOk 22 ⟨48, 49, 2, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od22_3 :
    lm6HiB11_odBoxOk 22 ⟨49, 51, 2, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od22_4 :
    lm6HiB11_odBoxOk 22 ⟨51, 53, 2, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od22_5 :
    lm6HiB11_odBoxOk 22 ⟨53, 55, 2, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od22_6 :
    lm6HiB11_odBoxOk 22 ⟨55, 59, 2, 13, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od22_7 :
    lm6HiB11_odBoxOk 22 ⟨59, 63, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od22_8 :
    lm6HiB11_odBoxOk 22 ⟨63, 67, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od22_9 :
    lm6HiB11_odBoxOk 22 ⟨67, 75, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od22_10 :
    lm6HiB11_odBoxOk 22 ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB11_od22_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB11_pPos lm6HiB11_pNeg
      lm6HiB11_pPosCol lm6HiB11_pNegCol 1029 1034 2175 2250 2000 22
      40 1 23 1 lm6HiB11_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od22_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB11_od23_0 :
    lm6HiB11_odBoxOk 23 ⟨48, 49, 2, 16, 10, 4, true⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od23_1 :
    lm6HiB11_odBoxOk 23 ⟨98, 99, 4, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od23_2 :
    lm6HiB11_odBoxOk 23 ⟨99, 101, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od23_3 :
    lm6HiB11_odBoxOk 23 ⟨101, 103, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od23_4 :
    lm6HiB11_odBoxOk 23 ⟨103, 105, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od23_5 :
    lm6HiB11_odBoxOk 23 ⟨105, 109, 4, 14, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od23_6 :
    lm6HiB11_odBoxOk 23 ⟨109, 113, 4, 13, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od23_7 :
    lm6HiB11_odBoxOk 23 ⟨113, 117, 4, 12, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od23_8 :
    lm6HiB11_odBoxOk 23 ⟨117, 125, 4, 11, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od23_9 :
    lm6HiB11_odBoxOk 23 ⟨125, 133, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od23_10 :
    lm6HiB11_odBoxOk 23 ⟨133, 141, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od23_11 :
    lm6HiB11_odBoxOk 23 ⟨141, 157, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od23_12 :
    lm6HiB11_odBoxOk 23 ⟨157, 160, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB11_od23_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB11_pPos lm6HiB11_pNeg
      lm6HiB11_pPosCol lm6HiB11_pNegCol 1029 1034 2175 2250 2000 23
      40 1 24 1 lm6HiB11_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od23_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od23_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB11_od24_0 :
    lm6HiB11_odBoxOk 24 ⟨50, 51, 2, 15, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od24_1 :
    lm6HiB11_odBoxOk 24 ⟨51, 52, 2, 15, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od24_2 :
    lm6HiB11_odBoxOk 24 ⟨52, 53, 2, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od24_3 :
    lm6HiB11_odBoxOk 24 ⟨53, 55, 2, 14, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od24_4 :
    lm6HiB11_odBoxOk 24 ⟨55, 57, 2, 13, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od24_5 :
    lm6HiB11_odBoxOk 24 ⟨57, 59, 2, 12, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od24_6 :
    lm6HiB11_odBoxOk 24 ⟨59, 63, 2, 11, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od24_7 :
    lm6HiB11_odBoxOk 24 ⟨63, 67, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od24_8 :
    lm6HiB11_odBoxOk 24 ⟨67, 71, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od24_9 :
    lm6HiB11_odBoxOk 24 ⟨71, 79, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od24_10 :
    lm6HiB11_odBoxOk 24 ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB11_od24_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB11_pPos lm6HiB11_pNeg
      lm6HiB11_pPosCol lm6HiB11_pNegCol 1029 1034 2175 2250 2000 24
      40 1 25 1 lm6HiB11_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od24_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB11_od25_0 :
    lm6HiB11_odBoxOk 25 ⟨52, 53, 2, 14, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od25_1 :
    lm6HiB11_odBoxOk 25 ⟨106, 107, 4, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od25_2 :
    lm6HiB11_odBoxOk 25 ⟨107, 109, 4, 14, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od25_3 :
    lm6HiB11_odBoxOk 25 ⟨109, 111, 4, 13, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od25_4 :
    lm6HiB11_odBoxOk 25 ⟨111, 113, 4, 13, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od25_5 :
    lm6HiB11_odBoxOk 25 ⟨113, 117, 4, 12, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od25_6 :
    lm6HiB11_odBoxOk 25 ⟨117, 121, 4, 11, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od25_7 :
    lm6HiB11_odBoxOk 25 ⟨121, 125, 4, 10, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od25_8 :
    lm6HiB11_odBoxOk 25 ⟨125, 133, 4, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od25_9 :
    lm6HiB11_odBoxOk 25 ⟨133, 141, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od25_10 :
    lm6HiB11_odBoxOk 25 ⟨141, 149, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od25_11 :
    lm6HiB11_odBoxOk 25 ⟨149, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB11_od25_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB11_pPos lm6HiB11_pNeg
      lm6HiB11_pPosCol lm6HiB11_pNegCol 1029 1034 2175 2250 2000 25
      40 1 26 1 lm6HiB11_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od25_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od25_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB11_od26_0 :
    lm6HiB11_odBoxOk 26 ⟨54, 55, 2, 13, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od26_1 :
    lm6HiB11_odBoxOk 26 ⟨55, 56, 2, 13, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od26_2 :
    lm6HiB11_odBoxOk 26 ⟨56, 57, 2, 12, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od26_3 :
    lm6HiB11_odBoxOk 26 ⟨57, 59, 2, 12, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od26_4 :
    lm6HiB11_odBoxOk 26 ⟨59, 61, 2, 11, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od26_5 :
    lm6HiB11_odBoxOk 26 ⟨61, 63, 2, 10, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od26_6 :
    lm6HiB11_odBoxOk 26 ⟨63, 67, 2, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od26_7 :
    lm6HiB11_odBoxOk 26 ⟨67, 71, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od26_8 :
    lm6HiB11_odBoxOk 26 ⟨71, 75, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od26_9 :
    lm6HiB11_odBoxOk 26 ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB11_od26_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB11_pPos lm6HiB11_pNeg
      lm6HiB11_pPosCol lm6HiB11_pNegCol 1029 1034 2175 2250 2000 26
      40 1 27 1 lm6HiB11_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od26_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB11_od27_0 :
    lm6HiB11_odBoxOk 27 ⟨56, 57, 2, 12, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od27_1 :
    lm6HiB11_odBoxOk 27 ⟨114, 115, 4, 12, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od27_2 :
    lm6HiB11_odBoxOk 27 ⟨115, 117, 4, 12, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od27_3 :
    lm6HiB11_odBoxOk 27 ⟨117, 119, 4, 11, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od27_4 :
    lm6HiB11_odBoxOk 27 ⟨119, 123, 4, 11, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od27_5 :
    lm6HiB11_odBoxOk 27 ⟨123, 127, 4, 10, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od27_6 :
    lm6HiB11_odBoxOk 27 ⟨127, 131, 4, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od27_7 :
    lm6HiB11_odBoxOk 27 ⟨131, 139, 4, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od27_8 :
    lm6HiB11_odBoxOk 27 ⟨139, 147, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od27_9 :
    lm6HiB11_odBoxOk 27 ⟨147, 160, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB11_od27_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB11_pPos lm6HiB11_pNeg
      lm6HiB11_pPosCol lm6HiB11_pNegCol 1029 1034 2175 2250 2000 27
      40 1 28 1 lm6HiB11_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od27_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od27_9 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
