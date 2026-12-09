/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13abCore

/-!
# Mixed Odd Continuum Chunk 2 for `[0.5030, 0.5045] x [1.05625, 1.0900]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [16..27]` for `lm1Hi13ab` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi13ab_od16_0 :
    lm1Hi13ab_odBoxOk 16 ⟨34, 35, 2, 19, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od16_1 :
    lm1Hi13ab_odBoxOk 16 ⟨35, 36, 2, 19, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od16_2 :
    lm1Hi13ab_odBoxOk 16 ⟨36, 37, 2, 18, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od16_3 :
    lm1Hi13ab_odBoxOk 16 ⟨37, 39, 2, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od16_4 :
    lm1Hi13ab_odBoxOk 16 ⟨39, 41, 2, 17, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od16_5 :
    lm1Hi13ab_odBoxOk 16 ⟨41, 43, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od16_6 :
    lm1Hi13ab_odBoxOk 16 ⟨43, 47, 2, 15, 9, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od16_7 :
    lm1Hi13ab_odBoxOk 16 ⟨47, 51, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od16_8 :
    lm1Hi13ab_odBoxOk 16 ⟨51, 55, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od16_9 :
    lm1Hi13ab_odBoxOk 16 ⟨55, 59, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od16_10 :
    lm1Hi13ab_odBoxOk 16 ⟨59, 67, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od16_11 :
    lm1Hi13ab_odBoxOk 16 ⟨67, 72, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi13ab_od16_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_pPos lm1Hi13ab_pNeg
      lm1Hi13ab_pPosCol lm1Hi13ab_pNegCol 2012 2018 4225 4360 4000 16
      36 1 17 1 lm1Hi13ab_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od16_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13ab_od17_0 :
    lm1Hi13ab_odBoxOk 17 ⟨36, 37, 2, 18, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od17_1 :
    lm1Hi13ab_odBoxOk 17 ⟨74, 75, 4, 18, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od17_2 :
    lm1Hi13ab_odBoxOk 17 ⟨75, 77, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od17_3 :
    lm1Hi13ab_odBoxOk 17 ⟨77, 79, 4, 17, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od17_4 :
    lm1Hi13ab_odBoxOk 17 ⟨79, 83, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od17_5 :
    lm1Hi13ab_odBoxOk 17 ⟨83, 87, 4, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od17_6 :
    lm1Hi13ab_odBoxOk 17 ⟨87, 91, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od17_7 :
    lm1Hi13ab_odBoxOk 17 ⟨91, 99, 4, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od17_8 :
    lm1Hi13ab_odBoxOk 17 ⟨99, 107, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od17_9 :
    lm1Hi13ab_odBoxOk 17 ⟨107, 115, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od17_10 :
    lm1Hi13ab_odBoxOk 17 ⟨115, 123, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od17_11 :
    lm1Hi13ab_odBoxOk 17 ⟨123, 139, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od17_12 :
    lm1Hi13ab_odBoxOk 17 ⟨139, 144, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi13ab_od17_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_pPos lm1Hi13ab_pNeg
      lm1Hi13ab_pPosCol lm1Hi13ab_pNegCol 2012 2018 4225 4360 4000 17
      36 1 18 1 lm1Hi13ab_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od17_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13ab_od18_0 :
    lm1Hi13ab_odBoxOk 18 ⟨38, 39, 2, 17, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od18_1 :
    lm1Hi13ab_odBoxOk 18 ⟨39, 40, 2, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od18_2 :
    lm1Hi13ab_odBoxOk 18 ⟨40, 41, 2, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od18_3 :
    lm1Hi13ab_odBoxOk 18 ⟨41, 43, 2, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od18_4 :
    lm1Hi13ab_odBoxOk 18 ⟨43, 45, 2, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od18_5 :
    lm1Hi13ab_odBoxOk 18 ⟨45, 47, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od18_6 :
    lm1Hi13ab_odBoxOk 18 ⟨47, 51, 2, 13, 9, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od18_7 :
    lm1Hi13ab_odBoxOk 18 ⟨51, 55, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od18_8 :
    lm1Hi13ab_odBoxOk 18 ⟨55, 59, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od18_9 :
    lm1Hi13ab_odBoxOk 18 ⟨59, 63, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od18_10 :
    lm1Hi13ab_odBoxOk 18 ⟨63, 71, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od18_11 :
    lm1Hi13ab_odBoxOk 18 ⟨71, 72, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi13ab_od18_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_pPos lm1Hi13ab_pNeg
      lm1Hi13ab_pPosCol lm1Hi13ab_pNegCol 2012 2018 4225 4360 4000 18
      36 1 19 1 lm1Hi13ab_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od18_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13ab_od19_0 :
    lm1Hi13ab_odBoxOk 19 ⟨40, 41, 2, 16, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od19_1 :
    lm1Hi13ab_odBoxOk 19 ⟨82, 83, 4, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od19_2 :
    lm1Hi13ab_odBoxOk 19 ⟨83, 85, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od19_3 :
    lm1Hi13ab_odBoxOk 19 ⟨85, 87, 4, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od19_4 :
    lm1Hi13ab_odBoxOk 19 ⟨87, 91, 4, 15, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od19_5 :
    lm1Hi13ab_odBoxOk 19 ⟨91, 95, 4, 14, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od19_6 :
    lm1Hi13ab_odBoxOk 19 ⟨95, 99, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od19_7 :
    lm1Hi13ab_odBoxOk 19 ⟨99, 107, 4, 12, 9, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od19_8 :
    lm1Hi13ab_odBoxOk 19 ⟨107, 115, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od19_9 :
    lm1Hi13ab_odBoxOk 19 ⟨115, 123, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od19_10 :
    lm1Hi13ab_odBoxOk 19 ⟨123, 139, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od19_11 :
    lm1Hi13ab_odBoxOk 19 ⟨139, 144, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi13ab_od19_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_pPos lm1Hi13ab_pNeg
      lm1Hi13ab_pPosCol lm1Hi13ab_pNegCol 2012 2018 4225 4360 4000 19
      36 1 20 1 lm1Hi13ab_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od19_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13ab_od20_0 :
    lm1Hi13ab_odBoxOk 20 ⟨42, 43, 2, 15, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od20_1 :
    lm1Hi13ab_odBoxOk 20 ⟨43, 44, 2, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od20_2 :
    lm1Hi13ab_odBoxOk 20 ⟨44, 45, 2, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od20_3 :
    lm1Hi13ab_odBoxOk 20 ⟨45, 47, 2, 14, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od20_4 :
    lm1Hi13ab_odBoxOk 20 ⟨47, 49, 2, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od20_5 :
    lm1Hi13ab_odBoxOk 20 ⟨49, 51, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od20_6 :
    lm1Hi13ab_odBoxOk 20 ⟨51, 55, 2, 11, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od20_7 :
    lm1Hi13ab_odBoxOk 20 ⟨55, 59, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od20_8 :
    lm1Hi13ab_odBoxOk 20 ⟨59, 63, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od20_9 :
    lm1Hi13ab_odBoxOk 20 ⟨63, 71, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od20_10 :
    lm1Hi13ab_odBoxOk 20 ⟨71, 72, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi13ab_od20_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_pPos lm1Hi13ab_pNeg
      lm1Hi13ab_pPosCol lm1Hi13ab_pNegCol 2012 2018 4225 4360 4000 20
      36 1 21 1 lm1Hi13ab_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od20_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13ab_od21_0 :
    lm1Hi13ab_odBoxOk 21 ⟨44, 45, 2, 14, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od21_1 :
    lm1Hi13ab_odBoxOk 21 ⟨90, 91, 4, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od21_2 :
    lm1Hi13ab_odBoxOk 21 ⟨91, 93, 4, 14, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od21_3 :
    lm1Hi13ab_odBoxOk 21 ⟨93, 95, 4, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od21_4 :
    lm1Hi13ab_odBoxOk 21 ⟨95, 99, 4, 13, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od21_5 :
    lm1Hi13ab_odBoxOk 21 ⟨99, 103, 4, 12, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od21_6 :
    lm1Hi13ab_odBoxOk 21 ⟨103, 107, 4, 11, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od21_7 :
    lm1Hi13ab_odBoxOk 21 ⟨107, 115, 4, 10, 10, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od21_8 :
    lm1Hi13ab_odBoxOk 21 ⟨115, 123, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od21_9 :
    lm1Hi13ab_odBoxOk 21 ⟨123, 131, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od21_10 :
    lm1Hi13ab_odBoxOk 21 ⟨131, 144, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi13ab_od21_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_pPos lm1Hi13ab_pNeg
      lm1Hi13ab_pPosCol lm1Hi13ab_pNegCol 2012 2018 4225 4360 4000 21
      36 1 22 1 lm1Hi13ab_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od21_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13ab_od22_0 :
    lm1Hi13ab_odBoxOk 22 ⟨46, 47, 2, 13, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od22_1 :
    lm1Hi13ab_odBoxOk 22 ⟨47, 48, 2, 13, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od22_2 :
    lm1Hi13ab_odBoxOk 22 ⟨48, 49, 2, 12, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od22_3 :
    lm1Hi13ab_odBoxOk 22 ⟨49, 51, 2, 12, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od22_4 :
    lm1Hi13ab_odBoxOk 22 ⟨51, 53, 2, 11, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od22_5 :
    lm1Hi13ab_odBoxOk 22 ⟨53, 55, 2, 10, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od22_6 :
    lm1Hi13ab_odBoxOk 22 ⟨55, 59, 2, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od22_7 :
    lm1Hi13ab_odBoxOk 22 ⟨59, 63, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od22_8 :
    lm1Hi13ab_odBoxOk 22 ⟨63, 67, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od22_9 :
    lm1Hi13ab_odBoxOk 22 ⟨67, 72, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi13ab_od22_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_pPos lm1Hi13ab_pNeg
      lm1Hi13ab_pPosCol lm1Hi13ab_pNegCol 2012 2018 4225 4360 4000 22
      36 1 23 1 lm1Hi13ab_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od22_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13ab_od23_0 :
    lm1Hi13ab_odBoxOk 23 ⟨48, 49, 2, 12, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od23_1 :
    lm1Hi13ab_odBoxOk 23 ⟨98, 99, 4, 12, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od23_2 :
    lm1Hi13ab_odBoxOk 23 ⟨99, 101, 4, 12, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od23_3 :
    lm1Hi13ab_odBoxOk 23 ⟨101, 103, 4, 11, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od23_4 :
    lm1Hi13ab_odBoxOk 23 ⟨103, 107, 4, 11, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od23_5 :
    lm1Hi13ab_odBoxOk 23 ⟨107, 111, 4, 10, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od23_6 :
    lm1Hi13ab_odBoxOk 23 ⟨111, 115, 4, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od23_7 :
    lm1Hi13ab_odBoxOk 23 ⟨115, 123, 4, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od23_8 :
    lm1Hi13ab_odBoxOk 23 ⟨123, 131, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od23_9 :
    lm1Hi13ab_odBoxOk 23 ⟨131, 144, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi13ab_od23_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_pPos lm1Hi13ab_pNeg
      lm1Hi13ab_pPosCol lm1Hi13ab_pNegCol 2012 2018 4225 4360 4000 23
      36 1 24 1 lm1Hi13ab_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od23_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13ab_od24_0 :
    lm1Hi13ab_odBoxOk 24 ⟨50, 51, 2, 11, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od24_1 :
    lm1Hi13ab_odBoxOk 24 ⟨51, 52, 2, 11, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od24_2 :
    lm1Hi13ab_odBoxOk 24 ⟨26, 27, 1, 10, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od24_3 :
    lm1Hi13ab_odBoxOk 24 ⟨27, 28, 1, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od24_4 :
    lm1Hi13ab_odBoxOk 24 ⟨28, 29, 1, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od24_5 :
    lm1Hi13ab_odBoxOk 24 ⟨29, 31, 1, 7, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od24_6 :
    lm1Hi13ab_odBoxOk 24 ⟨31, 33, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od24_7 :
    lm1Hi13ab_odBoxOk 24 ⟨33, 36, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi13ab_od24_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_pPos lm1Hi13ab_pNeg
      lm1Hi13ab_pPosCol lm1Hi13ab_pNegCol 2012 2018 4225 4360 4000 24
      36 1 25 1 lm1Hi13ab_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od24_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13ab_od25_0 :
    lm1Hi13ab_odBoxOk 25 ⟨52, 53, 2, 10, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od25_1 :
    lm1Hi13ab_odBoxOk 25 ⟨106, 107, 4, 10, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od25_2 :
    lm1Hi13ab_odBoxOk 25 ⟨107, 109, 4, 10, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od25_3 :
    lm1Hi13ab_odBoxOk 25 ⟨109, 111, 4, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od25_4 :
    lm1Hi13ab_odBoxOk 25 ⟨111, 115, 4, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od25_5 :
    lm1Hi13ab_odBoxOk 25 ⟨115, 119, 4, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od25_6 :
    lm1Hi13ab_odBoxOk 25 ⟨119, 127, 4, 7, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od25_7 :
    lm1Hi13ab_odBoxOk 25 ⟨127, 135, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od25_8 :
    lm1Hi13ab_odBoxOk 25 ⟨135, 144, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi13ab_od25_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_pPos lm1Hi13ab_pNeg
      lm1Hi13ab_pPosCol lm1Hi13ab_pNegCol 2012 2018 4225 4360 4000 25
      36 1 26 1 lm1Hi13ab_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od25_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13ab_od26_0 :
    lm1Hi13ab_odBoxOk 26 ⟨54, 55, 2, 9, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od26_1 :
    lm1Hi13ab_odBoxOk 26 ⟨55, 56, 2, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od26_2 :
    lm1Hi13ab_odBoxOk 26 ⟨28, 29, 1, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od26_3 :
    lm1Hi13ab_odBoxOk 26 ⟨29, 30, 1, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od26_4 :
    lm1Hi13ab_odBoxOk 26 ⟨30, 31, 1, 6, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od26_5 :
    lm1Hi13ab_odBoxOk 26 ⟨31, 33, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od26_6 :
    lm1Hi13ab_odBoxOk 26 ⟨33, 36, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem lm1Hi13ab_od26_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_pPos lm1Hi13ab_pNeg
      lm1Hi13ab_pPosCol lm1Hi13ab_pNegCol 2012 2018 4225 4360 4000 26
      36 1 27 1 lm1Hi13ab_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od26_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13ab_od27_0 :
    lm1Hi13ab_odBoxOk 27 ⟨56, 57, 2, 8, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od27_1 :
    lm1Hi13ab_odBoxOk 27 ⟨57, 58, 2, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od27_2 :
    lm1Hi13ab_odBoxOk 27 ⟨58, 59, 2, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od27_3 :
    lm1Hi13ab_odBoxOk 27 ⟨59, 61, 2, 7, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od27_4 :
    lm1Hi13ab_odBoxOk 27 ⟨61, 63, 2, 6, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od27_5 :
    lm1Hi13ab_odBoxOk 27 ⟨63, 65, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od27_6 :
    lm1Hi13ab_odBoxOk 27 ⟨65, 69, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od27_7 :
    lm1Hi13ab_odBoxOk 27 ⟨69, 72, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi13ab_od27_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_pPos lm1Hi13ab_pNeg
      lm1Hi13ab_pPosCol lm1Hi13ab_pNegCol 2012 2018 4225 4360 4000 27
      36 1 28 1 lm1Hi13ab_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od27_7 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
