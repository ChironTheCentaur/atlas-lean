/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12bCore

/-!
# Mixed Odd Continuum Chunk 2 for `[0.5030, 0.5060] x [1.0225, 1.0450]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [16..26]` for `lm1Hi12b` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi12b_od16_0 :
    lm1Hi12b_odBoxOk 16 ⟨34, 35, 2, 23, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od16_1 :
    lm1Hi12b_odBoxOk 16 ⟨35, 36, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od16_2 :
    lm1Hi12b_odBoxOk 16 ⟨36, 37, 2, 22, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od16_3 :
    lm1Hi12b_odBoxOk 16 ⟨37, 39, 2, 22, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od16_4 :
    lm1Hi12b_odBoxOk 16 ⟨39, 41, 2, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od16_5 :
    lm1Hi12b_odBoxOk 16 ⟨41, 43, 2, 20, 10, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od16_6 :
    lm1Hi12b_odBoxOk 16 ⟨43, 45, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od16_7 :
    lm1Hi12b_odBoxOk 16 ⟨45, 49, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od16_8 :
    lm1Hi12b_odBoxOk 16 ⟨49, 53, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od16_9 :
    lm1Hi12b_odBoxOk 16 ⟨53, 57, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od16_10 :
    lm1Hi12b_odBoxOk 16 ⟨57, 61, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od16_11 :
    lm1Hi12b_odBoxOk 16 ⟨61, 69, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od16_12 :
    lm1Hi12b_odBoxOk 16 ⟨69, 77, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od16_13 :
    lm1Hi12b_odBoxOk 16 ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi12b_od16_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12b_pPos lm1Hi12b_pNeg
      lm1Hi12b_pPosCol lm1Hi12b_pNegCol 1006 1012 2045 2090 2000 16
      40 1 17 1 lm1Hi12b_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od16_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi12b_od17_0 :
    lm1Hi12b_odBoxOk 17 ⟨36, 37, 2, 22, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od17_1 :
    lm1Hi12b_odBoxOk 17 ⟨74, 75, 4, 22, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od17_2 :
    lm1Hi12b_odBoxOk 17 ⟨75, 77, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od17_3 :
    lm1Hi12b_odBoxOk 17 ⟨77, 79, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od17_4 :
    lm1Hi12b_odBoxOk 17 ⟨79, 81, 4, 21, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od17_5 :
    lm1Hi12b_odBoxOk 17 ⟨81, 85, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od17_6 :
    lm1Hi12b_odBoxOk 17 ⟨85, 89, 4, 19, 11, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od17_7 :
    lm1Hi12b_odBoxOk 17 ⟨89, 97, 4, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od17_8 :
    lm1Hi12b_odBoxOk 17 ⟨97, 105, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od17_9 :
    lm1Hi12b_odBoxOk 17 ⟨105, 113, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od17_10 :
    lm1Hi12b_odBoxOk 17 ⟨113, 121, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od17_11 :
    lm1Hi12b_odBoxOk 17 ⟨121, 137, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od17_12 :
    lm1Hi12b_odBoxOk 17 ⟨137, 153, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od17_13 :
    lm1Hi12b_odBoxOk 17 ⟨153, 160, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi12b_od17_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12b_pPos lm1Hi12b_pNeg
      lm1Hi12b_pPosCol lm1Hi12b_pNegCol 1006 1012 2045 2090 2000 17
      40 1 18 1 lm1Hi12b_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od17_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi12b_od18_0 :
    lm1Hi12b_odBoxOk 18 ⟨38, 39, 2, 21, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od18_1 :
    lm1Hi12b_odBoxOk 18 ⟨39, 40, 2, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od18_2 :
    lm1Hi12b_odBoxOk 18 ⟨40, 41, 2, 20, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od18_3 :
    lm1Hi12b_odBoxOk 18 ⟨41, 43, 2, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od18_4 :
    lm1Hi12b_odBoxOk 18 ⟨43, 45, 2, 19, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od18_5 :
    lm1Hi12b_odBoxOk 18 ⟨45, 47, 2, 18, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od18_6 :
    lm1Hi12b_odBoxOk 18 ⟨47, 49, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od18_7 :
    lm1Hi12b_odBoxOk 18 ⟨49, 53, 2, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od18_8 :
    lm1Hi12b_odBoxOk 18 ⟨53, 57, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od18_9 :
    lm1Hi12b_odBoxOk 18 ⟨57, 61, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od18_10 :
    lm1Hi12b_odBoxOk 18 ⟨61, 65, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od18_11 :
    lm1Hi12b_odBoxOk 18 ⟨65, 73, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od18_12 :
    lm1Hi12b_odBoxOk 18 ⟨73, 80, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi12b_od18_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12b_pPos lm1Hi12b_pNeg
      lm1Hi12b_pPosCol lm1Hi12b_pNegCol 1006 1012 2045 2090 2000 18
      40 1 19 1 lm1Hi12b_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od18_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi12b_od19_0 :
    lm1Hi12b_odBoxOk 19 ⟨40, 41, 2, 20, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od19_1 :
    lm1Hi12b_odBoxOk 19 ⟨82, 83, 4, 20, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od19_2 :
    lm1Hi12b_odBoxOk 19 ⟨83, 85, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od19_3 :
    lm1Hi12b_odBoxOk 19 ⟨85, 87, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od19_4 :
    lm1Hi12b_odBoxOk 19 ⟨87, 91, 4, 19, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od19_5 :
    lm1Hi12b_odBoxOk 19 ⟨91, 95, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od19_6 :
    lm1Hi12b_odBoxOk 19 ⟨95, 99, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od19_7 :
    lm1Hi12b_odBoxOk 19 ⟨99, 107, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od19_8 :
    lm1Hi12b_odBoxOk 19 ⟨107, 115, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od19_9 :
    lm1Hi12b_odBoxOk 19 ⟨115, 123, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od19_10 :
    lm1Hi12b_odBoxOk 19 ⟨123, 139, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od19_11 :
    lm1Hi12b_odBoxOk 19 ⟨139, 155, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od19_12 :
    lm1Hi12b_odBoxOk 19 ⟨155, 160, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi12b_od19_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12b_pPos lm1Hi12b_pNeg
      lm1Hi12b_pPosCol lm1Hi12b_pNegCol 1006 1012 2045 2090 2000 19
      40 1 20 1 lm1Hi12b_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od19_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi12b_od20_0 :
    lm1Hi12b_odBoxOk 20 ⟨42, 43, 2, 19, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od20_1 :
    lm1Hi12b_odBoxOk 20 ⟨43, 44, 2, 19, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od20_2 :
    lm1Hi12b_odBoxOk 20 ⟨44, 45, 2, 18, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od20_3 :
    lm1Hi12b_odBoxOk 20 ⟨45, 47, 2, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od20_4 :
    lm1Hi12b_odBoxOk 20 ⟨47, 49, 2, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od20_5 :
    lm1Hi12b_odBoxOk 20 ⟨49, 51, 2, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od20_6 :
    lm1Hi12b_odBoxOk 20 ⟨51, 53, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od20_7 :
    lm1Hi12b_odBoxOk 20 ⟨53, 57, 2, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od20_8 :
    lm1Hi12b_odBoxOk 20 ⟨57, 61, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od20_9 :
    lm1Hi12b_odBoxOk 20 ⟨61, 65, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od20_10 :
    lm1Hi12b_odBoxOk 20 ⟨65, 69, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od20_11 :
    lm1Hi12b_odBoxOk 20 ⟨69, 77, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od20_12 :
    lm1Hi12b_odBoxOk 20 ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi12b_od20_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12b_pPos lm1Hi12b_pNeg
      lm1Hi12b_pPosCol lm1Hi12b_pNegCol 1006 1012 2045 2090 2000 20
      40 1 21 1 lm1Hi12b_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od20_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi12b_od21_0 :
    lm1Hi12b_odBoxOk 21 ⟨44, 45, 2, 18, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od21_1 :
    lm1Hi12b_odBoxOk 21 ⟨90, 91, 4, 18, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od21_2 :
    lm1Hi12b_odBoxOk 21 ⟨91, 93, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od21_3 :
    lm1Hi12b_odBoxOk 21 ⟨93, 95, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od21_4 :
    lm1Hi12b_odBoxOk 21 ⟨95, 99, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od21_5 :
    lm1Hi12b_odBoxOk 21 ⟨99, 103, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od21_6 :
    lm1Hi12b_odBoxOk 21 ⟨103, 107, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od21_7 :
    lm1Hi12b_odBoxOk 21 ⟨107, 115, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od21_8 :
    lm1Hi12b_odBoxOk 21 ⟨115, 123, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od21_9 :
    lm1Hi12b_odBoxOk 21 ⟨123, 131, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od21_10 :
    lm1Hi12b_odBoxOk 21 ⟨131, 147, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od21_11 :
    lm1Hi12b_odBoxOk 21 ⟨147, 160, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi12b_od21_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12b_pPos lm1Hi12b_pNeg
      lm1Hi12b_pPosCol lm1Hi12b_pNegCol 1006 1012 2045 2090 2000 21
      40 1 22 1 lm1Hi12b_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od21_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi12b_od22_0 :
    lm1Hi12b_odBoxOk 22 ⟨46, 47, 2, 17, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od22_1 :
    lm1Hi12b_odBoxOk 22 ⟨47, 48, 2, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od22_2 :
    lm1Hi12b_odBoxOk 22 ⟨48, 49, 2, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od22_3 :
    lm1Hi12b_odBoxOk 22 ⟨49, 51, 2, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od22_4 :
    lm1Hi12b_odBoxOk 22 ⟨51, 53, 2, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od22_5 :
    lm1Hi12b_odBoxOk 22 ⟨53, 55, 2, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od22_6 :
    lm1Hi12b_odBoxOk 22 ⟨55, 59, 2, 13, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od22_7 :
    lm1Hi12b_odBoxOk 22 ⟨59, 63, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od22_8 :
    lm1Hi12b_odBoxOk 22 ⟨63, 67, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od22_9 :
    lm1Hi12b_odBoxOk 22 ⟨67, 71, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od22_10 :
    lm1Hi12b_odBoxOk 22 ⟨71, 79, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od22_11 :
    lm1Hi12b_odBoxOk 22 ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi12b_od22_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12b_pPos lm1Hi12b_pNeg
      lm1Hi12b_pPosCol lm1Hi12b_pNegCol 1006 1012 2045 2090 2000 22
      40 1 23 1 lm1Hi12b_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od22_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi12b_od23_0 :
    lm1Hi12b_odBoxOk 23 ⟨48, 49, 2, 16, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od23_1 :
    lm1Hi12b_odBoxOk 23 ⟨98, 99, 4, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od23_2 :
    lm1Hi12b_odBoxOk 23 ⟨99, 101, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od23_3 :
    lm1Hi12b_odBoxOk 23 ⟨101, 103, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od23_4 :
    lm1Hi12b_odBoxOk 23 ⟨103, 107, 4, 15, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od23_5 :
    lm1Hi12b_odBoxOk 23 ⟨107, 111, 4, 14, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od23_6 :
    lm1Hi12b_odBoxOk 23 ⟨111, 115, 4, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od23_7 :
    lm1Hi12b_odBoxOk 23 ⟨115, 123, 4, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od23_8 :
    lm1Hi12b_odBoxOk 23 ⟨123, 131, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od23_9 :
    lm1Hi12b_odBoxOk 23 ⟨131, 139, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od23_10 :
    lm1Hi12b_odBoxOk 23 ⟨139, 155, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od23_11 :
    lm1Hi12b_odBoxOk 23 ⟨155, 160, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi12b_od23_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12b_pPos lm1Hi12b_pNeg
      lm1Hi12b_pPosCol lm1Hi12b_pNegCol 1006 1012 2045 2090 2000 23
      40 1 24 1 lm1Hi12b_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od23_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi12b_od24_0 :
    lm1Hi12b_odBoxOk 24 ⟨50, 51, 2, 15, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od24_1 :
    lm1Hi12b_odBoxOk 24 ⟨51, 52, 2, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od24_2 :
    lm1Hi12b_odBoxOk 24 ⟨52, 53, 2, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od24_3 :
    lm1Hi12b_odBoxOk 24 ⟨53, 55, 2, 14, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od24_4 :
    lm1Hi12b_odBoxOk 24 ⟨55, 57, 2, 13, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od24_5 :
    lm1Hi12b_odBoxOk 24 ⟨57, 59, 2, 12, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od24_6 :
    lm1Hi12b_odBoxOk 24 ⟨59, 63, 2, 11, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od24_7 :
    lm1Hi12b_odBoxOk 24 ⟨63, 67, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od24_8 :
    lm1Hi12b_odBoxOk 24 ⟨67, 71, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od24_9 :
    lm1Hi12b_odBoxOk 24 ⟨71, 75, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od24_10 :
    lm1Hi12b_odBoxOk 24 ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi12b_od24_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12b_pPos lm1Hi12b_pNeg
      lm1Hi12b_pPosCol lm1Hi12b_pNegCol 1006 1012 2045 2090 2000 24
      40 1 25 1 lm1Hi12b_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od24_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi12b_od25_0 :
    lm1Hi12b_odBoxOk 25 ⟨52, 53, 2, 14, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od25_1 :
    lm1Hi12b_odBoxOk 25 ⟨106, 107, 4, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od25_2 :
    lm1Hi12b_odBoxOk 25 ⟨107, 109, 4, 14, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od25_3 :
    lm1Hi12b_odBoxOk 25 ⟨109, 111, 4, 13, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od25_4 :
    lm1Hi12b_odBoxOk 25 ⟨111, 115, 4, 13, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od25_5 :
    lm1Hi12b_odBoxOk 25 ⟨115, 119, 4, 12, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od25_6 :
    lm1Hi12b_odBoxOk 25 ⟨119, 123, 4, 11, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od25_7 :
    lm1Hi12b_odBoxOk 25 ⟨123, 131, 4, 10, 9, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od25_8 :
    lm1Hi12b_odBoxOk 25 ⟨131, 139, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od25_9 :
    lm1Hi12b_odBoxOk 25 ⟨139, 147, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od25_10 :
    lm1Hi12b_odBoxOk 25 ⟨147, 160, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi12b_od25_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12b_pPos lm1Hi12b_pNeg
      lm1Hi12b_pPosCol lm1Hi12b_pNegCol 1006 1012 2045 2090 2000 25
      40 1 26 1 lm1Hi12b_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od25_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi12b_od26_0 :
    lm1Hi12b_odBoxOk 26 ⟨54, 55, 2, 13, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od26_1 :
    lm1Hi12b_odBoxOk 26 ⟨55, 56, 2, 13, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od26_2 :
    lm1Hi12b_odBoxOk 26 ⟨56, 57, 2, 12, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od26_3 :
    lm1Hi12b_odBoxOk 26 ⟨57, 59, 2, 12, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od26_4 :
    lm1Hi12b_odBoxOk 26 ⟨59, 61, 2, 11, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od26_5 :
    lm1Hi12b_odBoxOk 26 ⟨61, 63, 2, 10, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od26_6 :
    lm1Hi12b_odBoxOk 26 ⟨63, 67, 2, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od26_7 :
    lm1Hi12b_odBoxOk 26 ⟨67, 71, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od26_8 :
    lm1Hi12b_odBoxOk 26 ⟨71, 75, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12b_od26_9 :
    lm1Hi12b_odBoxOk 26 ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi12b_od26_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12b_pPos lm1Hi12b_pNeg
      lm1Hi12b_pPosCol lm1Hi12b_pNegCol 1006 1012 2045 2090 2000 26
      40 1 27 1 lm1Hi12b_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12b_od26_9 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
