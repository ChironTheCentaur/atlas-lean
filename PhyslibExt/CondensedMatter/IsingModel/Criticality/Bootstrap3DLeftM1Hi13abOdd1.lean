/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13abCore

/-!
# Mixed Odd Continuum Chunk 1 for `[0.5030, 0.5045] x [1.05625, 1.0900]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..15]` for `lm1Hi13ab` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi13ab_od6_0 :
    lm1Hi13ab_odBoxOk 6 ⟨28, 29, 4, 29, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od6_1 :
    lm1Hi13ab_odBoxOk 6 ⟨29, 31, 4, 29, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od6_2 :
    lm1Hi13ab_odBoxOk 6 ⟨31, 33, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od6_3 :
    lm1Hi13ab_odBoxOk 6 ⟨33, 35, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od6_4 :
    lm1Hi13ab_odBoxOk 6 ⟨35, 37, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od6_5 :
    lm1Hi13ab_odBoxOk 6 ⟨37, 41, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od6_6 :
    lm1Hi13ab_odBoxOk 6 ⟨41, 45, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od6_7 :
    lm1Hi13ab_odBoxOk 6 ⟨45, 49, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od6_8 :
    lm1Hi13ab_odBoxOk 6 ⟨49, 53, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od6_9 :
    lm1Hi13ab_odBoxOk 6 ⟨53, 61, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od6_10 :
    lm1Hi13ab_odBoxOk 6 ⟨61, 69, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od6_11 :
    lm1Hi13ab_odBoxOk 6 ⟨69, 77, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od6_12 :
    lm1Hi13ab_odBoxOk 6 ⟨77, 85, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od6_13 :
    lm1Hi13ab_odBoxOk 6 ⟨85, 93, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od6_14 :
    lm1Hi13ab_odBoxOk 6 ⟨93, 109, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od6_15 :
    lm1Hi13ab_odBoxOk 6 ⟨109, 125, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od6_16 :
    lm1Hi13ab_odBoxOk 6 ⟨125, 141, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od6_17 :
    lm1Hi13ab_odBoxOk 6 ⟨141, 144, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi13ab_od6_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_pPos lm1Hi13ab_pNeg
      lm1Hi13ab_pPosCol lm1Hi13ab_pNegCol 2012 2018 4225 4360 4000 6
      36 1 7 1 lm1Hi13ab_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od6_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13ab_od7_0 :
    lm1Hi13ab_odBoxOk 7 ⟨32, 33, 4, 28, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od7_1 :
    lm1Hi13ab_odBoxOk 7 ⟨33, 34, 4, 28, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od7_2 :
    lm1Hi13ab_odBoxOk 7 ⟨68, 69, 8, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od7_3 :
    lm1Hi13ab_odBoxOk 7 ⟨69, 71, 8, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od7_4 :
    lm1Hi13ab_odBoxOk 7 ⟨71, 73, 8, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od7_5 :
    lm1Hi13ab_odBoxOk 7 ⟨73, 75, 8, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od7_6 :
    lm1Hi13ab_odBoxOk 7 ⟨75, 79, 8, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od7_7 :
    lm1Hi13ab_odBoxOk 7 ⟨79, 83, 8, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od7_8 :
    lm1Hi13ab_odBoxOk 7 ⟨83, 87, 8, 26, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od7_9 :
    lm1Hi13ab_odBoxOk 7 ⟨87, 95, 8, 26, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od7_10 :
    lm1Hi13ab_odBoxOk 7 ⟨95, 103, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od7_11 :
    lm1Hi13ab_odBoxOk 7 ⟨103, 111, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od7_12 :
    lm1Hi13ab_odBoxOk 7 ⟨111, 127, 8, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od7_13 :
    lm1Hi13ab_odBoxOk 7 ⟨127, 143, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od7_14 :
    lm1Hi13ab_odBoxOk 7 ⟨143, 159, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od7_15 :
    lm1Hi13ab_odBoxOk 7 ⟨159, 175, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od7_16 :
    lm1Hi13ab_odBoxOk 7 ⟨175, 191, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od7_17 :
    lm1Hi13ab_odBoxOk 7 ⟨191, 223, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od7_18 :
    lm1Hi13ab_odBoxOk 7 ⟨223, 255, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od7_19 :
    lm1Hi13ab_odBoxOk 7 ⟨255, 287, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od7_20 :
    lm1Hi13ab_odBoxOk 7 ⟨287, 288, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi13ab_od7_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_pPos lm1Hi13ab_pNeg
      lm1Hi13ab_pPosCol lm1Hi13ab_pNegCol 2012 2018 4225 4360 4000 7
      36 1 8 1 lm1Hi13ab_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od7_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13ab_od8_0 :
    lm1Hi13ab_odBoxOk 8 ⟨18, 19, 2, 27, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od8_1 :
    lm1Hi13ab_odBoxOk 8 ⟨38, 39, 4, 27, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od8_2 :
    lm1Hi13ab_odBoxOk 8 ⟨39, 41, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od8_3 :
    lm1Hi13ab_odBoxOk 8 ⟨41, 43, 4, 26, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od8_4 :
    lm1Hi13ab_odBoxOk 8 ⟨43, 45, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od8_5 :
    lm1Hi13ab_odBoxOk 8 ⟨45, 49, 4, 25, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od8_6 :
    lm1Hi13ab_odBoxOk 8 ⟨49, 53, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od8_7 :
    lm1Hi13ab_odBoxOk 8 ⟨53, 57, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od8_8 :
    lm1Hi13ab_odBoxOk 8 ⟨57, 61, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od8_9 :
    lm1Hi13ab_odBoxOk 8 ⟨61, 69, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od8_10 :
    lm1Hi13ab_odBoxOk 8 ⟨69, 77, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od8_11 :
    lm1Hi13ab_odBoxOk 8 ⟨77, 85, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od8_12 :
    lm1Hi13ab_odBoxOk 8 ⟨85, 93, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od8_13 :
    lm1Hi13ab_odBoxOk 8 ⟨93, 101, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od8_14 :
    lm1Hi13ab_odBoxOk 8 ⟨101, 117, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od8_15 :
    lm1Hi13ab_odBoxOk 8 ⟨117, 133, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od8_16 :
    lm1Hi13ab_odBoxOk 8 ⟨133, 144, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi13ab_od8_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_pPos lm1Hi13ab_pNeg
      lm1Hi13ab_pPosCol lm1Hi13ab_pNegCol 2012 2018 4225 4360 4000 8
      36 1 9 1 lm1Hi13ab_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od8_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13ab_od9_0 :
    lm1Hi13ab_odBoxOk 9 ⟨40, 41, 4, 26, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od9_1 :
    lm1Hi13ab_odBoxOk 9 ⟨41, 42, 4, 26, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od9_2 :
    lm1Hi13ab_odBoxOk 9 ⟨42, 43, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od9_3 :
    lm1Hi13ab_odBoxOk 9 ⟨43, 44, 4, 26, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od9_4 :
    lm1Hi13ab_odBoxOk 9 ⟨44, 45, 4, 25, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od9_5 :
    lm1Hi13ab_odBoxOk 9 ⟨45, 47, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od9_6 :
    lm1Hi13ab_odBoxOk 9 ⟨47, 49, 4, 25, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od9_7 :
    lm1Hi13ab_odBoxOk 9 ⟨49, 51, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od9_8 :
    lm1Hi13ab_odBoxOk 9 ⟨51, 55, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od9_9 :
    lm1Hi13ab_odBoxOk 9 ⟨55, 59, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od9_10 :
    lm1Hi13ab_odBoxOk 9 ⟨59, 63, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od9_11 :
    lm1Hi13ab_odBoxOk 9 ⟨63, 71, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od9_12 :
    lm1Hi13ab_odBoxOk 9 ⟨71, 79, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od9_13 :
    lm1Hi13ab_odBoxOk 9 ⟨79, 87, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od9_14 :
    lm1Hi13ab_odBoxOk 9 ⟨87, 95, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od9_15 :
    lm1Hi13ab_odBoxOk 9 ⟨95, 103, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od9_16 :
    lm1Hi13ab_odBoxOk 9 ⟨103, 119, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od9_17 :
    lm1Hi13ab_odBoxOk 9 ⟨119, 135, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od9_18 :
    lm1Hi13ab_odBoxOk 9 ⟨135, 144, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi13ab_od9_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_pPos lm1Hi13ab_pNeg
      lm1Hi13ab_pPosCol lm1Hi13ab_pNegCol 2012 2018 4225 4360 4000 9
      36 1 10 1 lm1Hi13ab_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od9_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13ab_od10_0 :
    lm1Hi13ab_odBoxOk 10 ⟨22, 23, 2, 25, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od10_1 :
    lm1Hi13ab_odBoxOk 10 ⟨46, 47, 4, 25, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od10_2 :
    lm1Hi13ab_odBoxOk 10 ⟨47, 49, 4, 25, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od10_3 :
    lm1Hi13ab_odBoxOk 10 ⟨49, 51, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od10_4 :
    lm1Hi13ab_odBoxOk 10 ⟨51, 55, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od10_5 :
    lm1Hi13ab_odBoxOk 10 ⟨55, 59, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od10_6 :
    lm1Hi13ab_odBoxOk 10 ⟨59, 63, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od10_7 :
    lm1Hi13ab_odBoxOk 10 ⟨63, 67, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od10_8 :
    lm1Hi13ab_odBoxOk 10 ⟨67, 75, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od10_9 :
    lm1Hi13ab_odBoxOk 10 ⟨75, 83, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od10_10 :
    lm1Hi13ab_odBoxOk 10 ⟨83, 91, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od10_11 :
    lm1Hi13ab_odBoxOk 10 ⟨91, 99, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od10_12 :
    lm1Hi13ab_odBoxOk 10 ⟨99, 115, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od10_13 :
    lm1Hi13ab_odBoxOk 10 ⟨115, 131, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od10_14 :
    lm1Hi13ab_odBoxOk 10 ⟨131, 144, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi13ab_od10_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_pPos lm1Hi13ab_pNeg
      lm1Hi13ab_pPosCol lm1Hi13ab_pNegCol 2012 2018 4225 4360 4000 10
      36 1 11 1 lm1Hi13ab_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od10_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13ab_od11_0 :
    lm1Hi13ab_odBoxOk 11 ⟨48, 49, 4, 24, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od11_1 :
    lm1Hi13ab_odBoxOk 11 ⟨49, 51, 4, 24, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od11_2 :
    lm1Hi13ab_odBoxOk 11 ⟨51, 52, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od11_3 :
    lm1Hi13ab_odBoxOk 11 ⟨26, 27, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od11_4 :
    lm1Hi13ab_odBoxOk 11 ⟨27, 28, 2, 23, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od11_5 :
    lm1Hi13ab_odBoxOk 11 ⟨28, 29, 2, 22, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od11_6 :
    lm1Hi13ab_odBoxOk 11 ⟨29, 31, 2, 22, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od11_7 :
    lm1Hi13ab_odBoxOk 11 ⟨31, 33, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od11_8 :
    lm1Hi13ab_odBoxOk 11 ⟨33, 35, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od11_9 :
    lm1Hi13ab_odBoxOk 11 ⟨35, 39, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od11_10 :
    lm1Hi13ab_odBoxOk 11 ⟨39, 43, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od11_11 :
    lm1Hi13ab_odBoxOk 11 ⟨43, 47, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od11_12 :
    lm1Hi13ab_odBoxOk 11 ⟨47, 51, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od11_13 :
    lm1Hi13ab_odBoxOk 11 ⟨51, 59, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od11_14 :
    lm1Hi13ab_odBoxOk 11 ⟨59, 67, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od11_15 :
    lm1Hi13ab_odBoxOk 11 ⟨67, 72, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi13ab_od11_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_pPos lm1Hi13ab_pNeg
      lm1Hi13ab_pPosCol lm1Hi13ab_pNegCol 2012 2018 4225 4360 4000 11
      36 1 12 1 lm1Hi13ab_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od11_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13ab_od12_0 :
    lm1Hi13ab_odBoxOk 12 ⟨26, 27, 2, 23, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od12_1 :
    lm1Hi13ab_odBoxOk 12 ⟨27, 28, 2, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od12_2 :
    lm1Hi13ab_odBoxOk 12 ⟨28, 29, 2, 22, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od12_3 :
    lm1Hi13ab_odBoxOk 12 ⟨29, 31, 2, 22, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od12_4 :
    lm1Hi13ab_odBoxOk 12 ⟨31, 33, 2, 21, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od12_5 :
    lm1Hi13ab_odBoxOk 12 ⟨33, 35, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od12_6 :
    lm1Hi13ab_odBoxOk 12 ⟨35, 37, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od12_7 :
    lm1Hi13ab_odBoxOk 12 ⟨37, 41, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od12_8 :
    lm1Hi13ab_odBoxOk 12 ⟨41, 45, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od12_9 :
    lm1Hi13ab_odBoxOk 12 ⟨45, 49, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od12_10 :
    lm1Hi13ab_odBoxOk 12 ⟨49, 53, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od12_11 :
    lm1Hi13ab_odBoxOk 12 ⟨53, 61, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od12_12 :
    lm1Hi13ab_odBoxOk 12 ⟨61, 69, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od12_13 :
    lm1Hi13ab_odBoxOk 12 ⟨69, 72, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi13ab_od12_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_pPos lm1Hi13ab_pNeg
      lm1Hi13ab_pPosCol lm1Hi13ab_pNegCol 2012 2018 4225 4360 4000 12
      36 1 13 1 lm1Hi13ab_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od12_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13ab_od13_0 :
    lm1Hi13ab_odBoxOk 13 ⟨56, 57, 4, 22, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od13_1 :
    lm1Hi13ab_odBoxOk 13 ⟨57, 59, 4, 22, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od13_2 :
    lm1Hi13ab_odBoxOk 13 ⟨59, 60, 4, 22, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od13_3 :
    lm1Hi13ab_odBoxOk 13 ⟨30, 31, 2, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od13_4 :
    lm1Hi13ab_odBoxOk 13 ⟨31, 32, 2, 21, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od13_5 :
    lm1Hi13ab_odBoxOk 13 ⟨16, 17, 1, 20, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od13_6 :
    lm1Hi13ab_odBoxOk 13 ⟨17, 18, 1, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od13_7 :
    lm1Hi13ab_odBoxOk 13 ⟨18, 19, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od13_8 :
    lm1Hi13ab_odBoxOk 13 ⟨19, 21, 1, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od13_9 :
    lm1Hi13ab_odBoxOk 13 ⟨21, 23, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od13_10 :
    lm1Hi13ab_odBoxOk 13 ⟨23, 25, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od13_11 :
    lm1Hi13ab_odBoxOk 13 ⟨25, 27, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od13_12 :
    lm1Hi13ab_odBoxOk 13 ⟨27, 31, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od13_13 :
    lm1Hi13ab_odBoxOk 13 ⟨31, 35, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od13_14 :
    lm1Hi13ab_odBoxOk 13 ⟨35, 36, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi13ab_od13_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_pPos lm1Hi13ab_pNeg
      lm1Hi13ab_pPosCol lm1Hi13ab_pNegCol 2012 2018 4225 4360 4000 13
      36 1 14 1 lm1Hi13ab_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od13_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13ab_od14_0 :
    lm1Hi13ab_odBoxOk 14 ⟨30, 31, 2, 21, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od14_1 :
    lm1Hi13ab_odBoxOk 14 ⟨31, 32, 2, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od14_2 :
    lm1Hi13ab_odBoxOk 14 ⟨32, 33, 2, 20, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od14_3 :
    lm1Hi13ab_odBoxOk 14 ⟨33, 35, 2, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od14_4 :
    lm1Hi13ab_odBoxOk 14 ⟨35, 37, 2, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od14_5 :
    lm1Hi13ab_odBoxOk 14 ⟨37, 39, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od14_6 :
    lm1Hi13ab_odBoxOk 14 ⟨39, 43, 2, 17, 9, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od14_7 :
    lm1Hi13ab_odBoxOk 14 ⟨43, 47, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od14_8 :
    lm1Hi13ab_odBoxOk 14 ⟨47, 51, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od14_9 :
    lm1Hi13ab_odBoxOk 14 ⟨51, 55, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od14_10 :
    lm1Hi13ab_odBoxOk 14 ⟨55, 63, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od14_11 :
    lm1Hi13ab_odBoxOk 14 ⟨63, 71, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od14_12 :
    lm1Hi13ab_odBoxOk 14 ⟨71, 72, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi13ab_od14_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_pPos lm1Hi13ab_pNeg
      lm1Hi13ab_pPosCol lm1Hi13ab_pNegCol 2012 2018 4225 4360 4000 14
      36 1 15 1 lm1Hi13ab_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od14_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13ab_od15_0 :
    lm1Hi13ab_odBoxOk 15 ⟨32, 33, 2, 20, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od15_1 :
    lm1Hi13ab_odBoxOk 15 ⟨66, 67, 4, 20, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od15_2 :
    lm1Hi13ab_odBoxOk 15 ⟨67, 69, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od15_3 :
    lm1Hi13ab_odBoxOk 15 ⟨69, 71, 4, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od15_4 :
    lm1Hi13ab_odBoxOk 15 ⟨71, 73, 4, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od15_5 :
    lm1Hi13ab_odBoxOk 15 ⟨73, 77, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od15_6 :
    lm1Hi13ab_odBoxOk 15 ⟨77, 81, 4, 17, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od15_7 :
    lm1Hi13ab_odBoxOk 15 ⟨81, 85, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od15_8 :
    lm1Hi13ab_odBoxOk 15 ⟨85, 93, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od15_9 :
    lm1Hi13ab_odBoxOk 15 ⟨93, 101, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od15_10 :
    lm1Hi13ab_odBoxOk 15 ⟨101, 109, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od15_11 :
    lm1Hi13ab_odBoxOk 15 ⟨109, 117, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od15_12 :
    lm1Hi13ab_odBoxOk 15 ⟨117, 133, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od15_13 :
    lm1Hi13ab_odBoxOk 15 ⟨133, 144, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi13ab_od15_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_pPos lm1Hi13ab_pNeg
      lm1Hi13ab_pPosCol lm1Hi13ab_pNegCol 2012 2018 4225 4360 4000 15
      36 1 16 1 lm1Hi13ab_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od15_13 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
