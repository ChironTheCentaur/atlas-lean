/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi02Core

/-!
# Mixed Odd Continuum Chunk 1 for `[0.5000, 0.5030] x [1.0000, 1.0450]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..12]` for `lm1Hi02` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi02_od5_0 :
    lm1Hi02_odBoxOk 5 ⟨24, 25, 4, 34, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od5_1 :
    lm1Hi02_odBoxOk 5 ⟨25, 26, 4, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od5_2 :
    lm1Hi02_odBoxOk 5 ⟨52, 53, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od5_3 :
    lm1Hi02_odBoxOk 5 ⟨53, 54, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od5_4 :
    lm1Hi02_odBoxOk 5 ⟨54, 55, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od5_5 :
    lm1Hi02_odBoxOk 5 ⟨55, 56, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od5_6 :
    lm1Hi02_odBoxOk 5 ⟨28, 29, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od5_7 :
    lm1Hi02_odBoxOk 5 ⟨29, 30, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od5_8 :
    lm1Hi02_odBoxOk 5 ⟨15, 16, 2, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od5_9 :
    lm1Hi02_odBoxOk 5 ⟨16, 17, 2, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od5_10 :
    lm1Hi02_odBoxOk 5 ⟨17, 18, 2, 32, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od5_11 :
    lm1Hi02_odBoxOk 5 ⟨9, 10, 1, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od5_12 :
    lm1Hi02_odBoxOk 5 ⟨10, 11, 1, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od5_13 :
    lm1Hi02_odBoxOk 5 ⟨11, 12, 1, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od5_14 :
    lm1Hi02_odBoxOk 5 ⟨12, 13, 1, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od5_15 :
    lm1Hi02_odBoxOk 5 ⟨13, 15, 1, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od5_16 :
    lm1Hi02_odBoxOk 5 ⟨15, 17, 1, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od5_17 :
    lm1Hi02_odBoxOk 5 ⟨17, 19, 1, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od5_18 :
    lm1Hi02_odBoxOk 5 ⟨19, 21, 1, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od5_19 :
    lm1Hi02_odBoxOk 5 ⟨21, 23, 1, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od5_20 :
    lm1Hi02_odBoxOk 5 ⟨23, 27, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od5_21 :
    lm1Hi02_odBoxOk 5 ⟨27, 31, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od5_22 :
    lm1Hi02_odBoxOk 5 ⟨31, 35, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od5_23 :
    lm1Hi02_odBoxOk 5 ⟨35, 39, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od5_24 :
    lm1Hi02_odBoxOk 5 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi02_od5_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi02_pPos lm1Hi02_pNeg
      lm1Hi02_pPosCol lm1Hi02_pNegCol 500 503 1000 1045 1000 5
      40 1 6 1 lm1Hi02_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od5_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi02_od6_0 :
    lm1Hi02_odBoxOk 6 ⟨14, 15, 2, 33, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od6_1 :
    lm1Hi02_odBoxOk 6 ⟨30, 31, 4, 33, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od6_2 :
    lm1Hi02_odBoxOk 6 ⟨31, 33, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od6_3 :
    lm1Hi02_odBoxOk 6 ⟨33, 35, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od6_4 :
    lm1Hi02_odBoxOk 6 ⟨35, 37, 4, 32, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od6_5 :
    lm1Hi02_odBoxOk 6 ⟨37, 39, 4, 31, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od6_6 :
    lm1Hi02_odBoxOk 6 ⟨39, 43, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od6_7 :
    lm1Hi02_odBoxOk 6 ⟨43, 47, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od6_8 :
    lm1Hi02_odBoxOk 6 ⟨47, 51, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od6_9 :
    lm1Hi02_odBoxOk 6 ⟨51, 55, 4, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od6_10 :
    lm1Hi02_odBoxOk 6 ⟨55, 59, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od6_11 :
    lm1Hi02_odBoxOk 6 ⟨59, 67, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od6_12 :
    lm1Hi02_odBoxOk 6 ⟨67, 75, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od6_13 :
    lm1Hi02_odBoxOk 6 ⟨75, 83, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od6_14 :
    lm1Hi02_odBoxOk 6 ⟨83, 91, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od6_15 :
    lm1Hi02_odBoxOk 6 ⟨91, 99, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od6_16 :
    lm1Hi02_odBoxOk 6 ⟨99, 115, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od6_17 :
    lm1Hi02_odBoxOk 6 ⟨115, 131, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od6_18 :
    lm1Hi02_odBoxOk 6 ⟨131, 147, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od6_19 :
    lm1Hi02_odBoxOk 6 ⟨147, 160, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi02_od6_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi02_pPos lm1Hi02_pNeg
      lm1Hi02_pPosCol lm1Hi02_pNegCol 500 503 1000 1045 1000 6
      40 1 7 1 lm1Hi02_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od6_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi02_od7_0 :
    lm1Hi02_odBoxOk 7 ⟨32, 33, 4, 32, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od7_1 :
    lm1Hi02_odBoxOk 7 ⟨33, 34, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od7_2 :
    lm1Hi02_odBoxOk 7 ⟨68, 69, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od7_3 :
    lm1Hi02_odBoxOk 7 ⟨69, 71, 8, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od7_4 :
    lm1Hi02_odBoxOk 7 ⟨71, 73, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od7_5 :
    lm1Hi02_odBoxOk 7 ⟨73, 75, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od7_6 :
    lm1Hi02_odBoxOk 7 ⟨75, 79, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od7_7 :
    lm1Hi02_odBoxOk 7 ⟨79, 83, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od7_8 :
    lm1Hi02_odBoxOk 7 ⟨83, 87, 8, 30, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od7_9 :
    lm1Hi02_odBoxOk 7 ⟨87, 95, 8, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od7_10 :
    lm1Hi02_odBoxOk 7 ⟨95, 103, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od7_11 :
    lm1Hi02_odBoxOk 7 ⟨103, 111, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od7_12 :
    lm1Hi02_odBoxOk 7 ⟨111, 127, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od7_13 :
    lm1Hi02_odBoxOk 7 ⟨127, 143, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od7_14 :
    lm1Hi02_odBoxOk 7 ⟨143, 159, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od7_15 :
    lm1Hi02_odBoxOk 7 ⟨159, 175, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od7_16 :
    lm1Hi02_odBoxOk 7 ⟨175, 191, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od7_17 :
    lm1Hi02_odBoxOk 7 ⟨191, 223, 8, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od7_18 :
    lm1Hi02_odBoxOk 7 ⟨223, 255, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od7_19 :
    lm1Hi02_odBoxOk 7 ⟨255, 287, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od7_20 :
    lm1Hi02_odBoxOk 7 ⟨287, 319, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od7_21 :
    lm1Hi02_odBoxOk 7 ⟨319, 320, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi02_od7_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi02_pPos lm1Hi02_pNeg
      lm1Hi02_pPosCol lm1Hi02_pNegCol 500 503 1000 1045 1000 7
      40 1 8 1 lm1Hi02_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od7_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi02_od8_0 :
    lm1Hi02_odBoxOk 8 ⟨18, 19, 2, 31, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od8_1 :
    lm1Hi02_odBoxOk 8 ⟨38, 39, 4, 31, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od8_2 :
    lm1Hi02_odBoxOk 8 ⟨39, 41, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od8_3 :
    lm1Hi02_odBoxOk 8 ⟨41, 43, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od8_4 :
    lm1Hi02_odBoxOk 8 ⟨43, 45, 4, 30, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od8_5 :
    lm1Hi02_odBoxOk 8 ⟨45, 49, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od8_6 :
    lm1Hi02_odBoxOk 8 ⟨49, 53, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od8_7 :
    lm1Hi02_odBoxOk 8 ⟨53, 57, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od8_8 :
    lm1Hi02_odBoxOk 8 ⟨57, 61, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od8_9 :
    lm1Hi02_odBoxOk 8 ⟨61, 65, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od8_10 :
    lm1Hi02_odBoxOk 8 ⟨65, 73, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od8_11 :
    lm1Hi02_odBoxOk 8 ⟨73, 81, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od8_12 :
    lm1Hi02_odBoxOk 8 ⟨81, 89, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od8_13 :
    lm1Hi02_odBoxOk 8 ⟨89, 97, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od8_14 :
    lm1Hi02_odBoxOk 8 ⟨97, 105, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od8_15 :
    lm1Hi02_odBoxOk 8 ⟨105, 121, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od8_16 :
    lm1Hi02_odBoxOk 8 ⟨121, 137, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od8_17 :
    lm1Hi02_odBoxOk 8 ⟨137, 153, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od8_18 :
    lm1Hi02_odBoxOk 8 ⟨153, 160, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi02_od8_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi02_pPos lm1Hi02_pNeg
      lm1Hi02_pPosCol lm1Hi02_pNegCol 500 503 1000 1045 1000 8
      40 1 9 1 lm1Hi02_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od8_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi02_od9_0 :
    lm1Hi02_odBoxOk 9 ⟨40, 41, 4, 30, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od9_1 :
    lm1Hi02_odBoxOk 9 ⟨41, 42, 4, 30, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od9_2 :
    lm1Hi02_odBoxOk 9 ⟨42, 43, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od9_3 :
    lm1Hi02_odBoxOk 9 ⟨43, 44, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od9_4 :
    lm1Hi02_odBoxOk 9 ⟨44, 45, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od9_5 :
    lm1Hi02_odBoxOk 9 ⟨45, 47, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od9_6 :
    lm1Hi02_odBoxOk 9 ⟨47, 49, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od9_7 :
    lm1Hi02_odBoxOk 9 ⟨49, 51, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od9_8 :
    lm1Hi02_odBoxOk 9 ⟨51, 55, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od9_9 :
    lm1Hi02_odBoxOk 9 ⟨55, 59, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od9_10 :
    lm1Hi02_odBoxOk 9 ⟨59, 63, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od9_11 :
    lm1Hi02_odBoxOk 9 ⟨63, 71, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od9_12 :
    lm1Hi02_odBoxOk 9 ⟨71, 79, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od9_13 :
    lm1Hi02_odBoxOk 9 ⟨79, 87, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od9_14 :
    lm1Hi02_odBoxOk 9 ⟨87, 95, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od9_15 :
    lm1Hi02_odBoxOk 9 ⟨95, 111, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od9_16 :
    lm1Hi02_odBoxOk 9 ⟨111, 127, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od9_17 :
    lm1Hi02_odBoxOk 9 ⟨127, 143, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od9_18 :
    lm1Hi02_odBoxOk 9 ⟨143, 159, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od9_19 :
    lm1Hi02_odBoxOk 9 ⟨159, 160, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi02_od9_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi02_pPos lm1Hi02_pNeg
      lm1Hi02_pPosCol lm1Hi02_pNegCol 500 503 1000 1045 1000 9
      40 1 10 1 lm1Hi02_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od9_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi02_od10_0 :
    lm1Hi02_odBoxOk 10 ⟨22, 23, 2, 29, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od10_1 :
    lm1Hi02_odBoxOk 10 ⟨46, 47, 4, 29, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od10_2 :
    lm1Hi02_odBoxOk 10 ⟨47, 49, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od10_3 :
    lm1Hi02_odBoxOk 10 ⟨49, 51, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od10_4 :
    lm1Hi02_odBoxOk 10 ⟨51, 55, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od10_5 :
    lm1Hi02_odBoxOk 10 ⟨55, 59, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od10_6 :
    lm1Hi02_odBoxOk 10 ⟨59, 63, 4, 26, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od10_7 :
    lm1Hi02_odBoxOk 10 ⟨63, 67, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od10_8 :
    lm1Hi02_odBoxOk 10 ⟨67, 71, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od10_9 :
    lm1Hi02_odBoxOk 10 ⟨71, 79, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od10_10 :
    lm1Hi02_odBoxOk 10 ⟨79, 87, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od10_11 :
    lm1Hi02_odBoxOk 10 ⟨87, 95, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od10_12 :
    lm1Hi02_odBoxOk 10 ⟨95, 103, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od10_13 :
    lm1Hi02_odBoxOk 10 ⟨103, 111, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od10_14 :
    lm1Hi02_odBoxOk 10 ⟨111, 127, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od10_15 :
    lm1Hi02_odBoxOk 10 ⟨127, 143, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od10_16 :
    lm1Hi02_odBoxOk 10 ⟨143, 159, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od10_17 :
    lm1Hi02_odBoxOk 10 ⟨159, 160, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi02_od10_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi02_pPos lm1Hi02_pNeg
      lm1Hi02_pPosCol lm1Hi02_pNegCol 500 503 1000 1045 1000 10
      40 1 11 1 lm1Hi02_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od10_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi02_od11_0 :
    lm1Hi02_odBoxOk 11 ⟨48, 49, 4, 28, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od11_1 :
    lm1Hi02_odBoxOk 11 ⟨49, 50, 4, 28, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od11_2 :
    lm1Hi02_odBoxOk 11 ⟨50, 51, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od11_3 :
    lm1Hi02_odBoxOk 11 ⟨51, 52, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od11_4 :
    lm1Hi02_odBoxOk 11 ⟨26, 27, 2, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od11_5 :
    lm1Hi02_odBoxOk 11 ⟨27, 28, 2, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od11_6 :
    lm1Hi02_odBoxOk 11 ⟨28, 29, 2, 26, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od11_7 :
    lm1Hi02_odBoxOk 11 ⟨29, 31, 2, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od11_8 :
    lm1Hi02_odBoxOk 11 ⟨31, 33, 2, 25, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od11_9 :
    lm1Hi02_odBoxOk 11 ⟨33, 35, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od11_10 :
    lm1Hi02_odBoxOk 11 ⟨35, 39, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od11_11 :
    lm1Hi02_odBoxOk 11 ⟨39, 43, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od11_12 :
    lm1Hi02_odBoxOk 11 ⟨43, 47, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od11_13 :
    lm1Hi02_odBoxOk 11 ⟨47, 51, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od11_14 :
    lm1Hi02_odBoxOk 11 ⟨51, 59, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od11_15 :
    lm1Hi02_odBoxOk 11 ⟨59, 67, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od11_16 :
    lm1Hi02_odBoxOk 11 ⟨67, 75, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od11_17 :
    lm1Hi02_odBoxOk 11 ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi02_od11_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi02_pPos lm1Hi02_pNeg
      lm1Hi02_pPosCol lm1Hi02_pNegCol 500 503 1000 1045 1000 11
      40 1 12 1 lm1Hi02_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od11_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi02_od12_0 :
    lm1Hi02_odBoxOk 12 ⟨26, 27, 2, 27, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od12_1 :
    lm1Hi02_odBoxOk 12 ⟨27, 28, 2, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od12_2 :
    lm1Hi02_odBoxOk 12 ⟨28, 29, 2, 26, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od12_3 :
    lm1Hi02_odBoxOk 12 ⟨29, 30, 2, 26, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od12_4 :
    lm1Hi02_odBoxOk 12 ⟨15, 16, 1, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od12_5 :
    lm1Hi02_odBoxOk 12 ⟨16, 17, 1, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od12_6 :
    lm1Hi02_odBoxOk 12 ⟨17, 18, 1, 23, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od12_7 :
    lm1Hi02_odBoxOk 12 ⟨18, 19, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od12_8 :
    lm1Hi02_odBoxOk 12 ⟨19, 21, 1, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od12_9 :
    lm1Hi02_odBoxOk 12 ⟨21, 23, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od12_10 :
    lm1Hi02_odBoxOk 12 ⟨23, 25, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od12_11 :
    lm1Hi02_odBoxOk 12 ⟨25, 27, 1, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od12_12 :
    lm1Hi02_odBoxOk 12 ⟨27, 29, 1, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od12_13 :
    lm1Hi02_odBoxOk 12 ⟨29, 33, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od12_14 :
    lm1Hi02_odBoxOk 12 ⟨33, 37, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi02_od12_15 :
    lm1Hi02_odBoxOk 12 ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi02_od12_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi02_pPos lm1Hi02_pNeg
      lm1Hi02_pPosCol lm1Hi02_pNegCol 500 503 1000 1045 1000 12
      40 1 13 1 lm1Hi02_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_od12_15 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
