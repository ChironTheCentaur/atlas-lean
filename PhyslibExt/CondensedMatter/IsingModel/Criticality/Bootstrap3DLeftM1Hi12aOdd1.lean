/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12aCore

/-!
# Mixed Odd Continuum Chunk 1 for `[0.5030, 0.5060] x [1.0000, 1.0225]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..16]` for `lm1Hi12a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi12a_od7_0 :
    lm1Hi12a_odBoxOk 7 ⟨32, 33, 4, 28, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od7_1 :
    lm1Hi12a_odBoxOk 7 ⟨33, 34, 4, 28, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od7_2 :
    lm1Hi12a_odBoxOk 7 ⟨68, 69, 8, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od7_3 :
    lm1Hi12a_odBoxOk 7 ⟨69, 71, 8, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od7_4 :
    lm1Hi12a_odBoxOk 7 ⟨71, 73, 8, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od7_5 :
    lm1Hi12a_odBoxOk 7 ⟨73, 75, 8, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od7_6 :
    lm1Hi12a_odBoxOk 7 ⟨75, 79, 8, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od7_7 :
    lm1Hi12a_odBoxOk 7 ⟨79, 83, 8, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od7_8 :
    lm1Hi12a_odBoxOk 7 ⟨83, 87, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od7_9 :
    lm1Hi12a_odBoxOk 7 ⟨87, 95, 8, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od7_10 :
    lm1Hi12a_odBoxOk 7 ⟨95, 103, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od7_11 :
    lm1Hi12a_odBoxOk 7 ⟨103, 111, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od7_12 :
    lm1Hi12a_odBoxOk 7 ⟨111, 127, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od7_13 :
    lm1Hi12a_odBoxOk 7 ⟨127, 143, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od7_14 :
    lm1Hi12a_odBoxOk 7 ⟨143, 159, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od7_15 :
    lm1Hi12a_odBoxOk 7 ⟨159, 175, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od7_16 :
    lm1Hi12a_odBoxOk 7 ⟨175, 191, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od7_17 :
    lm1Hi12a_odBoxOk 7 ⟨191, 223, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od7_18 :
    lm1Hi12a_odBoxOk 7 ⟨223, 255, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od7_19 :
    lm1Hi12a_odBoxOk 7 ⟨255, 287, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od7_20 :
    lm1Hi12a_odBoxOk 7 ⟨287, 288, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi12a_od7_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12a_pPos lm1Hi12a_pNeg
      lm1Hi12a_pPosCol lm1Hi12a_pNegCol 1006 1012 2000 2045 2000 7
      36 1 8 1 lm1Hi12a_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od7_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi12a_od8_0 :
    lm1Hi12a_odBoxOk 8 ⟨18, 19, 2, 27, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od8_1 :
    lm1Hi12a_odBoxOk 8 ⟨38, 39, 4, 27, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od8_2 :
    lm1Hi12a_odBoxOk 8 ⟨39, 41, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od8_3 :
    lm1Hi12a_odBoxOk 8 ⟨41, 43, 4, 26, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od8_4 :
    lm1Hi12a_odBoxOk 8 ⟨43, 45, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od8_5 :
    lm1Hi12a_odBoxOk 8 ⟨45, 49, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od8_6 :
    lm1Hi12a_odBoxOk 8 ⟨49, 53, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od8_7 :
    lm1Hi12a_odBoxOk 8 ⟨53, 57, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od8_8 :
    lm1Hi12a_odBoxOk 8 ⟨57, 61, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od8_9 :
    lm1Hi12a_odBoxOk 8 ⟨61, 65, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od8_10 :
    lm1Hi12a_odBoxOk 8 ⟨65, 73, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od8_11 :
    lm1Hi12a_odBoxOk 8 ⟨73, 81, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od8_12 :
    lm1Hi12a_odBoxOk 8 ⟨81, 89, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od8_13 :
    lm1Hi12a_odBoxOk 8 ⟨89, 97, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od8_14 :
    lm1Hi12a_odBoxOk 8 ⟨97, 105, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od8_15 :
    lm1Hi12a_odBoxOk 8 ⟨105, 121, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od8_16 :
    lm1Hi12a_odBoxOk 8 ⟨121, 137, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od8_17 :
    lm1Hi12a_odBoxOk 8 ⟨137, 144, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi12a_od8_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12a_pPos lm1Hi12a_pNeg
      lm1Hi12a_pPosCol lm1Hi12a_pNegCol 1006 1012 2000 2045 2000 8
      36 1 9 1 lm1Hi12a_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od8_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi12a_od9_0 :
    lm1Hi12a_odBoxOk 9 ⟨40, 41, 4, 26, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od9_1 :
    lm1Hi12a_odBoxOk 9 ⟨41, 42, 4, 26, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od9_2 :
    lm1Hi12a_odBoxOk 9 ⟨42, 43, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od9_3 :
    lm1Hi12a_odBoxOk 9 ⟨43, 44, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od9_4 :
    lm1Hi12a_odBoxOk 9 ⟨44, 45, 4, 25, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od9_5 :
    lm1Hi12a_odBoxOk 9 ⟨45, 47, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od9_6 :
    lm1Hi12a_odBoxOk 9 ⟨47, 49, 4, 25, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od9_7 :
    lm1Hi12a_odBoxOk 9 ⟨49, 53, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od9_8 :
    lm1Hi12a_odBoxOk 9 ⟨53, 57, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od9_9 :
    lm1Hi12a_odBoxOk 9 ⟨57, 61, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od9_10 :
    lm1Hi12a_odBoxOk 9 ⟨61, 69, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od9_11 :
    lm1Hi12a_odBoxOk 9 ⟨69, 77, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od9_12 :
    lm1Hi12a_odBoxOk 9 ⟨77, 85, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od9_13 :
    lm1Hi12a_odBoxOk 9 ⟨85, 93, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od9_14 :
    lm1Hi12a_odBoxOk 9 ⟨93, 101, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od9_15 :
    lm1Hi12a_odBoxOk 9 ⟨101, 117, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od9_16 :
    lm1Hi12a_odBoxOk 9 ⟨117, 133, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od9_17 :
    lm1Hi12a_odBoxOk 9 ⟨133, 144, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi12a_od9_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12a_pPos lm1Hi12a_pNeg
      lm1Hi12a_pPosCol lm1Hi12a_pNegCol 1006 1012 2000 2045 2000 9
      36 1 10 1 lm1Hi12a_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od9_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi12a_od10_0 :
    lm1Hi12a_odBoxOk 10 ⟨22, 23, 2, 25, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od10_1 :
    lm1Hi12a_odBoxOk 10 ⟨46, 47, 4, 25, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od10_2 :
    lm1Hi12a_odBoxOk 10 ⟨47, 49, 4, 25, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od10_3 :
    lm1Hi12a_odBoxOk 10 ⟨49, 51, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od10_4 :
    lm1Hi12a_odBoxOk 10 ⟨51, 55, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od10_5 :
    lm1Hi12a_odBoxOk 10 ⟨55, 59, 4, 23, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od10_6 :
    lm1Hi12a_odBoxOk 10 ⟨59, 63, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od10_7 :
    lm1Hi12a_odBoxOk 10 ⟨63, 67, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od10_8 :
    lm1Hi12a_odBoxOk 10 ⟨67, 71, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od10_9 :
    lm1Hi12a_odBoxOk 10 ⟨71, 79, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od10_10 :
    lm1Hi12a_odBoxOk 10 ⟨79, 87, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od10_11 :
    lm1Hi12a_odBoxOk 10 ⟨87, 95, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od10_12 :
    lm1Hi12a_odBoxOk 10 ⟨95, 103, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od10_13 :
    lm1Hi12a_odBoxOk 10 ⟨103, 111, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od10_14 :
    lm1Hi12a_odBoxOk 10 ⟨111, 127, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od10_15 :
    lm1Hi12a_odBoxOk 10 ⟨127, 143, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od10_16 :
    lm1Hi12a_odBoxOk 10 ⟨143, 144, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi12a_od10_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12a_pPos lm1Hi12a_pNeg
      lm1Hi12a_pPosCol lm1Hi12a_pNegCol 1006 1012 2000 2045 2000 10
      36 1 11 1 lm1Hi12a_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od10_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi12a_od11_0 :
    lm1Hi12a_odBoxOk 11 ⟨48, 49, 4, 24, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od11_1 :
    lm1Hi12a_odBoxOk 11 ⟨49, 50, 4, 24, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od11_2 :
    lm1Hi12a_odBoxOk 11 ⟨50, 51, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od11_3 :
    lm1Hi12a_odBoxOk 11 ⟨51, 52, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od11_4 :
    lm1Hi12a_odBoxOk 11 ⟨26, 27, 2, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od11_5 :
    lm1Hi12a_odBoxOk 11 ⟨27, 28, 2, 23, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od11_6 :
    lm1Hi12a_odBoxOk 11 ⟨28, 29, 2, 22, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od11_7 :
    lm1Hi12a_odBoxOk 11 ⟨29, 31, 2, 22, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od11_8 :
    lm1Hi12a_odBoxOk 11 ⟨31, 33, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od11_9 :
    lm1Hi12a_odBoxOk 11 ⟨33, 35, 2, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od11_10 :
    lm1Hi12a_odBoxOk 11 ⟨35, 39, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od11_11 :
    lm1Hi12a_odBoxOk 11 ⟨39, 43, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od11_12 :
    lm1Hi12a_odBoxOk 11 ⟨43, 47, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od11_13 :
    lm1Hi12a_odBoxOk 11 ⟨47, 51, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od11_14 :
    lm1Hi12a_odBoxOk 11 ⟨51, 59, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od11_15 :
    lm1Hi12a_odBoxOk 11 ⟨59, 67, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od11_16 :
    lm1Hi12a_odBoxOk 11 ⟨67, 72, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi12a_od11_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12a_pPos lm1Hi12a_pNeg
      lm1Hi12a_pPosCol lm1Hi12a_pNegCol 1006 1012 2000 2045 2000 11
      36 1 12 1 lm1Hi12a_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od11_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi12a_od12_0 :
    lm1Hi12a_odBoxOk 12 ⟨26, 27, 2, 23, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od12_1 :
    lm1Hi12a_odBoxOk 12 ⟨27, 28, 2, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od12_2 :
    lm1Hi12a_odBoxOk 12 ⟨28, 29, 2, 22, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od12_3 :
    lm1Hi12a_odBoxOk 12 ⟨29, 30, 2, 22, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od12_4 :
    lm1Hi12a_odBoxOk 12 ⟨15, 16, 1, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od12_5 :
    lm1Hi12a_odBoxOk 12 ⟨16, 17, 1, 20, 10, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od12_6 :
    lm1Hi12a_odBoxOk 12 ⟨17, 18, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od12_7 :
    lm1Hi12a_odBoxOk 12 ⟨18, 19, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od12_8 :
    lm1Hi12a_odBoxOk 12 ⟨19, 21, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od12_9 :
    lm1Hi12a_odBoxOk 12 ⟨21, 23, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od12_10 :
    lm1Hi12a_odBoxOk 12 ⟨23, 25, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od12_11 :
    lm1Hi12a_odBoxOk 12 ⟨25, 27, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od12_12 :
    lm1Hi12a_odBoxOk 12 ⟨27, 29, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od12_13 :
    lm1Hi12a_odBoxOk 12 ⟨29, 33, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od12_14 :
    lm1Hi12a_odBoxOk 12 ⟨33, 36, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi12a_od12_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12a_pPos lm1Hi12a_pNeg
      lm1Hi12a_pPosCol lm1Hi12a_pNegCol 1006 1012 2000 2045 2000 12
      36 1 13 1 lm1Hi12a_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od12_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi12a_od13_0 :
    lm1Hi12a_odBoxOk 13 ⟨56, 57, 4, 22, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od13_1 :
    lm1Hi12a_odBoxOk 13 ⟨57, 59, 4, 22, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od13_2 :
    lm1Hi12a_odBoxOk 13 ⟨59, 60, 4, 22, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od13_3 :
    lm1Hi12a_odBoxOk 13 ⟨30, 31, 2, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od13_4 :
    lm1Hi12a_odBoxOk 13 ⟨31, 32, 2, 21, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od13_5 :
    lm1Hi12a_odBoxOk 13 ⟨16, 17, 1, 20, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od13_6 :
    lm1Hi12a_odBoxOk 13 ⟨17, 18, 1, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od13_7 :
    lm1Hi12a_odBoxOk 13 ⟨18, 19, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od13_8 :
    lm1Hi12a_odBoxOk 13 ⟨19, 21, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od13_9 :
    lm1Hi12a_odBoxOk 13 ⟨21, 23, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od13_10 :
    lm1Hi12a_odBoxOk 13 ⟨23, 25, 1, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od13_11 :
    lm1Hi12a_odBoxOk 13 ⟨25, 27, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od13_12 :
    lm1Hi12a_odBoxOk 13 ⟨27, 31, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od13_13 :
    lm1Hi12a_odBoxOk 13 ⟨31, 35, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od13_14 :
    lm1Hi12a_odBoxOk 13 ⟨35, 36, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi12a_od13_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12a_pPos lm1Hi12a_pNeg
      lm1Hi12a_pPosCol lm1Hi12a_pNegCol 1006 1012 2000 2045 2000 13
      36 1 14 1 lm1Hi12a_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od13_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi12a_od14_0 :
    lm1Hi12a_odBoxOk 14 ⟨30, 31, 2, 21, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od14_1 :
    lm1Hi12a_odBoxOk 14 ⟨31, 32, 2, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od14_2 :
    lm1Hi12a_odBoxOk 14 ⟨32, 33, 2, 20, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od14_3 :
    lm1Hi12a_odBoxOk 14 ⟨33, 35, 2, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od14_4 :
    lm1Hi12a_odBoxOk 14 ⟨35, 37, 2, 19, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od14_5 :
    lm1Hi12a_odBoxOk 14 ⟨37, 39, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od14_6 :
    lm1Hi12a_odBoxOk 14 ⟨39, 41, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od14_7 :
    lm1Hi12a_odBoxOk 14 ⟨41, 45, 2, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od14_8 :
    lm1Hi12a_odBoxOk 14 ⟨45, 49, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od14_9 :
    lm1Hi12a_odBoxOk 14 ⟨49, 53, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od14_10 :
    lm1Hi12a_odBoxOk 14 ⟨53, 57, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od14_11 :
    lm1Hi12a_odBoxOk 14 ⟨57, 65, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od14_12 :
    lm1Hi12a_odBoxOk 14 ⟨65, 72, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi12a_od14_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12a_pPos lm1Hi12a_pNeg
      lm1Hi12a_pPosCol lm1Hi12a_pNegCol 1006 1012 2000 2045 2000 14
      36 1 15 1 lm1Hi12a_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od14_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi12a_od15_0 :
    lm1Hi12a_odBoxOk 15 ⟨32, 33, 2, 20, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od15_1 :
    lm1Hi12a_odBoxOk 15 ⟨66, 67, 4, 20, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od15_2 :
    lm1Hi12a_odBoxOk 15 ⟨67, 69, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od15_3 :
    lm1Hi12a_odBoxOk 15 ⟨69, 71, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od15_4 :
    lm1Hi12a_odBoxOk 15 ⟨71, 73, 4, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od15_5 :
    lm1Hi12a_odBoxOk 15 ⟨73, 77, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od15_6 :
    lm1Hi12a_odBoxOk 15 ⟨77, 81, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od15_7 :
    lm1Hi12a_odBoxOk 15 ⟨81, 85, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od15_8 :
    lm1Hi12a_odBoxOk 15 ⟨85, 93, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od15_9 :
    lm1Hi12a_odBoxOk 15 ⟨93, 101, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od15_10 :
    lm1Hi12a_odBoxOk 15 ⟨101, 109, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od15_11 :
    lm1Hi12a_odBoxOk 15 ⟨109, 117, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od15_12 :
    lm1Hi12a_odBoxOk 15 ⟨117, 133, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od15_13 :
    lm1Hi12a_odBoxOk 15 ⟨133, 144, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi12a_od15_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12a_pPos lm1Hi12a_pNeg
      lm1Hi12a_pPosCol lm1Hi12a_pNegCol 1006 1012 2000 2045 2000 15
      36 1 16 1 lm1Hi12a_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od15_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi12a_od16_0 :
    lm1Hi12a_odBoxOk 16 ⟨34, 35, 2, 19, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od16_1 :
    lm1Hi12a_odBoxOk 16 ⟨35, 36, 2, 19, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od16_2 :
    lm1Hi12a_odBoxOk 16 ⟨36, 37, 2, 18, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od16_3 :
    lm1Hi12a_odBoxOk 16 ⟨37, 39, 2, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od16_4 :
    lm1Hi12a_odBoxOk 16 ⟨39, 41, 2, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od16_5 :
    lm1Hi12a_odBoxOk 16 ⟨41, 43, 2, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od16_6 :
    lm1Hi12a_odBoxOk 16 ⟨43, 45, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od16_7 :
    lm1Hi12a_odBoxOk 16 ⟨45, 49, 2, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od16_8 :
    lm1Hi12a_odBoxOk 16 ⟨49, 53, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od16_9 :
    lm1Hi12a_odBoxOk 16 ⟨53, 57, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od16_10 :
    lm1Hi12a_odBoxOk 16 ⟨57, 61, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od16_11 :
    lm1Hi12a_odBoxOk 16 ⟨61, 69, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od16_12 :
    lm1Hi12a_odBoxOk 16 ⟨69, 72, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi12a_od16_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12a_pPos lm1Hi12a_pNeg
      lm1Hi12a_pPosCol lm1Hi12a_pNegCol 1006 1012 2000 2045 2000 16
      36 1 17 1 lm1Hi12a_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od16_12 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
