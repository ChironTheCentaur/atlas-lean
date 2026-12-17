/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM210aCore

/-!
# Mixed Odd Continuum Chunk 7 for `[0.5045, 0.5060] x [1.0900, 1.09625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..14]` for `lm210a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm210a_od9_0 :
    lm210a_odBoxOk 9 ⟨20, 21, 2, 30, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm210a_od9_1 :
    lm210a_odBoxOk 9 ⟨42, 43, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od9_2 :
    lm210a_odBoxOk 9 ⟨43, 45, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od9_3 :
    lm210a_odBoxOk 9 ⟨45, 47, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od9_4 :
    lm210a_odBoxOk 9 ⟨47, 49, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od9_5 :
    lm210a_odBoxOk 9 ⟨49, 51, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od9_6 :
    lm210a_odBoxOk 9 ⟨51, 55, 4, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od9_7 :
    lm210a_odBoxOk 9 ⟨55, 59, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od9_8 :
    lm210a_odBoxOk 9 ⟨59, 63, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od9_9 :
    lm210a_odBoxOk 9 ⟨63, 67, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od9_10 :
    lm210a_odBoxOk 9 ⟨67, 71, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od9_11 :
    lm210a_odBoxOk 9 ⟨71, 75, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od9_12 :
    lm210a_odBoxOk 9 ⟨75, 79, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od9_13 :
    lm210a_odBoxOk 9 ⟨79, 87, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od9_14 :
    lm210a_odBoxOk 9 ⟨87, 95, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od9_15 :
    lm210a_odBoxOk 9 ⟨95, 103, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od9_16 :
    lm210a_odBoxOk 9 ⟨103, 111, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od9_17 :
    lm210a_odBoxOk 9 ⟨111, 119, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od9_18 :
    lm210a_odBoxOk 9 ⟨119, 127, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od9_19 :
    lm210a_odBoxOk 9 ⟨127, 135, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od9_20 :
    lm210a_odBoxOk 9 ⟨135, 151, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od9_21 :
    lm210a_odBoxOk 9 ⟨151, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm210a_od9_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210a_pPos lm210a_pNeg
      lm210a_pPosCol lm210a_pNegCol 2018 2024 4360 4385 4000 9
      40 1 10 1 lm210a_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od9_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm210a_od10_0 :
    lm210a_odBoxOk 10 ⟨44, 45, 4, 29, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm210a_od10_1 :
    lm210a_odBoxOk 10 ⟨45, 46, 4, 29, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm210a_od10_2 :
    lm210a_odBoxOk 10 ⟨46, 47, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od10_3 :
    lm210a_odBoxOk 10 ⟨47, 48, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od10_4 :
    lm210a_odBoxOk 10 ⟨48, 49, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od10_5 :
    lm210a_odBoxOk 10 ⟨49, 51, 4, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od10_6 :
    lm210a_odBoxOk 10 ⟨51, 53, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od10_7 :
    lm210a_odBoxOk 10 ⟨53, 55, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od10_8 :
    lm210a_odBoxOk 10 ⟨55, 57, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od10_9 :
    lm210a_odBoxOk 10 ⟨57, 59, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od10_10 :
    lm210a_odBoxOk 10 ⟨59, 61, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od10_11 :
    lm210a_odBoxOk 10 ⟨61, 63, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od10_12 :
    lm210a_odBoxOk 10 ⟨63, 67, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od10_13 :
    lm210a_odBoxOk 10 ⟨67, 71, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od10_14 :
    lm210a_odBoxOk 10 ⟨71, 75, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od10_15 :
    lm210a_odBoxOk 10 ⟨75, 79, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od10_16 :
    lm210a_odBoxOk 10 ⟨79, 83, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od10_17 :
    lm210a_odBoxOk 10 ⟨83, 87, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od10_18 :
    lm210a_odBoxOk 10 ⟨87, 91, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od10_19 :
    lm210a_odBoxOk 10 ⟨91, 95, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od10_20 :
    lm210a_odBoxOk 10 ⟨95, 99, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od10_21 :
    lm210a_odBoxOk 10 ⟨99, 107, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od10_22 :
    lm210a_odBoxOk 10 ⟨107, 115, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od10_23 :
    lm210a_odBoxOk 10 ⟨115, 123, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od10_24 :
    lm210a_odBoxOk 10 ⟨123, 131, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od10_25 :
    lm210a_odBoxOk 10 ⟨131, 139, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od10_26 :
    lm210a_odBoxOk 10 ⟨139, 147, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od10_27 :
    lm210a_odBoxOk 10 ⟨147, 160, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm210a_od10_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210a_pPos lm210a_pNeg
      lm210a_pPosCol lm210a_pNegCol 2018 2024 4360 4385 4000 10
      40 1 11 1 lm210a_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od10_27 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm210a_od11_0 :
    lm210a_odBoxOk 11 ⟨24, 25, 2, 28, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm210a_od11_1 :
    lm210a_odBoxOk 11 ⟨25, 26, 2, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od11_2 :
    lm210a_odBoxOk 11 ⟨26, 27, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od11_3 :
    lm210a_odBoxOk 11 ⟨27, 28, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od11_4 :
    lm210a_odBoxOk 11 ⟨14, 15, 1, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od11_5 :
    lm210a_odBoxOk 11 ⟨15, 16, 1, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od11_6 :
    lm210a_odBoxOk 11 ⟨16, 17, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od11_7 :
    lm210a_odBoxOk 11 ⟨17, 18, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od11_8 :
    lm210a_odBoxOk 11 ⟨18, 19, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od11_9 :
    lm210a_odBoxOk 11 ⟨19, 20, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od11_10 :
    lm210a_odBoxOk 11 ⟨20, 22, 1, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od11_11 :
    lm210a_odBoxOk 11 ⟨22, 24, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od11_12 :
    lm210a_odBoxOk 11 ⟨24, 26, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od11_13 :
    lm210a_odBoxOk 11 ⟨26, 28, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od11_14 :
    lm210a_odBoxOk 11 ⟨28, 30, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od11_15 :
    lm210a_odBoxOk 11 ⟨30, 32, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od11_16 :
    lm210a_odBoxOk 11 ⟨32, 34, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od11_17 :
    lm210a_odBoxOk 11 ⟨34, 38, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od11_18 :
    lm210a_odBoxOk 11 ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm210a_od11_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210a_pPos lm210a_pNeg
      lm210a_pPosCol lm210a_pNegCol 2018 2024 4360 4385 4000 11
      40 1 12 1 lm210a_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od11_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm210a_od12_0 :
    lm210a_odBoxOk 12 ⟨52, 53, 4, 27, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm210a_od12_1 :
    lm210a_odBoxOk 12 ⟨53, 54, 4, 27, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm210a_od12_2 :
    lm210a_odBoxOk 12 ⟨54, 55, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od12_3 :
    lm210a_odBoxOk 12 ⟨55, 57, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od12_4 :
    lm210a_odBoxOk 12 ⟨57, 59, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od12_5 :
    lm210a_odBoxOk 12 ⟨59, 61, 4, 26, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od12_6 :
    lm210a_odBoxOk 12 ⟨61, 63, 4, 25, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od12_7 :
    lm210a_odBoxOk 12 ⟨63, 65, 4, 25, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od12_8 :
    lm210a_odBoxOk 12 ⟨65, 67, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od12_9 :
    lm210a_odBoxOk 12 ⟨67, 69, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od12_10 :
    lm210a_odBoxOk 12 ⟨69, 73, 4, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od12_11 :
    lm210a_odBoxOk 12 ⟨73, 77, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od12_12 :
    lm210a_odBoxOk 12 ⟨77, 81, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od12_13 :
    lm210a_odBoxOk 12 ⟨81, 85, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od12_14 :
    lm210a_odBoxOk 12 ⟨85, 89, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od12_15 :
    lm210a_odBoxOk 12 ⟨89, 93, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od12_16 :
    lm210a_odBoxOk 12 ⟨93, 97, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od12_17 :
    lm210a_odBoxOk 12 ⟨97, 101, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od12_18 :
    lm210a_odBoxOk 12 ⟨101, 109, 4, 15, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od12_19 :
    lm210a_odBoxOk 12 ⟨109, 117, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od12_20 :
    lm210a_odBoxOk 12 ⟨117, 125, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od12_21 :
    lm210a_odBoxOk 12 ⟨125, 133, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od12_22 :
    lm210a_odBoxOk 12 ⟨133, 141, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od12_23 :
    lm210a_odBoxOk 12 ⟨141, 149, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od12_24 :
    lm210a_odBoxOk 12 ⟨149, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm210a_od12_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210a_pPos lm210a_pNeg
      lm210a_pPosCol lm210a_pNegCol 2018 2024 4360 4385 4000 12
      40 1 13 1 lm210a_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od12_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm210a_od13_0 :
    lm210a_odBoxOk 13 ⟨28, 29, 2, 26, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm210a_od13_1 :
    lm210a_odBoxOk 13 ⟨29, 30, 2, 26, 10, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od13_2 :
    lm210a_odBoxOk 13 ⟨30, 31, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od13_3 :
    lm210a_odBoxOk 13 ⟨31, 33, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od13_4 :
    lm210a_odBoxOk 13 ⟨33, 35, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od13_5 :
    lm210a_odBoxOk 13 ⟨35, 37, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od13_6 :
    lm210a_odBoxOk 13 ⟨37, 39, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od13_7 :
    lm210a_odBoxOk 13 ⟨39, 41, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od13_8 :
    lm210a_odBoxOk 13 ⟨41, 45, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od13_9 :
    lm210a_odBoxOk 13 ⟨45, 49, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od13_10 :
    lm210a_odBoxOk 13 ⟨49, 53, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od13_11 :
    lm210a_odBoxOk 13 ⟨53, 57, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od13_12 :
    lm210a_odBoxOk 13 ⟨57, 61, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od13_13 :
    lm210a_odBoxOk 13 ⟨61, 65, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od13_14 :
    lm210a_odBoxOk 13 ⟨65, 69, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od13_15 :
    lm210a_odBoxOk 13 ⟨69, 77, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od13_16 :
    lm210a_odBoxOk 13 ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm210a_od13_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210a_pPos lm210a_pNeg
      lm210a_pPosCol lm210a_pNegCol 2018 2024 4360 4385 4000 13
      40 1 14 1 lm210a_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od13_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm210a_od14_0 :
    lm210a_odBoxOk 14 ⟨30, 31, 2, 25, 5, 4, true⟩ = true := by
  decide +kernel
private theorem lm210a_od14_1 :
    lm210a_odBoxOk 14 ⟨62, 63, 4, 25, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od14_2 :
    lm210a_odBoxOk 14 ⟨63, 65, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od14_3 :
    lm210a_odBoxOk 14 ⟨65, 67, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od14_4 :
    lm210a_odBoxOk 14 ⟨67, 69, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od14_5 :
    lm210a_odBoxOk 14 ⟨69, 71, 4, 23, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od14_6 :
    lm210a_odBoxOk 14 ⟨71, 73, 4, 23, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od14_7 :
    lm210a_odBoxOk 14 ⟨73, 75, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od14_8 :
    lm210a_odBoxOk 14 ⟨75, 79, 4, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od14_9 :
    lm210a_odBoxOk 14 ⟨79, 83, 4, 21, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm210a_od14_10 :
    lm210a_odBoxOk 14 ⟨83, 87, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od14_11 :
    lm210a_odBoxOk 14 ⟨87, 91, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od14_12 :
    lm210a_odBoxOk 14 ⟨91, 95, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od14_13 :
    lm210a_odBoxOk 14 ⟨95, 99, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od14_14 :
    lm210a_odBoxOk 14 ⟨99, 103, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od14_15 :
    lm210a_odBoxOk 14 ⟨103, 107, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od14_16 :
    lm210a_odBoxOk 14 ⟨107, 115, 4, 14, 11, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od14_17 :
    lm210a_odBoxOk 14 ⟨115, 123, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od14_18 :
    lm210a_odBoxOk 14 ⟨123, 131, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od14_19 :
    lm210a_odBoxOk 14 ⟨131, 139, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od14_20 :
    lm210a_odBoxOk 14 ⟨139, 147, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od14_21 :
    lm210a_odBoxOk 14 ⟨294, 307, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm210a_od14_22 :
    lm210a_odBoxOk 14 ⟨307, 320, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm210a_od14_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210a_pPos lm210a_pNeg
      lm210a_pPosCol lm210a_pNegCol 2018 2024 4360 4385 4000 14
      40 1 15 1 lm210a_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm210a_od14_22 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
