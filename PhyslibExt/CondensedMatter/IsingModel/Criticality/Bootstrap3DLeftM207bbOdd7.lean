/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM207bbCore

/-!
# Mixed Odd Continuum Chunk 7 for `[0.5030, 0.5045] x [1.186875, 1.1900]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..16]` for `lm207bb` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm207bb_od9_0 :
    lm207bb_odBoxOk 9 ⟨20, 21, 2, 30, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od9_1 :
    lm207bb_odBoxOk 9 ⟨42, 43, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od9_2 :
    lm207bb_odBoxOk 9 ⟨43, 45, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od9_3 :
    lm207bb_odBoxOk 9 ⟨45, 47, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od9_4 :
    lm207bb_odBoxOk 9 ⟨47, 49, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od9_5 :
    lm207bb_odBoxOk 9 ⟨49, 51, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od9_6 :
    lm207bb_odBoxOk 9 ⟨51, 53, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od9_7 :
    lm207bb_odBoxOk 9 ⟨53, 57, 4, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od9_8 :
    lm207bb_odBoxOk 9 ⟨57, 61, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od9_9 :
    lm207bb_odBoxOk 9 ⟨61, 65, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od9_10 :
    lm207bb_odBoxOk 9 ⟨65, 69, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od9_11 :
    lm207bb_odBoxOk 9 ⟨69, 73, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od9_12 :
    lm207bb_odBoxOk 9 ⟨73, 77, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od9_13 :
    lm207bb_odBoxOk 9 ⟨77, 81, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od9_14 :
    lm207bb_odBoxOk 9 ⟨81, 89, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od9_15 :
    lm207bb_odBoxOk 9 ⟨89, 97, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od9_16 :
    lm207bb_odBoxOk 9 ⟨97, 105, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od9_17 :
    lm207bb_odBoxOk 9 ⟨105, 113, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od9_18 :
    lm207bb_odBoxOk 9 ⟨113, 121, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od9_19 :
    lm207bb_odBoxOk 9 ⟨121, 129, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od9_20 :
    lm207bb_odBoxOk 9 ⟨129, 137, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od9_21 :
    lm207bb_odBoxOk 9 ⟨137, 153, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od9_22 :
    lm207bb_odBoxOk 9 ⟨153, 160, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm207bb_od9_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_pPos lm207bb_pNeg
      lm207bb_pPosCol lm207bb_pNegCol 4024 4036 9495 9520 8000 9
      40 1 10 1 lm207bb_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od9_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm207bb_od10_0 :
    lm207bb_odBoxOk 10 ⟨44, 45, 4, 29, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od10_1 :
    lm207bb_odBoxOk 10 ⟨45, 46, 4, 29, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od10_2 :
    lm207bb_odBoxOk 10 ⟨46, 47, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od10_3 :
    lm207bb_odBoxOk 10 ⟨47, 48, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od10_4 :
    lm207bb_odBoxOk 10 ⟨48, 49, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od10_5 :
    lm207bb_odBoxOk 10 ⟨49, 50, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od10_6 :
    lm207bb_odBoxOk 10 ⟨25, 26, 2, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od10_7 :
    lm207bb_odBoxOk 10 ⟨26, 27, 2, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od10_8 :
    lm207bb_odBoxOk 10 ⟨27, 28, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od10_9 :
    lm207bb_odBoxOk 10 ⟨28, 29, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od10_10 :
    lm207bb_odBoxOk 10 ⟨29, 30, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od10_11 :
    lm207bb_odBoxOk 10 ⟨30, 31, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od10_12 :
    lm207bb_odBoxOk 10 ⟨31, 32, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od10_13 :
    lm207bb_odBoxOk 10 ⟨16, 17, 1, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od10_14 :
    lm207bb_odBoxOk 10 ⟨17, 18, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od10_15 :
    lm207bb_odBoxOk 10 ⟨18, 19, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od10_16 :
    lm207bb_odBoxOk 10 ⟨19, 20, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od10_17 :
    lm207bb_odBoxOk 10 ⟨20, 21, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od10_18 :
    lm207bb_odBoxOk 10 ⟨21, 22, 1, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od10_19 :
    lm207bb_odBoxOk 10 ⟨22, 23, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od10_20 :
    lm207bb_odBoxOk 10 ⟨23, 24, 1, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od10_21 :
    lm207bb_odBoxOk 10 ⟨24, 25, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od10_22 :
    lm207bb_odBoxOk 10 ⟨25, 27, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od10_23 :
    lm207bb_odBoxOk 10 ⟨27, 29, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od10_24 :
    lm207bb_odBoxOk 10 ⟨29, 31, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od10_25 :
    lm207bb_odBoxOk 10 ⟨31, 33, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od10_26 :
    lm207bb_odBoxOk 10 ⟨33, 35, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od10_27 :
    lm207bb_odBoxOk 10 ⟨35, 37, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od10_28 :
    lm207bb_odBoxOk 10 ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm207bb_od10_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_pPos lm207bb_pNeg
      lm207bb_pPosCol lm207bb_pNegCol 4024 4036 9495 9520 8000 10
      40 1 11 1 lm207bb_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od10_28 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm207bb_od11_0 :
    lm207bb_odBoxOk 11 ⟨24, 25, 2, 28, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od11_1 :
    lm207bb_odBoxOk 11 ⟨50, 51, 4, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od11_2 :
    lm207bb_odBoxOk 11 ⟨51, 53, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od11_3 :
    lm207bb_odBoxOk 11 ⟨53, 55, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od11_4 :
    lm207bb_odBoxOk 11 ⟨55, 59, 4, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od11_5 :
    lm207bb_odBoxOk 11 ⟨59, 63, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od11_6 :
    lm207bb_odBoxOk 11 ⟨63, 67, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od11_7 :
    lm207bb_odBoxOk 11 ⟨67, 71, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od11_8 :
    lm207bb_odBoxOk 11 ⟨71, 75, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od11_9 :
    lm207bb_odBoxOk 11 ⟨75, 79, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od11_10 :
    lm207bb_odBoxOk 11 ⟨79, 83, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od11_11 :
    lm207bb_odBoxOk 11 ⟨83, 91, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od11_12 :
    lm207bb_odBoxOk 11 ⟨91, 99, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od11_13 :
    lm207bb_odBoxOk 11 ⟨99, 107, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od11_14 :
    lm207bb_odBoxOk 11 ⟨107, 115, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od11_15 :
    lm207bb_odBoxOk 11 ⟨115, 123, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od11_16 :
    lm207bb_odBoxOk 11 ⟨123, 131, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od11_17 :
    lm207bb_odBoxOk 11 ⟨131, 139, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od11_18 :
    lm207bb_odBoxOk 11 ⟨139, 155, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od11_19 :
    lm207bb_odBoxOk 11 ⟨155, 160, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm207bb_od11_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_pPos lm207bb_pNeg
      lm207bb_pPosCol lm207bb_pNegCol 4024 4036 9495 9520 8000 11
      40 1 12 1 lm207bb_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od11_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm207bb_od12_0 :
    lm207bb_odBoxOk 12 ⟨52, 53, 4, 27, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od12_1 :
    lm207bb_odBoxOk 12 ⟨53, 54, 4, 27, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od12_2 :
    lm207bb_odBoxOk 12 ⟨54, 55, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od12_3 :
    lm207bb_odBoxOk 12 ⟨55, 56, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od12_4 :
    lm207bb_odBoxOk 12 ⟨28, 29, 2, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od12_5 :
    lm207bb_odBoxOk 12 ⟨29, 30, 2, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od12_6 :
    lm207bb_odBoxOk 12 ⟨30, 31, 2, 25, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od12_7 :
    lm207bb_odBoxOk 12 ⟨31, 32, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od12_8 :
    lm207bb_odBoxOk 12 ⟨32, 33, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od12_9 :
    lm207bb_odBoxOk 12 ⟨33, 34, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od12_10 :
    lm207bb_odBoxOk 12 ⟨34, 35, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od12_11 :
    lm207bb_odBoxOk 12 ⟨35, 37, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od12_12 :
    lm207bb_odBoxOk 12 ⟨37, 39, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od12_13 :
    lm207bb_odBoxOk 12 ⟨39, 41, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od12_14 :
    lm207bb_odBoxOk 12 ⟨41, 43, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od12_15 :
    lm207bb_odBoxOk 12 ⟨43, 45, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od12_16 :
    lm207bb_odBoxOk 12 ⟨45, 47, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od12_17 :
    lm207bb_odBoxOk 12 ⟨47, 49, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od12_18 :
    lm207bb_odBoxOk 12 ⟨49, 51, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od12_19 :
    lm207bb_odBoxOk 12 ⟨51, 55, 2, 15, 10, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od12_20 :
    lm207bb_odBoxOk 12 ⟨55, 59, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od12_21 :
    lm207bb_odBoxOk 12 ⟨59, 63, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od12_22 :
    lm207bb_odBoxOk 12 ⟨63, 67, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od12_23 :
    lm207bb_odBoxOk 12 ⟨67, 71, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od12_24 :
    lm207bb_odBoxOk 12 ⟨71, 75, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od12_25 :
    lm207bb_odBoxOk 12 ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm207bb_od12_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_pPos lm207bb_pNeg
      lm207bb_pPosCol lm207bb_pNegCol 4024 4036 9495 9520 8000 12
      40 1 13 1 lm207bb_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od12_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm207bb_od13_0 :
    lm207bb_odBoxOk 13 ⟨28, 29, 2, 26, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od13_1 :
    lm207bb_odBoxOk 13 ⟨29, 30, 2, 26, 10, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od13_2 :
    lm207bb_odBoxOk 13 ⟨30, 31, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od13_3 :
    lm207bb_odBoxOk 13 ⟨31, 33, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od13_4 :
    lm207bb_odBoxOk 13 ⟨33, 35, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od13_5 :
    lm207bb_odBoxOk 13 ⟨35, 37, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od13_6 :
    lm207bb_odBoxOk 13 ⟨37, 39, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od13_7 :
    lm207bb_odBoxOk 13 ⟨39, 41, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od13_8 :
    lm207bb_odBoxOk 13 ⟨41, 43, 2, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od13_9 :
    lm207bb_odBoxOk 13 ⟨43, 47, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od13_10 :
    lm207bb_odBoxOk 13 ⟨47, 51, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od13_11 :
    lm207bb_odBoxOk 13 ⟨51, 55, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od13_12 :
    lm207bb_odBoxOk 13 ⟨55, 59, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od13_13 :
    lm207bb_odBoxOk 13 ⟨59, 63, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od13_14 :
    lm207bb_odBoxOk 13 ⟨63, 67, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od13_15 :
    lm207bb_odBoxOk 13 ⟨67, 71, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od13_16 :
    lm207bb_odBoxOk 13 ⟨71, 79, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od13_17 :
    lm207bb_odBoxOk 13 ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm207bb_od13_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_pPos lm207bb_pNeg
      lm207bb_pPosCol lm207bb_pNegCol 4024 4036 9495 9520 8000 13
      40 1 14 1 lm207bb_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od13_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm207bb_od14_0 :
    lm207bb_odBoxOk 14 ⟨30, 31, 2, 25, 8, 0, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od14_1 :
    lm207bb_odBoxOk 14 ⟨62, 63, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od14_2 :
    lm207bb_odBoxOk 14 ⟨63, 65, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od14_3 :
    lm207bb_odBoxOk 14 ⟨65, 67, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od14_4 :
    lm207bb_odBoxOk 14 ⟨67, 69, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od14_5 :
    lm207bb_odBoxOk 14 ⟨69, 71, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od14_6 :
    lm207bb_odBoxOk 14 ⟨71, 73, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od14_7 :
    lm207bb_odBoxOk 14 ⟨73, 75, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od14_8 :
    lm207bb_odBoxOk 14 ⟨75, 77, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od14_9 :
    lm207bb_odBoxOk 14 ⟨77, 81, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od14_10 :
    lm207bb_odBoxOk 14 ⟨81, 85, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od14_11 :
    lm207bb_odBoxOk 14 ⟨85, 89, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od14_12 :
    lm207bb_odBoxOk 14 ⟨89, 93, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od14_13 :
    lm207bb_odBoxOk 14 ⟨93, 97, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od14_14 :
    lm207bb_odBoxOk 14 ⟨97, 101, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od14_15 :
    lm207bb_odBoxOk 14 ⟨101, 105, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od14_16 :
    lm207bb_odBoxOk 14 ⟨105, 109, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od14_17 :
    lm207bb_odBoxOk 14 ⟨109, 117, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od14_18 :
    lm207bb_odBoxOk 14 ⟨117, 125, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od14_19 :
    lm207bb_odBoxOk 14 ⟨125, 133, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od14_20 :
    lm207bb_odBoxOk 14 ⟨133, 141, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od14_21 :
    lm207bb_odBoxOk 14 ⟨141, 149, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od14_22 :
    lm207bb_odBoxOk 14 ⟨149, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm207bb_od14_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_pPos lm207bb_pNeg
      lm207bb_pPosCol lm207bb_pNegCol 4024 4036 9495 9520 8000 14
      40 1 15 1 lm207bb_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od14_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm207bb_od15_0 :
    lm207bb_odBoxOk 15 ⟨32, 33, 2, 24, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od15_1 :
    lm207bb_odBoxOk 15 ⟨33, 34, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od15_2 :
    lm207bb_odBoxOk 15 ⟨34, 35, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od15_3 :
    lm207bb_odBoxOk 15 ⟨35, 37, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od15_4 :
    lm207bb_odBoxOk 15 ⟨37, 39, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od15_5 :
    lm207bb_odBoxOk 15 ⟨39, 41, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od15_6 :
    lm207bb_odBoxOk 15 ⟨41, 43, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od15_7 :
    lm207bb_odBoxOk 15 ⟨43, 47, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od15_8 :
    lm207bb_odBoxOk 15 ⟨47, 51, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od15_9 :
    lm207bb_odBoxOk 15 ⟨51, 55, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od15_10 :
    lm207bb_odBoxOk 15 ⟨55, 59, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od15_11 :
    lm207bb_odBoxOk 15 ⟨59, 63, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od15_12 :
    lm207bb_odBoxOk 15 ⟨63, 67, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od15_13 :
    lm207bb_odBoxOk 15 ⟨67, 71, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od15_14 :
    lm207bb_odBoxOk 15 ⟨71, 79, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od15_15 :
    lm207bb_odBoxOk 15 ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm207bb_od15_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_pPos lm207bb_pNeg
      lm207bb_pPosCol lm207bb_pNegCol 4024 4036 9495 9520 8000 15
      40 1 16 1 lm207bb_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od15_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm207bb_od16_0 :
    lm207bb_odBoxOk 16 ⟨34, 35, 2, 23, 7, 0, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od16_1 :
    lm207bb_odBoxOk 16 ⟨70, 71, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od16_2 :
    lm207bb_odBoxOk 16 ⟨71, 73, 4, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od16_3 :
    lm207bb_odBoxOk 16 ⟨73, 75, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od16_4 :
    lm207bb_odBoxOk 16 ⟨75, 77, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od16_5 :
    lm207bb_odBoxOk 16 ⟨77, 79, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od16_6 :
    lm207bb_odBoxOk 16 ⟨79, 81, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od16_7 :
    lm207bb_odBoxOk 16 ⟨81, 83, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od16_8 :
    lm207bb_odBoxOk 16 ⟨83, 87, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od16_9 :
    lm207bb_odBoxOk 16 ⟨87, 91, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od16_10 :
    lm207bb_odBoxOk 16 ⟨91, 95, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od16_11 :
    lm207bb_odBoxOk 16 ⟨95, 99, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od16_12 :
    lm207bb_odBoxOk 16 ⟨99, 103, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od16_13 :
    lm207bb_odBoxOk 16 ⟨103, 107, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od16_14 :
    lm207bb_odBoxOk 16 ⟨107, 111, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od16_15 :
    lm207bb_odBoxOk 16 ⟨111, 115, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od16_16 :
    lm207bb_odBoxOk 16 ⟨115, 123, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od16_17 :
    lm207bb_odBoxOk 16 ⟨123, 131, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od16_18 :
    lm207bb_odBoxOk 16 ⟨131, 139, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od16_19 :
    lm207bb_odBoxOk 16 ⟨139, 147, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od16_20 :
    lm207bb_odBoxOk 16 ⟨294, 307, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od16_21 :
    lm207bb_odBoxOk 16 ⟨307, 320, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm207bb_od16_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_pPos lm207bb_pNeg
      lm207bb_pPosCol lm207bb_pNegCol 4024 4036 9495 9520 8000 16
      40 1 17 1 lm207bb_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od16_21 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
