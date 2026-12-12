/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM217baCore

/-!
# Mixed Odd Continuum Chunk 7 for `[0.5045, 0.5060] x [1.18375, 1.186875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..13]` for `lm217ba` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm217ba_od8_0 :
    lm217ba_odBoxOk 8 ⟨36, 37, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od8_1 :
    lm217ba_odBoxOk 8 ⟨74, 75, 8, 31, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od8_2 :
    lm217ba_odBoxOk 8 ⟨75, 76, 8, 31, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od8_3 :
    lm217ba_odBoxOk 8 ⟨76, 77, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od8_4 :
    lm217ba_odBoxOk 8 ⟨77, 78, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od8_5 :
    lm217ba_odBoxOk 8 ⟨39, 40, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od8_6 :
    lm217ba_odBoxOk 8 ⟨40, 41, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od8_7 :
    lm217ba_odBoxOk 8 ⟨41, 42, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od8_8 :
    lm217ba_odBoxOk 8 ⟨42, 43, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od8_9 :
    lm217ba_odBoxOk 8 ⟨43, 45, 4, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od8_10 :
    lm217ba_odBoxOk 8 ⟨45, 47, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od8_11 :
    lm217ba_odBoxOk 8 ⟨47, 49, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od8_12 :
    lm217ba_odBoxOk 8 ⟨49, 51, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od8_13 :
    lm217ba_odBoxOk 8 ⟨51, 53, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od8_14 :
    lm217ba_odBoxOk 8 ⟨53, 55, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od8_15 :
    lm217ba_odBoxOk 8 ⟨55, 57, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od8_16 :
    lm217ba_odBoxOk 8 ⟨57, 61, 4, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od8_17 :
    lm217ba_odBoxOk 8 ⟨61, 65, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od8_18 :
    lm217ba_odBoxOk 8 ⟨65, 69, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od8_19 :
    lm217ba_odBoxOk 8 ⟨69, 73, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od8_20 :
    lm217ba_odBoxOk 8 ⟨73, 77, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od8_21 :
    lm217ba_odBoxOk 8 ⟨77, 81, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od8_22 :
    lm217ba_odBoxOk 8 ⟨81, 85, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od8_23 :
    lm217ba_odBoxOk 8 ⟨85, 89, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od8_24 :
    lm217ba_odBoxOk 8 ⟨89, 93, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od8_25 :
    lm217ba_odBoxOk 8 ⟨93, 97, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od8_26 :
    lm217ba_odBoxOk 8 ⟨97, 105, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od8_27 :
    lm217ba_odBoxOk 8 ⟨105, 113, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od8_28 :
    lm217ba_odBoxOk 8 ⟨113, 121, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od8_29 :
    lm217ba_odBoxOk 8 ⟨121, 129, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od8_30 :
    lm217ba_odBoxOk 8 ⟨129, 137, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od8_31 :
    lm217ba_odBoxOk 8 ⟨137, 145, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od8_32 :
    lm217ba_odBoxOk 8 ⟨290, 305, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od8_33 :
    lm217ba_odBoxOk 8 ⟨305, 320, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm217ba_od8_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217ba_pPos lm217ba_pNeg
      lm217ba_pPosCol lm217ba_pNegCol 4036 4048 9470 9495 8000 8
      40 1 9 1 lm217ba_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od8_33 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm217ba_od9_0 :
    lm217ba_odBoxOk 9 ⟨20, 21, 2, 30, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od9_1 :
    lm217ba_odBoxOk 9 ⟨42, 43, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od9_2 :
    lm217ba_odBoxOk 9 ⟨43, 45, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od9_3 :
    lm217ba_odBoxOk 9 ⟨45, 47, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od9_4 :
    lm217ba_odBoxOk 9 ⟨47, 49, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od9_5 :
    lm217ba_odBoxOk 9 ⟨49, 51, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od9_6 :
    lm217ba_odBoxOk 9 ⟨51, 53, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od9_7 :
    lm217ba_odBoxOk 9 ⟨53, 57, 4, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od9_8 :
    lm217ba_odBoxOk 9 ⟨57, 61, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od9_9 :
    lm217ba_odBoxOk 9 ⟨61, 65, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od9_10 :
    lm217ba_odBoxOk 9 ⟨65, 69, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od9_11 :
    lm217ba_odBoxOk 9 ⟨69, 73, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od9_12 :
    lm217ba_odBoxOk 9 ⟨73, 77, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od9_13 :
    lm217ba_odBoxOk 9 ⟨77, 81, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od9_14 :
    lm217ba_odBoxOk 9 ⟨81, 89, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od9_15 :
    lm217ba_odBoxOk 9 ⟨89, 97, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od9_16 :
    lm217ba_odBoxOk 9 ⟨97, 105, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od9_17 :
    lm217ba_odBoxOk 9 ⟨105, 113, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od9_18 :
    lm217ba_odBoxOk 9 ⟨113, 121, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od9_19 :
    lm217ba_odBoxOk 9 ⟨121, 129, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od9_20 :
    lm217ba_odBoxOk 9 ⟨129, 137, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od9_21 :
    lm217ba_odBoxOk 9 ⟨137, 153, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od9_22 :
    lm217ba_odBoxOk 9 ⟨153, 160, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm217ba_od9_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217ba_pPos lm217ba_pNeg
      lm217ba_pPosCol lm217ba_pNegCol 4036 4048 9470 9495 8000 9
      40 1 10 1 lm217ba_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od9_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm217ba_od10_0 :
    lm217ba_odBoxOk 10 ⟨44, 45, 4, 29, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od10_1 :
    lm217ba_odBoxOk 10 ⟨45, 46, 4, 29, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od10_2 :
    lm217ba_odBoxOk 10 ⟨46, 47, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od10_3 :
    lm217ba_odBoxOk 10 ⟨47, 48, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od10_4 :
    lm217ba_odBoxOk 10 ⟨48, 49, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od10_5 :
    lm217ba_odBoxOk 10 ⟨49, 50, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od10_6 :
    lm217ba_odBoxOk 10 ⟨25, 26, 2, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od10_7 :
    lm217ba_odBoxOk 10 ⟨26, 27, 2, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od10_8 :
    lm217ba_odBoxOk 10 ⟨27, 28, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od10_9 :
    lm217ba_odBoxOk 10 ⟨28, 29, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od10_10 :
    lm217ba_odBoxOk 10 ⟨29, 30, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od10_11 :
    lm217ba_odBoxOk 10 ⟨30, 31, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od10_12 :
    lm217ba_odBoxOk 10 ⟨31, 32, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od10_13 :
    lm217ba_odBoxOk 10 ⟨16, 17, 1, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od10_14 :
    lm217ba_odBoxOk 10 ⟨17, 18, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od10_15 :
    lm217ba_odBoxOk 10 ⟨18, 19, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od10_16 :
    lm217ba_odBoxOk 10 ⟨19, 20, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od10_17 :
    lm217ba_odBoxOk 10 ⟨20, 21, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od10_18 :
    lm217ba_odBoxOk 10 ⟨21, 22, 1, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od10_19 :
    lm217ba_odBoxOk 10 ⟨22, 23, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od10_20 :
    lm217ba_odBoxOk 10 ⟨23, 24, 1, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od10_21 :
    lm217ba_odBoxOk 10 ⟨24, 25, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od10_22 :
    lm217ba_odBoxOk 10 ⟨25, 27, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od10_23 :
    lm217ba_odBoxOk 10 ⟨27, 29, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od10_24 :
    lm217ba_odBoxOk 10 ⟨29, 31, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od10_25 :
    lm217ba_odBoxOk 10 ⟨31, 33, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od10_26 :
    lm217ba_odBoxOk 10 ⟨33, 35, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od10_27 :
    lm217ba_odBoxOk 10 ⟨35, 37, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od10_28 :
    lm217ba_odBoxOk 10 ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm217ba_od10_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217ba_pPos lm217ba_pNeg
      lm217ba_pPosCol lm217ba_pNegCol 4036 4048 9470 9495 8000 10
      40 1 11 1 lm217ba_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od10_28 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm217ba_od11_0 :
    lm217ba_odBoxOk 11 ⟨24, 25, 2, 28, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od11_1 :
    lm217ba_odBoxOk 11 ⟨50, 51, 4, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od11_2 :
    lm217ba_odBoxOk 11 ⟨51, 53, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od11_3 :
    lm217ba_odBoxOk 11 ⟨53, 55, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od11_4 :
    lm217ba_odBoxOk 11 ⟨55, 59, 4, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od11_5 :
    lm217ba_odBoxOk 11 ⟨59, 63, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od11_6 :
    lm217ba_odBoxOk 11 ⟨63, 67, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od11_7 :
    lm217ba_odBoxOk 11 ⟨67, 71, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od11_8 :
    lm217ba_odBoxOk 11 ⟨71, 75, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od11_9 :
    lm217ba_odBoxOk 11 ⟨75, 79, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od11_10 :
    lm217ba_odBoxOk 11 ⟨79, 83, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od11_11 :
    lm217ba_odBoxOk 11 ⟨83, 91, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od11_12 :
    lm217ba_odBoxOk 11 ⟨91, 99, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od11_13 :
    lm217ba_odBoxOk 11 ⟨99, 107, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od11_14 :
    lm217ba_odBoxOk 11 ⟨107, 115, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od11_15 :
    lm217ba_odBoxOk 11 ⟨115, 123, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od11_16 :
    lm217ba_odBoxOk 11 ⟨123, 131, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od11_17 :
    lm217ba_odBoxOk 11 ⟨131, 139, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od11_18 :
    lm217ba_odBoxOk 11 ⟨139, 155, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od11_19 :
    lm217ba_odBoxOk 11 ⟨155, 160, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm217ba_od11_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217ba_pPos lm217ba_pNeg
      lm217ba_pPosCol lm217ba_pNegCol 4036 4048 9470 9495 8000 11
      40 1 12 1 lm217ba_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od11_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm217ba_od12_0 :
    lm217ba_odBoxOk 12 ⟨52, 53, 4, 27, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od12_1 :
    lm217ba_odBoxOk 12 ⟨53, 54, 4, 27, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od12_2 :
    lm217ba_odBoxOk 12 ⟨54, 55, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od12_3 :
    lm217ba_odBoxOk 12 ⟨55, 57, 4, 27, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od12_4 :
    lm217ba_odBoxOk 12 ⟨57, 59, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od12_5 :
    lm217ba_odBoxOk 12 ⟨59, 61, 4, 26, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od12_6 :
    lm217ba_odBoxOk 12 ⟨61, 63, 4, 25, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od12_7 :
    lm217ba_odBoxOk 12 ⟨63, 65, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od12_8 :
    lm217ba_odBoxOk 12 ⟨65, 67, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od12_9 :
    lm217ba_odBoxOk 12 ⟨67, 69, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od12_10 :
    lm217ba_odBoxOk 12 ⟨69, 73, 4, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od12_11 :
    lm217ba_odBoxOk 12 ⟨73, 77, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od12_12 :
    lm217ba_odBoxOk 12 ⟨77, 81, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od12_13 :
    lm217ba_odBoxOk 12 ⟨81, 85, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od12_14 :
    lm217ba_odBoxOk 12 ⟨85, 89, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od12_15 :
    lm217ba_odBoxOk 12 ⟨89, 93, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od12_16 :
    lm217ba_odBoxOk 12 ⟨93, 97, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od12_17 :
    lm217ba_odBoxOk 12 ⟨97, 101, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od12_18 :
    lm217ba_odBoxOk 12 ⟨101, 105, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od12_19 :
    lm217ba_odBoxOk 12 ⟨105, 113, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od12_20 :
    lm217ba_odBoxOk 12 ⟨113, 121, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od12_21 :
    lm217ba_odBoxOk 12 ⟨121, 129, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od12_22 :
    lm217ba_odBoxOk 12 ⟨129, 137, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od12_23 :
    lm217ba_odBoxOk 12 ⟨137, 145, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od12_24 :
    lm217ba_odBoxOk 12 ⟨290, 305, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od12_25 :
    lm217ba_odBoxOk 12 ⟨305, 320, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm217ba_od12_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217ba_pPos lm217ba_pNeg
      lm217ba_pPosCol lm217ba_pNegCol 4036 4048 9470 9495 8000 12
      40 1 13 1 lm217ba_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od12_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm217ba_od13_0 :
    lm217ba_odBoxOk 13 ⟨28, 29, 2, 26, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od13_1 :
    lm217ba_odBoxOk 13 ⟨29, 30, 2, 26, 10, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od13_2 :
    lm217ba_odBoxOk 13 ⟨30, 31, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od13_3 :
    lm217ba_odBoxOk 13 ⟨31, 33, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od13_4 :
    lm217ba_odBoxOk 13 ⟨33, 35, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od13_5 :
    lm217ba_odBoxOk 13 ⟨35, 37, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od13_6 :
    lm217ba_odBoxOk 13 ⟨37, 39, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od13_7 :
    lm217ba_odBoxOk 13 ⟨39, 41, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od13_8 :
    lm217ba_odBoxOk 13 ⟨41, 43, 2, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od13_9 :
    lm217ba_odBoxOk 13 ⟨43, 47, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od13_10 :
    lm217ba_odBoxOk 13 ⟨47, 51, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od13_11 :
    lm217ba_odBoxOk 13 ⟨51, 55, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od13_12 :
    lm217ba_odBoxOk 13 ⟨55, 59, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od13_13 :
    lm217ba_odBoxOk 13 ⟨59, 63, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od13_14 :
    lm217ba_odBoxOk 13 ⟨63, 67, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od13_15 :
    lm217ba_odBoxOk 13 ⟨67, 71, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od13_16 :
    lm217ba_odBoxOk 13 ⟨71, 79, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od13_17 :
    lm217ba_odBoxOk 13 ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm217ba_od13_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217ba_pPos lm217ba_pNeg
      lm217ba_pPosCol lm217ba_pNegCol 4036 4048 9470 9495 8000 13
      40 1 14 1 lm217ba_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od13_17 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
