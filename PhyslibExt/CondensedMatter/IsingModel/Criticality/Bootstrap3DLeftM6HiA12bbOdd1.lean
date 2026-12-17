/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA12bbCore

/-!
# Mixed Odd Continuum Chunk 1 for `[0.5145, 0.5170] x [1.0375, 1.0500]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..27]` for `lm6HiA12bb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiA12bb_od5_0 :
    lm6HiA12bb_odBoxOk 5 ⟨24, 25, 4, 34, 5, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od5_1 :
    lm6HiA12bb_odBoxOk 5 ⟨25, 26, 4, 34, 5, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od5_2 :
    lm6HiA12bb_odBoxOk 5 ⟨26, 27, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od5_3 :
    lm6HiA12bb_odBoxOk 5 ⟨27, 28, 4, 34, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od5_4 :
    lm6HiA12bb_odBoxOk 5 ⟨14, 15, 2, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od5_5 :
    lm6HiA12bb_odBoxOk 5 ⟨15, 16, 2, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od5_6 :
    lm6HiA12bb_odBoxOk 5 ⟨16, 17, 2, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od5_7 :
    lm6HiA12bb_odBoxOk 5 ⟨17, 19, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od5_8 :
    lm6HiA12bb_odBoxOk 5 ⟨19, 21, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od5_9 :
    lm6HiA12bb_odBoxOk 5 ⟨21, 23, 2, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od5_10 :
    lm6HiA12bb_odBoxOk 5 ⟨23, 25, 2, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od5_11 :
    lm6HiA12bb_odBoxOk 5 ⟨25, 29, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od5_12 :
    lm6HiA12bb_odBoxOk 5 ⟨29, 33, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od5_13 :
    lm6HiA12bb_odBoxOk 5 ⟨33, 37, 2, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od5_14 :
    lm6HiA12bb_odBoxOk 5 ⟨37, 41, 2, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od5_15 :
    lm6HiA12bb_odBoxOk 5 ⟨41, 45, 2, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od5_16 :
    lm6HiA12bb_odBoxOk 5 ⟨45, 53, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od5_17 :
    lm6HiA12bb_odBoxOk 5 ⟨53, 61, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od5_18 :
    lm6HiA12bb_odBoxOk 5 ⟨61, 69, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od5_19 :
    lm6HiA12bb_odBoxOk 5 ⟨69, 77, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od5_20 :
    lm6HiA12bb_odBoxOk 5 ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA12bb_od5_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      lm6HiA12bb_pPosCol lm6HiA12bb_pNegCol 1029 1034 2075 2100 2000 5
      40 1 6 1 lm6HiA12bb_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od5_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12bb_od6_0 :
    lm6HiA12bb_odBoxOk 6 ⟨14, 15, 2, 33, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od6_1 :
    lm6HiA12bb_odBoxOk 6 ⟨15, 16, 2, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od6_2 :
    lm6HiA12bb_odBoxOk 6 ⟨16, 17, 2, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od6_3 :
    lm6HiA12bb_odBoxOk 6 ⟨17, 18, 2, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od6_4 :
    lm6HiA12bb_odBoxOk 6 ⟨9, 10, 1, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od6_5 :
    lm6HiA12bb_odBoxOk 6 ⟨10, 11, 1, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od6_6 :
    lm6HiA12bb_odBoxOk 6 ⟨11, 12, 1, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od6_7 :
    lm6HiA12bb_odBoxOk 6 ⟨12, 13, 1, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od6_8 :
    lm6HiA12bb_odBoxOk 6 ⟨13, 14, 1, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od6_9 :
    lm6HiA12bb_odBoxOk 6 ⟨14, 16, 1, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od6_10 :
    lm6HiA12bb_odBoxOk 6 ⟨16, 18, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od6_11 :
    lm6HiA12bb_odBoxOk 6 ⟨18, 20, 1, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od6_12 :
    lm6HiA12bb_odBoxOk 6 ⟨20, 22, 1, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od6_13 :
    lm6HiA12bb_odBoxOk 6 ⟨22, 24, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od6_14 :
    lm6HiA12bb_odBoxOk 6 ⟨24, 28, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od6_15 :
    lm6HiA12bb_odBoxOk 6 ⟨28, 32, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od6_16 :
    lm6HiA12bb_odBoxOk 6 ⟨32, 36, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od6_17 :
    lm6HiA12bb_odBoxOk 6 ⟨36, 40, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA12bb_od6_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      lm6HiA12bb_pPosCol lm6HiA12bb_pNegCol 1029 1034 2075 2100 2000 6
      40 1 7 1 lm6HiA12bb_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od6_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12bb_od7_0 :
    lm6HiA12bb_odBoxOk 7 ⟨32, 33, 4, 32, 5, 0, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od7_1 :
    lm6HiA12bb_odBoxOk 7 ⟨33, 35, 4, 32, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od7_2 :
    lm6HiA12bb_odBoxOk 7 ⟨35, 37, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od7_3 :
    lm6HiA12bb_odBoxOk 7 ⟨37, 39, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od7_4 :
    lm6HiA12bb_odBoxOk 7 ⟨39, 41, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od7_5 :
    lm6HiA12bb_odBoxOk 7 ⟨41, 45, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od7_6 :
    lm6HiA12bb_odBoxOk 7 ⟨45, 49, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od7_7 :
    lm6HiA12bb_odBoxOk 7 ⟨49, 53, 4, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od7_8 :
    lm6HiA12bb_odBoxOk 7 ⟨53, 57, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od7_9 :
    lm6HiA12bb_odBoxOk 7 ⟨57, 65, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od7_10 :
    lm6HiA12bb_odBoxOk 7 ⟨65, 73, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od7_11 :
    lm6HiA12bb_odBoxOk 7 ⟨73, 81, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od7_12 :
    lm6HiA12bb_odBoxOk 7 ⟨81, 89, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od7_13 :
    lm6HiA12bb_odBoxOk 7 ⟨89, 97, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od7_14 :
    lm6HiA12bb_odBoxOk 7 ⟨97, 113, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od7_15 :
    lm6HiA12bb_odBoxOk 7 ⟨113, 129, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od7_16 :
    lm6HiA12bb_odBoxOk 7 ⟨129, 145, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od7_17 :
    lm6HiA12bb_odBoxOk 7 ⟨145, 160, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA12bb_od7_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      lm6HiA12bb_pPosCol lm6HiA12bb_pNegCol 1029 1034 2075 2100 2000 7
      40 1 8 1 lm6HiA12bb_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od7_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12bb_od8_0 :
    lm6HiA12bb_odBoxOk 8 ⟨18, 19, 2, 31, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od8_1 :
    lm6HiA12bb_odBoxOk 8 ⟨19, 20, 2, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od8_2 :
    lm6HiA12bb_odBoxOk 8 ⟨20, 21, 2, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od8_3 :
    lm6HiA12bb_odBoxOk 8 ⟨21, 23, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od8_4 :
    lm6HiA12bb_odBoxOk 8 ⟨23, 25, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od8_5 :
    lm6HiA12bb_odBoxOk 8 ⟨25, 27, 2, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od8_6 :
    lm6HiA12bb_odBoxOk 8 ⟨27, 29, 2, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od8_7 :
    lm6HiA12bb_odBoxOk 8 ⟨29, 31, 2, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od8_8 :
    lm6HiA12bb_odBoxOk 8 ⟨31, 35, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od8_9 :
    lm6HiA12bb_odBoxOk 8 ⟨35, 39, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od8_10 :
    lm6HiA12bb_odBoxOk 8 ⟨39, 43, 2, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od8_11 :
    lm6HiA12bb_odBoxOk 8 ⟨43, 47, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od8_12 :
    lm6HiA12bb_odBoxOk 8 ⟨47, 51, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od8_13 :
    lm6HiA12bb_odBoxOk 8 ⟨51, 59, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od8_14 :
    lm6HiA12bb_odBoxOk 8 ⟨59, 67, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od8_15 :
    lm6HiA12bb_odBoxOk 8 ⟨67, 75, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od8_16 :
    lm6HiA12bb_odBoxOk 8 ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA12bb_od8_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      lm6HiA12bb_pPosCol lm6HiA12bb_pNegCol 1029 1034 2075 2100 2000 8
      40 1 9 1 lm6HiA12bb_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od8_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12bb_od9_0 :
    lm6HiA12bb_odBoxOk 9 ⟨20, 21, 2, 30, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od9_1 :
    lm6HiA12bb_odBoxOk 9 ⟨42, 43, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od9_2 :
    lm6HiA12bb_odBoxOk 9 ⟨43, 45, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od9_3 :
    lm6HiA12bb_odBoxOk 9 ⟨45, 47, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od9_4 :
    lm6HiA12bb_odBoxOk 9 ⟨47, 51, 4, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od9_5 :
    lm6HiA12bb_odBoxOk 9 ⟨51, 55, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od9_6 :
    lm6HiA12bb_odBoxOk 9 ⟨55, 59, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od9_7 :
    lm6HiA12bb_odBoxOk 9 ⟨59, 63, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od9_8 :
    lm6HiA12bb_odBoxOk 9 ⟨63, 71, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od9_9 :
    lm6HiA12bb_odBoxOk 9 ⟨71, 79, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od9_10 :
    lm6HiA12bb_odBoxOk 9 ⟨79, 87, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od9_11 :
    lm6HiA12bb_odBoxOk 9 ⟨87, 95, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od9_12 :
    lm6HiA12bb_odBoxOk 9 ⟨95, 103, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od9_13 :
    lm6HiA12bb_odBoxOk 9 ⟨103, 119, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od9_14 :
    lm6HiA12bb_odBoxOk 9 ⟨119, 135, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od9_15 :
    lm6HiA12bb_odBoxOk 9 ⟨135, 151, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od9_16 :
    lm6HiA12bb_odBoxOk 9 ⟨151, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA12bb_od9_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      lm6HiA12bb_pPosCol lm6HiA12bb_pNegCol 1029 1034 2075 2100 2000 9
      40 1 10 1 lm6HiA12bb_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od9_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12bb_od10_0 :
    lm6HiA12bb_odBoxOk 10 ⟨22, 23, 2, 29, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od10_1 :
    lm6HiA12bb_odBoxOk 10 ⟨23, 24, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od10_2 :
    lm6HiA12bb_odBoxOk 10 ⟨24, 25, 2, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od10_3 :
    lm6HiA12bb_odBoxOk 10 ⟨25, 27, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od10_4 :
    lm6HiA12bb_odBoxOk 10 ⟨27, 29, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od10_5 :
    lm6HiA12bb_odBoxOk 10 ⟨29, 31, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od10_6 :
    lm6HiA12bb_odBoxOk 10 ⟨31, 33, 2, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od10_7 :
    lm6HiA12bb_odBoxOk 10 ⟨33, 37, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od10_8 :
    lm6HiA12bb_odBoxOk 10 ⟨37, 41, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od10_9 :
    lm6HiA12bb_odBoxOk 10 ⟨41, 45, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od10_10 :
    lm6HiA12bb_odBoxOk 10 ⟨45, 49, 2, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od10_11 :
    lm6HiA12bb_odBoxOk 10 ⟨49, 53, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od10_12 :
    lm6HiA12bb_odBoxOk 10 ⟨53, 61, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od10_13 :
    lm6HiA12bb_odBoxOk 10 ⟨61, 69, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od10_14 :
    lm6HiA12bb_odBoxOk 10 ⟨69, 77, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od10_15 :
    lm6HiA12bb_odBoxOk 10 ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA12bb_od10_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      lm6HiA12bb_pPosCol lm6HiA12bb_pNegCol 1029 1034 2075 2100 2000 10
      40 1 11 1 lm6HiA12bb_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od10_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12bb_od11_0 :
    lm6HiA12bb_odBoxOk 11 ⟨24, 25, 2, 28, 5, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od11_1 :
    lm6HiA12bb_odBoxOk 11 ⟨50, 51, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od11_2 :
    lm6HiA12bb_odBoxOk 11 ⟨51, 53, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od11_3 :
    lm6HiA12bb_odBoxOk 11 ⟨53, 55, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od11_4 :
    lm6HiA12bb_odBoxOk 11 ⟨55, 59, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od11_5 :
    lm6HiA12bb_odBoxOk 11 ⟨59, 63, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od11_6 :
    lm6HiA12bb_odBoxOk 11 ⟨63, 67, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od11_7 :
    lm6HiA12bb_odBoxOk 11 ⟨67, 75, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od11_8 :
    lm6HiA12bb_odBoxOk 11 ⟨75, 83, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od11_9 :
    lm6HiA12bb_odBoxOk 11 ⟨83, 91, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od11_10 :
    lm6HiA12bb_odBoxOk 11 ⟨91, 99, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od11_11 :
    lm6HiA12bb_odBoxOk 11 ⟨99, 107, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od11_12 :
    lm6HiA12bb_odBoxOk 11 ⟨107, 123, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od11_13 :
    lm6HiA12bb_odBoxOk 11 ⟨123, 139, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od11_14 :
    lm6HiA12bb_odBoxOk 11 ⟨139, 155, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od11_15 :
    lm6HiA12bb_odBoxOk 11 ⟨155, 160, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA12bb_od11_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      lm6HiA12bb_pPosCol lm6HiA12bb_pNegCol 1029 1034 2075 2100 2000 11
      40 1 12 1 lm6HiA12bb_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od11_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12bb_od12_0 :
    lm6HiA12bb_odBoxOk 12 ⟨26, 27, 2, 27, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od12_1 :
    lm6HiA12bb_odBoxOk 12 ⟨27, 28, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od12_2 :
    lm6HiA12bb_odBoxOk 12 ⟨14, 15, 1, 26, 10, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od12_3 :
    lm6HiA12bb_odBoxOk 12 ⟨15, 16, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od12_4 :
    lm6HiA12bb_odBoxOk 12 ⟨16, 17, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od12_5 :
    lm6HiA12bb_odBoxOk 12 ⟨17, 18, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od12_6 :
    lm6HiA12bb_odBoxOk 12 ⟨18, 20, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od12_7 :
    lm6HiA12bb_odBoxOk 12 ⟨20, 22, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od12_8 :
    lm6HiA12bb_odBoxOk 12 ⟨22, 24, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od12_9 :
    lm6HiA12bb_odBoxOk 12 ⟨24, 26, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od12_10 :
    lm6HiA12bb_odBoxOk 12 ⟨26, 28, 1, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od12_11 :
    lm6HiA12bb_odBoxOk 12 ⟨28, 32, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od12_12 :
    lm6HiA12bb_odBoxOk 12 ⟨32, 36, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od12_13 :
    lm6HiA12bb_odBoxOk 12 ⟨36, 40, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA12bb_od12_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      lm6HiA12bb_pPosCol lm6HiA12bb_pNegCol 1029 1034 2075 2100 2000 12
      40 1 13 1 lm6HiA12bb_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od12_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12bb_od13_0 :
    lm6HiA12bb_odBoxOk 13 ⟨28, 29, 2, 26, 5, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od13_1 :
    lm6HiA12bb_odBoxOk 13 ⟨29, 30, 2, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od13_2 :
    lm6HiA12bb_odBoxOk 13 ⟨30, 31, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od13_3 :
    lm6HiA12bb_odBoxOk 13 ⟨31, 33, 2, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od13_4 :
    lm6HiA12bb_odBoxOk 13 ⟨33, 35, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od13_5 :
    lm6HiA12bb_odBoxOk 13 ⟨35, 37, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od13_6 :
    lm6HiA12bb_odBoxOk 13 ⟨37, 41, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od13_7 :
    lm6HiA12bb_odBoxOk 13 ⟨41, 45, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od13_8 :
    lm6HiA12bb_odBoxOk 13 ⟨45, 49, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od13_9 :
    lm6HiA12bb_odBoxOk 13 ⟨49, 53, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od13_10 :
    lm6HiA12bb_odBoxOk 13 ⟨53, 61, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od13_11 :
    lm6HiA12bb_odBoxOk 13 ⟨61, 69, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od13_12 :
    lm6HiA12bb_odBoxOk 13 ⟨69, 77, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od13_13 :
    lm6HiA12bb_odBoxOk 13 ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA12bb_od13_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      lm6HiA12bb_pPosCol lm6HiA12bb_pNegCol 1029 1034 2075 2100 2000 13
      40 1 14 1 lm6HiA12bb_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od13_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12bb_od14_0 :
    lm6HiA12bb_odBoxOk 14 ⟨30, 31, 2, 25, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od14_1 :
    lm6HiA12bb_odBoxOk 14 ⟨31, 32, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od14_2 :
    lm6HiA12bb_odBoxOk 14 ⟨16, 17, 1, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od14_3 :
    lm6HiA12bb_odBoxOk 14 ⟨17, 18, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od14_4 :
    lm6HiA12bb_odBoxOk 14 ⟨18, 19, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od14_5 :
    lm6HiA12bb_odBoxOk 14 ⟨19, 20, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od14_6 :
    lm6HiA12bb_odBoxOk 14 ⟨20, 22, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od14_7 :
    lm6HiA12bb_odBoxOk 14 ⟨22, 24, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od14_8 :
    lm6HiA12bb_odBoxOk 14 ⟨24, 26, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od14_9 :
    lm6HiA12bb_odBoxOk 14 ⟨26, 28, 1, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od14_10 :
    lm6HiA12bb_odBoxOk 14 ⟨28, 30, 1, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od14_11 :
    lm6HiA12bb_odBoxOk 14 ⟨30, 34, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od14_12 :
    lm6HiA12bb_odBoxOk 14 ⟨34, 38, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od14_13 :
    lm6HiA12bb_odBoxOk 14 ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA12bb_od14_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      lm6HiA12bb_pPosCol lm6HiA12bb_pNegCol 1029 1034 2075 2100 2000 14
      40 1 15 1 lm6HiA12bb_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od14_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12bb_od15_0 :
    lm6HiA12bb_odBoxOk 15 ⟨32, 33, 2, 24, 5, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od15_1 :
    lm6HiA12bb_odBoxOk 15 ⟨33, 34, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od15_2 :
    lm6HiA12bb_odBoxOk 15 ⟨34, 35, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od15_3 :
    lm6HiA12bb_odBoxOk 15 ⟨35, 37, 2, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od15_4 :
    lm6HiA12bb_odBoxOk 15 ⟨37, 39, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od15_5 :
    lm6HiA12bb_odBoxOk 15 ⟨39, 41, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od15_6 :
    lm6HiA12bb_odBoxOk 15 ⟨41, 45, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od15_7 :
    lm6HiA12bb_odBoxOk 15 ⟨45, 49, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od15_8 :
    lm6HiA12bb_odBoxOk 15 ⟨49, 53, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od15_9 :
    lm6HiA12bb_odBoxOk 15 ⟨53, 57, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od15_10 :
    lm6HiA12bb_odBoxOk 15 ⟨57, 65, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od15_11 :
    lm6HiA12bb_odBoxOk 15 ⟨65, 73, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od15_12 :
    lm6HiA12bb_odBoxOk 15 ⟨73, 80, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA12bb_od15_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      lm6HiA12bb_pPosCol lm6HiA12bb_pNegCol 1029 1034 2075 2100 2000 15
      40 1 16 1 lm6HiA12bb_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od15_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12bb_od16_0 :
    lm6HiA12bb_odBoxOk 16 ⟨34, 35, 2, 23, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od16_1 :
    lm6HiA12bb_odBoxOk 16 ⟨35, 36, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od16_2 :
    lm6HiA12bb_odBoxOk 16 ⟨18, 19, 1, 22, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od16_3 :
    lm6HiA12bb_odBoxOk 16 ⟨19, 20, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od16_4 :
    lm6HiA12bb_odBoxOk 16 ⟨20, 21, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od16_5 :
    lm6HiA12bb_odBoxOk 16 ⟨21, 23, 1, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od16_6 :
    lm6HiA12bb_odBoxOk 16 ⟨23, 25, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od16_7 :
    lm6HiA12bb_odBoxOk 16 ⟨25, 27, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od16_8 :
    lm6HiA12bb_odBoxOk 16 ⟨27, 29, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od16_9 :
    lm6HiA12bb_odBoxOk 16 ⟨29, 31, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od16_10 :
    lm6HiA12bb_odBoxOk 16 ⟨31, 35, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od16_11 :
    lm6HiA12bb_odBoxOk 16 ⟨35, 39, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od16_12 :
    lm6HiA12bb_odBoxOk 16 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA12bb_od16_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      lm6HiA12bb_pPosCol lm6HiA12bb_pNegCol 1029 1034 2075 2100 2000 16
      40 1 17 1 lm6HiA12bb_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od16_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12bb_od17_0 :
    lm6HiA12bb_odBoxOk 17 ⟨36, 37, 2, 22, 5, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od17_1 :
    lm6HiA12bb_odBoxOk 17 ⟨37, 38, 2, 22, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od17_2 :
    lm6HiA12bb_odBoxOk 17 ⟨38, 39, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od17_3 :
    lm6HiA12bb_odBoxOk 17 ⟨39, 41, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od17_4 :
    lm6HiA12bb_odBoxOk 17 ⟨41, 43, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od17_5 :
    lm6HiA12bb_odBoxOk 17 ⟨43, 45, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od17_6 :
    lm6HiA12bb_odBoxOk 17 ⟨45, 49, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od17_7 :
    lm6HiA12bb_odBoxOk 17 ⟨49, 53, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od17_8 :
    lm6HiA12bb_odBoxOk 17 ⟨53, 57, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od17_9 :
    lm6HiA12bb_odBoxOk 17 ⟨57, 61, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od17_10 :
    lm6HiA12bb_odBoxOk 17 ⟨61, 69, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od17_11 :
    lm6HiA12bb_odBoxOk 17 ⟨69, 77, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od17_12 :
    lm6HiA12bb_odBoxOk 17 ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA12bb_od17_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      lm6HiA12bb_pPosCol lm6HiA12bb_pNegCol 1029 1034 2075 2100 2000 17
      40 1 18 1 lm6HiA12bb_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od17_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12bb_od18_0 :
    lm6HiA12bb_odBoxOk 18 ⟨38, 39, 2, 21, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od18_1 :
    lm6HiA12bb_odBoxOk 18 ⟨39, 40, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od18_2 :
    lm6HiA12bb_odBoxOk 18 ⟨20, 21, 1, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od18_3 :
    lm6HiA12bb_odBoxOk 18 ⟨21, 22, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od18_4 :
    lm6HiA12bb_odBoxOk 18 ⟨22, 23, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od18_5 :
    lm6HiA12bb_odBoxOk 18 ⟨23, 25, 1, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od18_6 :
    lm6HiA12bb_odBoxOk 18 ⟨25, 27, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od18_7 :
    lm6HiA12bb_odBoxOk 18 ⟨27, 29, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od18_8 :
    lm6HiA12bb_odBoxOk 18 ⟨29, 31, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od18_9 :
    lm6HiA12bb_odBoxOk 18 ⟨31, 33, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od18_10 :
    lm6HiA12bb_odBoxOk 18 ⟨33, 37, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od18_11 :
    lm6HiA12bb_odBoxOk 18 ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA12bb_od18_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      lm6HiA12bb_pPosCol lm6HiA12bb_pNegCol 1029 1034 2075 2100 2000 18
      40 1 19 1 lm6HiA12bb_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od18_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12bb_od19_0 :
    lm6HiA12bb_odBoxOk 19 ⟨40, 41, 2, 20, 5, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od19_1 :
    lm6HiA12bb_odBoxOk 19 ⟨41, 42, 2, 20, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od19_2 :
    lm6HiA12bb_odBoxOk 19 ⟨21, 22, 1, 19, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od19_3 :
    lm6HiA12bb_odBoxOk 19 ⟨22, 23, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od19_4 :
    lm6HiA12bb_odBoxOk 19 ⟨23, 24, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od19_5 :
    lm6HiA12bb_odBoxOk 19 ⟨24, 26, 1, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od19_6 :
    lm6HiA12bb_odBoxOk 19 ⟨26, 28, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od19_7 :
    lm6HiA12bb_odBoxOk 19 ⟨28, 30, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od19_8 :
    lm6HiA12bb_odBoxOk 19 ⟨30, 32, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od19_9 :
    lm6HiA12bb_odBoxOk 19 ⟨32, 36, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od19_10 :
    lm6HiA12bb_odBoxOk 19 ⟨36, 40, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA12bb_od19_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      lm6HiA12bb_pPosCol lm6HiA12bb_pNegCol 1029 1034 2075 2100 2000 19
      40 1 20 1 lm6HiA12bb_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od19_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12bb_od20_0 :
    lm6HiA12bb_odBoxOk 20 ⟨42, 43, 2, 19, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od20_1 :
    lm6HiA12bb_odBoxOk 20 ⟨43, 44, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od20_2 :
    lm6HiA12bb_odBoxOk 20 ⟨22, 23, 1, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od20_3 :
    lm6HiA12bb_odBoxOk 20 ⟨23, 24, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od20_4 :
    lm6HiA12bb_odBoxOk 20 ⟨24, 25, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od20_5 :
    lm6HiA12bb_odBoxOk 20 ⟨25, 27, 1, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od20_6 :
    lm6HiA12bb_odBoxOk 20 ⟨27, 29, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od20_7 :
    lm6HiA12bb_odBoxOk 20 ⟨29, 31, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od20_8 :
    lm6HiA12bb_odBoxOk 20 ⟨31, 33, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od20_9 :
    lm6HiA12bb_odBoxOk 20 ⟨33, 37, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od20_10 :
    lm6HiA12bb_odBoxOk 20 ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA12bb_od20_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      lm6HiA12bb_pPosCol lm6HiA12bb_pNegCol 1029 1034 2075 2100 2000 20
      40 1 21 1 lm6HiA12bb_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od20_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12bb_od21_0 :
    lm6HiA12bb_odBoxOk 21 ⟨44, 45, 2, 18, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od21_1 :
    lm6HiA12bb_odBoxOk 21 ⟨45, 46, 2, 18, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od21_2 :
    lm6HiA12bb_odBoxOk 21 ⟨23, 24, 1, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od21_3 :
    lm6HiA12bb_odBoxOk 21 ⟨24, 25, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od21_4 :
    lm6HiA12bb_odBoxOk 21 ⟨25, 26, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od21_5 :
    lm6HiA12bb_odBoxOk 21 ⟨26, 28, 1, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od21_6 :
    lm6HiA12bb_odBoxOk 21 ⟨28, 30, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od21_7 :
    lm6HiA12bb_odBoxOk 21 ⟨30, 32, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od21_8 :
    lm6HiA12bb_odBoxOk 21 ⟨32, 34, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od21_9 :
    lm6HiA12bb_odBoxOk 21 ⟨34, 38, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od21_10 :
    lm6HiA12bb_odBoxOk 21 ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA12bb_od21_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      lm6HiA12bb_pPosCol lm6HiA12bb_pNegCol 1029 1034 2075 2100 2000 21
      40 1 22 1 lm6HiA12bb_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od21_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12bb_od22_0 :
    lm6HiA12bb_odBoxOk 22 ⟨46, 47, 2, 17, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od22_1 :
    lm6HiA12bb_odBoxOk 22 ⟨47, 48, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od22_2 :
    lm6HiA12bb_odBoxOk 22 ⟨24, 25, 1, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od22_3 :
    lm6HiA12bb_odBoxOk 22 ⟨25, 26, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od22_4 :
    lm6HiA12bb_odBoxOk 22 ⟨26, 27, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od22_5 :
    lm6HiA12bb_odBoxOk 22 ⟨27, 29, 1, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od22_6 :
    lm6HiA12bb_odBoxOk 22 ⟨29, 31, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od22_7 :
    lm6HiA12bb_odBoxOk 22 ⟨31, 33, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od22_8 :
    lm6HiA12bb_odBoxOk 22 ⟨33, 35, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od22_9 :
    lm6HiA12bb_odBoxOk 22 ⟨35, 39, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od22_10 :
    lm6HiA12bb_odBoxOk 22 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA12bb_od22_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      lm6HiA12bb_pPosCol lm6HiA12bb_pNegCol 1029 1034 2075 2100 2000 22
      40 1 23 1 lm6HiA12bb_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od22_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12bb_od23_0 :
    lm6HiA12bb_odBoxOk 23 ⟨48, 49, 2, 16, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od23_1 :
    lm6HiA12bb_odBoxOk 23 ⟨49, 50, 2, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od23_2 :
    lm6HiA12bb_odBoxOk 23 ⟨25, 26, 1, 15, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od23_3 :
    lm6HiA12bb_odBoxOk 23 ⟨26, 27, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od23_4 :
    lm6HiA12bb_odBoxOk 23 ⟨27, 28, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od23_5 :
    lm6HiA12bb_odBoxOk 23 ⟨28, 30, 1, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od23_6 :
    lm6HiA12bb_odBoxOk 23 ⟨30, 32, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od23_7 :
    lm6HiA12bb_odBoxOk 23 ⟨32, 34, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od23_8 :
    lm6HiA12bb_odBoxOk 23 ⟨34, 38, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od23_9 :
    lm6HiA12bb_odBoxOk 23 ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA12bb_od23_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      lm6HiA12bb_pPosCol lm6HiA12bb_pNegCol 1029 1034 2075 2100 2000 23
      40 1 24 1 lm6HiA12bb_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od23_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12bb_od24_0 :
    lm6HiA12bb_odBoxOk 24 ⟨50, 51, 2, 15, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od24_1 :
    lm6HiA12bb_odBoxOk 24 ⟨51, 52, 2, 15, 11, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od24_2 :
    lm6HiA12bb_odBoxOk 24 ⟨26, 27, 1, 14, 9, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od24_3 :
    lm6HiA12bb_odBoxOk 24 ⟨27, 28, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od24_4 :
    lm6HiA12bb_odBoxOk 24 ⟨28, 29, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od24_5 :
    lm6HiA12bb_odBoxOk 24 ⟨29, 31, 1, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od24_6 :
    lm6HiA12bb_odBoxOk 24 ⟨31, 33, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od24_7 :
    lm6HiA12bb_odBoxOk 24 ⟨33, 35, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od24_8 :
    lm6HiA12bb_odBoxOk 24 ⟨35, 37, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od24_9 :
    lm6HiA12bb_odBoxOk 24 ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA12bb_od24_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      lm6HiA12bb_pPosCol lm6HiA12bb_pNegCol 1029 1034 2075 2100 2000 24
      40 1 25 1 lm6HiA12bb_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od24_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12bb_od25_0 :
    lm6HiA12bb_odBoxOk 25 ⟨52, 53, 2, 14, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od25_1 :
    lm6HiA12bb_odBoxOk 25 ⟨53, 54, 2, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od25_2 :
    lm6HiA12bb_odBoxOk 25 ⟨27, 28, 1, 13, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od25_3 :
    lm6HiA12bb_odBoxOk 25 ⟨28, 29, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od25_4 :
    lm6HiA12bb_odBoxOk 25 ⟨29, 30, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od25_5 :
    lm6HiA12bb_odBoxOk 25 ⟨30, 32, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od25_6 :
    lm6HiA12bb_odBoxOk 25 ⟨32, 34, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od25_7 :
    lm6HiA12bb_odBoxOk 25 ⟨34, 36, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od25_8 :
    lm6HiA12bb_odBoxOk 25 ⟨36, 40, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA12bb_od25_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      lm6HiA12bb_pPosCol lm6HiA12bb_pNegCol 1029 1034 2075 2100 2000 25
      40 1 26 1 lm6HiA12bb_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od25_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12bb_od26_0 :
    lm6HiA12bb_odBoxOk 26 ⟨54, 55, 2, 13, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od26_1 :
    lm6HiA12bb_odBoxOk 26 ⟨55, 56, 2, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od26_2 :
    lm6HiA12bb_odBoxOk 26 ⟨28, 29, 1, 12, 10, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od26_3 :
    lm6HiA12bb_odBoxOk 26 ⟨29, 30, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od26_4 :
    lm6HiA12bb_odBoxOk 26 ⟨30, 32, 1, 10, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od26_5 :
    lm6HiA12bb_odBoxOk 26 ⟨32, 34, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od26_6 :
    lm6HiA12bb_odBoxOk 26 ⟨34, 36, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od26_7 :
    lm6HiA12bb_odBoxOk 26 ⟨36, 38, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od26_8 :
    lm6HiA12bb_odBoxOk 26 ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA12bb_od26_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      lm6HiA12bb_pPosCol lm6HiA12bb_pNegCol 1029 1034 2075 2100 2000 26
      40 1 27 1 lm6HiA12bb_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od26_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12bb_od27_0 :
    lm6HiA12bb_odBoxOk 27 ⟨56, 57, 2, 12, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od27_1 :
    lm6HiA12bb_odBoxOk 27 ⟨57, 58, 2, 12, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od27_2 :
    lm6HiA12bb_odBoxOk 27 ⟨29, 30, 1, 11, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od27_3 :
    lm6HiA12bb_odBoxOk 27 ⟨30, 31, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od27_4 :
    lm6HiA12bb_odBoxOk 27 ⟨31, 33, 1, 9, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od27_5 :
    lm6HiA12bb_odBoxOk 27 ⟨33, 35, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od27_6 :
    lm6HiA12bb_odBoxOk 27 ⟨35, 37, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od27_7 :
    lm6HiA12bb_odBoxOk 27 ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA12bb_od27_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      lm6HiA12bb_pPosCol lm6HiA12bb_pNegCol 1029 1034 2075 2100 2000 27
      40 1 28 1 lm6HiA12bb_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od27_7 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
