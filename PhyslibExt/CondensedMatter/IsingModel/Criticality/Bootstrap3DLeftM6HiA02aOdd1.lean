/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02aCore

/-!
# Mixed Odd Continuum Chunk 1 for `[0.5120, 0.5145] x [1.0000, 1.0250]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..24]` for `lm6HiA02a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiA02a_od9_0 :
    lm6HiA02a_odBoxOk 9 ⟨20, 21, 2, 26, 5, 4, true⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od9_1 :
    lm6HiA02a_odBoxOk 9 ⟨42, 43, 4, 26, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od9_2 :
    lm6HiA02a_odBoxOk 9 ⟨43, 45, 4, 26, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od9_3 :
    lm6HiA02a_odBoxOk 9 ⟨45, 47, 4, 25, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od9_4 :
    lm6HiA02a_odBoxOk 9 ⟨47, 51, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od9_5 :
    lm6HiA02a_odBoxOk 9 ⟨51, 55, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od9_6 :
    lm6HiA02a_odBoxOk 9 ⟨55, 59, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od9_7 :
    lm6HiA02a_odBoxOk 9 ⟨59, 63, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od9_8 :
    lm6HiA02a_odBoxOk 9 ⟨63, 71, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od9_9 :
    lm6HiA02a_odBoxOk 9 ⟨71, 79, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od9_10 :
    lm6HiA02a_odBoxOk 9 ⟨79, 87, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od9_11 :
    lm6HiA02a_odBoxOk 9 ⟨87, 95, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od9_12 :
    lm6HiA02a_odBoxOk 9 ⟨95, 103, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od9_13 :
    lm6HiA02a_odBoxOk 9 ⟨103, 119, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od9_14 :
    lm6HiA02a_odBoxOk 9 ⟨119, 135, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od9_15 :
    lm6HiA02a_odBoxOk 9 ⟨135, 144, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA02a_od9_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA02a_pPos lm6HiA02a_pNeg
      lm6HiA02a_pPosCol lm6HiA02a_pNegCol 1024 1029 2000 2050 2000 9
      36 1 10 1 lm6HiA02a_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od9_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA02a_od10_0 :
    lm6HiA02a_odBoxOk 10 ⟨22, 23, 2, 25, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od10_1 :
    lm6HiA02a_odBoxOk 10 ⟨23, 24, 2, 25, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od10_2 :
    lm6HiA02a_odBoxOk 10 ⟨24, 25, 2, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od10_3 :
    lm6HiA02a_odBoxOk 10 ⟨25, 27, 2, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od10_4 :
    lm6HiA02a_odBoxOk 10 ⟨27, 29, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od10_5 :
    lm6HiA02a_odBoxOk 10 ⟨29, 31, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od10_6 :
    lm6HiA02a_odBoxOk 10 ⟨31, 33, 2, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od10_7 :
    lm6HiA02a_odBoxOk 10 ⟨33, 37, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od10_8 :
    lm6HiA02a_odBoxOk 10 ⟨37, 41, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od10_9 :
    lm6HiA02a_odBoxOk 10 ⟨41, 45, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od10_10 :
    lm6HiA02a_odBoxOk 10 ⟨45, 49, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od10_11 :
    lm6HiA02a_odBoxOk 10 ⟨49, 53, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od10_12 :
    lm6HiA02a_odBoxOk 10 ⟨53, 61, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od10_13 :
    lm6HiA02a_odBoxOk 10 ⟨61, 69, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od10_14 :
    lm6HiA02a_odBoxOk 10 ⟨69, 72, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA02a_od10_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA02a_pPos lm6HiA02a_pNeg
      lm6HiA02a_pPosCol lm6HiA02a_pNegCol 1024 1029 2000 2050 2000 10
      36 1 11 1 lm6HiA02a_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od10_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA02a_od11_0 :
    lm6HiA02a_odBoxOk 11 ⟨24, 25, 2, 24, 8, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od11_1 :
    lm6HiA02a_odBoxOk 11 ⟨25, 26, 2, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od11_2 :
    lm6HiA02a_odBoxOk 11 ⟨26, 27, 2, 23, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od11_3 :
    lm6HiA02a_odBoxOk 11 ⟨27, 29, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od11_4 :
    lm6HiA02a_odBoxOk 11 ⟨29, 31, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od11_5 :
    lm6HiA02a_odBoxOk 11 ⟨31, 33, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od11_6 :
    lm6HiA02a_odBoxOk 11 ⟨33, 35, 2, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od11_7 :
    lm6HiA02a_odBoxOk 11 ⟨35, 39, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od11_8 :
    lm6HiA02a_odBoxOk 11 ⟨39, 43, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od11_9 :
    lm6HiA02a_odBoxOk 11 ⟨43, 47, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od11_10 :
    lm6HiA02a_odBoxOk 11 ⟨47, 51, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od11_11 :
    lm6HiA02a_odBoxOk 11 ⟨51, 59, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od11_12 :
    lm6HiA02a_odBoxOk 11 ⟨59, 67, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od11_13 :
    lm6HiA02a_odBoxOk 11 ⟨67, 72, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA02a_od11_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA02a_pPos lm6HiA02a_pNeg
      lm6HiA02a_pPosCol lm6HiA02a_pNegCol 1024 1029 2000 2050 2000 11
      36 1 12 1 lm6HiA02a_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od11_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA02a_od12_0 :
    lm6HiA02a_odBoxOk 12 ⟨26, 27, 2, 23, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od12_1 :
    lm6HiA02a_odBoxOk 12 ⟨27, 28, 2, 23, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od12_2 :
    lm6HiA02a_odBoxOk 12 ⟨14, 15, 1, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od12_3 :
    lm6HiA02a_odBoxOk 12 ⟨15, 16, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od12_4 :
    lm6HiA02a_odBoxOk 12 ⟨16, 17, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od12_5 :
    lm6HiA02a_odBoxOk 12 ⟨17, 18, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od12_6 :
    lm6HiA02a_odBoxOk 12 ⟨18, 20, 1, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od12_7 :
    lm6HiA02a_odBoxOk 12 ⟨20, 22, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od12_8 :
    lm6HiA02a_odBoxOk 12 ⟨22, 24, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od12_9 :
    lm6HiA02a_odBoxOk 12 ⟨24, 26, 1, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od12_10 :
    lm6HiA02a_odBoxOk 12 ⟨26, 28, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od12_11 :
    lm6HiA02a_odBoxOk 12 ⟨28, 32, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od12_12 :
    lm6HiA02a_odBoxOk 12 ⟨32, 36, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA02a_od12_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA02a_pPos lm6HiA02a_pNeg
      lm6HiA02a_pPosCol lm6HiA02a_pNegCol 1024 1029 2000 2050 2000 12
      36 1 13 1 lm6HiA02a_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od12_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA02a_od13_0 :
    lm6HiA02a_odBoxOk 13 ⟨28, 29, 2, 22, 8, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od13_1 :
    lm6HiA02a_odBoxOk 13 ⟨29, 30, 2, 22, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od13_2 :
    lm6HiA02a_odBoxOk 13 ⟨30, 31, 2, 21, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od13_3 :
    lm6HiA02a_odBoxOk 13 ⟨31, 33, 2, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od13_4 :
    lm6HiA02a_odBoxOk 13 ⟨33, 35, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od13_5 :
    lm6HiA02a_odBoxOk 13 ⟨35, 37, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od13_6 :
    lm6HiA02a_odBoxOk 13 ⟨37, 41, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od13_7 :
    lm6HiA02a_odBoxOk 13 ⟨41, 45, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od13_8 :
    lm6HiA02a_odBoxOk 13 ⟨45, 49, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od13_9 :
    lm6HiA02a_odBoxOk 13 ⟨49, 53, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od13_10 :
    lm6HiA02a_odBoxOk 13 ⟨53, 61, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od13_11 :
    lm6HiA02a_odBoxOk 13 ⟨61, 69, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od13_12 :
    lm6HiA02a_odBoxOk 13 ⟨69, 72, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA02a_od13_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA02a_pPos lm6HiA02a_pNeg
      lm6HiA02a_pPosCol lm6HiA02a_pNegCol 1024 1029 2000 2050 2000 13
      36 1 14 1 lm6HiA02a_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od13_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA02a_od14_0 :
    lm6HiA02a_odBoxOk 14 ⟨30, 31, 2, 21, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od14_1 :
    lm6HiA02a_odBoxOk 14 ⟨31, 32, 2, 21, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od14_2 :
    lm6HiA02a_odBoxOk 14 ⟨16, 17, 1, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od14_3 :
    lm6HiA02a_odBoxOk 14 ⟨17, 18, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od14_4 :
    lm6HiA02a_odBoxOk 14 ⟨18, 19, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od14_5 :
    lm6HiA02a_odBoxOk 14 ⟨19, 20, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od14_6 :
    lm6HiA02a_odBoxOk 14 ⟨20, 22, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od14_7 :
    lm6HiA02a_odBoxOk 14 ⟨22, 24, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od14_8 :
    lm6HiA02a_odBoxOk 14 ⟨24, 26, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od14_9 :
    lm6HiA02a_odBoxOk 14 ⟨26, 28, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od14_10 :
    lm6HiA02a_odBoxOk 14 ⟨28, 30, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od14_11 :
    lm6HiA02a_odBoxOk 14 ⟨30, 34, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od14_12 :
    lm6HiA02a_odBoxOk 14 ⟨34, 36, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA02a_od14_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA02a_pPos lm6HiA02a_pNeg
      lm6HiA02a_pPosCol lm6HiA02a_pNegCol 1024 1029 2000 2050 2000 14
      36 1 15 1 lm6HiA02a_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od14_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA02a_od15_0 :
    lm6HiA02a_odBoxOk 15 ⟨32, 33, 2, 20, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od15_1 :
    lm6HiA02a_odBoxOk 15 ⟨33, 34, 2, 20, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od15_2 :
    lm6HiA02a_odBoxOk 15 ⟨34, 35, 2, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od15_3 :
    lm6HiA02a_odBoxOk 15 ⟨35, 37, 2, 19, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od15_4 :
    lm6HiA02a_odBoxOk 15 ⟨37, 39, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od15_5 :
    lm6HiA02a_odBoxOk 15 ⟨39, 41, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od15_6 :
    lm6HiA02a_odBoxOk 15 ⟨41, 45, 2, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od15_7 :
    lm6HiA02a_odBoxOk 15 ⟨45, 49, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od15_8 :
    lm6HiA02a_odBoxOk 15 ⟨49, 53, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od15_9 :
    lm6HiA02a_odBoxOk 15 ⟨53, 57, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od15_10 :
    lm6HiA02a_odBoxOk 15 ⟨57, 65, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od15_11 :
    lm6HiA02a_odBoxOk 15 ⟨65, 72, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA02a_od15_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA02a_pPos lm6HiA02a_pNeg
      lm6HiA02a_pPosCol lm6HiA02a_pNegCol 1024 1029 2000 2050 2000 15
      36 1 16 1 lm6HiA02a_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od15_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA02a_od16_0 :
    lm6HiA02a_odBoxOk 16 ⟨34, 35, 2, 19, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od16_1 :
    lm6HiA02a_odBoxOk 16 ⟨35, 36, 2, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od16_2 :
    lm6HiA02a_odBoxOk 16 ⟨18, 19, 1, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od16_3 :
    lm6HiA02a_odBoxOk 16 ⟨19, 20, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od16_4 :
    lm6HiA02a_odBoxOk 16 ⟨20, 21, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od16_5 :
    lm6HiA02a_odBoxOk 16 ⟨21, 23, 1, 15, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od16_6 :
    lm6HiA02a_odBoxOk 16 ⟨23, 25, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od16_7 :
    lm6HiA02a_odBoxOk 16 ⟨25, 27, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od16_8 :
    lm6HiA02a_odBoxOk 16 ⟨27, 29, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od16_9 :
    lm6HiA02a_odBoxOk 16 ⟨29, 31, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od16_10 :
    lm6HiA02a_odBoxOk 16 ⟨31, 35, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od16_11 :
    lm6HiA02a_odBoxOk 16 ⟨35, 36, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA02a_od16_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA02a_pPos lm6HiA02a_pNeg
      lm6HiA02a_pPosCol lm6HiA02a_pNegCol 1024 1029 2000 2050 2000 16
      36 1 17 1 lm6HiA02a_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od16_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA02a_od17_0 :
    lm6HiA02a_odBoxOk 17 ⟨36, 37, 2, 18, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od17_1 :
    lm6HiA02a_odBoxOk 17 ⟨37, 38, 2, 18, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od17_2 :
    lm6HiA02a_odBoxOk 17 ⟨38, 39, 2, 17, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od17_3 :
    lm6HiA02a_odBoxOk 17 ⟨39, 41, 2, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od17_4 :
    lm6HiA02a_odBoxOk 17 ⟨41, 43, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od17_5 :
    lm6HiA02a_odBoxOk 17 ⟨43, 45, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od17_6 :
    lm6HiA02a_odBoxOk 17 ⟨45, 49, 2, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od17_7 :
    lm6HiA02a_odBoxOk 17 ⟨49, 53, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od17_8 :
    lm6HiA02a_odBoxOk 17 ⟨53, 57, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od17_9 :
    lm6HiA02a_odBoxOk 17 ⟨57, 61, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od17_10 :
    lm6HiA02a_odBoxOk 17 ⟨61, 69, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od17_11 :
    lm6HiA02a_odBoxOk 17 ⟨69, 72, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA02a_od17_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA02a_pPos lm6HiA02a_pNeg
      lm6HiA02a_pPosCol lm6HiA02a_pNegCol 1024 1029 2000 2050 2000 17
      36 1 18 1 lm6HiA02a_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od17_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA02a_od18_0 :
    lm6HiA02a_odBoxOk 18 ⟨38, 39, 2, 17, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od18_1 :
    lm6HiA02a_odBoxOk 18 ⟨39, 40, 2, 17, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od18_2 :
    lm6HiA02a_odBoxOk 18 ⟨20, 21, 1, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od18_3 :
    lm6HiA02a_odBoxOk 18 ⟨21, 22, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od18_4 :
    lm6HiA02a_odBoxOk 18 ⟨22, 23, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od18_5 :
    lm6HiA02a_odBoxOk 18 ⟨23, 25, 1, 13, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od18_6 :
    lm6HiA02a_odBoxOk 18 ⟨25, 27, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od18_7 :
    lm6HiA02a_odBoxOk 18 ⟨27, 29, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od18_8 :
    lm6HiA02a_odBoxOk 18 ⟨29, 31, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od18_9 :
    lm6HiA02a_odBoxOk 18 ⟨31, 35, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od18_10 :
    lm6HiA02a_odBoxOk 18 ⟨35, 36, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA02a_od18_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA02a_pPos lm6HiA02a_pNeg
      lm6HiA02a_pPosCol lm6HiA02a_pNegCol 1024 1029 2000 2050 2000 18
      36 1 19 1 lm6HiA02a_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od18_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA02a_od19_0 :
    lm6HiA02a_odBoxOk 19 ⟨40, 41, 2, 16, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od19_1 :
    lm6HiA02a_odBoxOk 19 ⟨41, 42, 2, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od19_2 :
    lm6HiA02a_odBoxOk 19 ⟨21, 22, 1, 15, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od19_3 :
    lm6HiA02a_odBoxOk 19 ⟨22, 23, 1, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od19_4 :
    lm6HiA02a_odBoxOk 19 ⟨23, 24, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od19_5 :
    lm6HiA02a_odBoxOk 19 ⟨24, 26, 1, 12, 9, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od19_6 :
    lm6HiA02a_odBoxOk 19 ⟨26, 28, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od19_7 :
    lm6HiA02a_odBoxOk 19 ⟨28, 30, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od19_8 :
    lm6HiA02a_odBoxOk 19 ⟨30, 32, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od19_9 :
    lm6HiA02a_odBoxOk 19 ⟨32, 36, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA02a_od19_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA02a_pPos lm6HiA02a_pNeg
      lm6HiA02a_pPosCol lm6HiA02a_pNegCol 1024 1029 2000 2050 2000 19
      36 1 20 1 lm6HiA02a_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od19_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA02a_od20_0 :
    lm6HiA02a_odBoxOk 20 ⟨42, 43, 2, 15, 9, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od20_1 :
    lm6HiA02a_odBoxOk 20 ⟨43, 44, 2, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od20_2 :
    lm6HiA02a_odBoxOk 20 ⟨22, 23, 1, 14, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od20_3 :
    lm6HiA02a_odBoxOk 20 ⟨23, 24, 1, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od20_4 :
    lm6HiA02a_odBoxOk 20 ⟨24, 25, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od20_5 :
    lm6HiA02a_odBoxOk 20 ⟨25, 27, 1, 11, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od20_6 :
    lm6HiA02a_odBoxOk 20 ⟨27, 29, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od20_7 :
    lm6HiA02a_odBoxOk 20 ⟨29, 31, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od20_8 :
    lm6HiA02a_odBoxOk 20 ⟨31, 33, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od20_9 :
    lm6HiA02a_odBoxOk 20 ⟨33, 36, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA02a_od20_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA02a_pPos lm6HiA02a_pNeg
      lm6HiA02a_pPosCol lm6HiA02a_pNegCol 1024 1029 2000 2050 2000 20
      36 1 21 1 lm6HiA02a_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od20_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA02a_od21_0 :
    lm6HiA02a_odBoxOk 21 ⟨44, 45, 2, 14, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od21_1 :
    lm6HiA02a_odBoxOk 21 ⟨45, 46, 2, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od21_2 :
    lm6HiA02a_odBoxOk 21 ⟨23, 24, 1, 13, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od21_3 :
    lm6HiA02a_odBoxOk 21 ⟨24, 25, 1, 12, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od21_4 :
    lm6HiA02a_odBoxOk 21 ⟨25, 26, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od21_5 :
    lm6HiA02a_odBoxOk 21 ⟨26, 28, 1, 10, 9, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od21_6 :
    lm6HiA02a_odBoxOk 21 ⟨28, 30, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od21_7 :
    lm6HiA02a_odBoxOk 21 ⟨30, 32, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od21_8 :
    lm6HiA02a_odBoxOk 21 ⟨32, 36, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA02a_od21_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA02a_pPos lm6HiA02a_pNeg
      lm6HiA02a_pPosCol lm6HiA02a_pNegCol 1024 1029 2000 2050 2000 21
      36 1 22 1 lm6HiA02a_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od21_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA02a_od22_0 :
    lm6HiA02a_odBoxOk 22 ⟨46, 47, 2, 13, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od22_1 :
    lm6HiA02a_odBoxOk 22 ⟨47, 48, 2, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od22_2 :
    lm6HiA02a_odBoxOk 22 ⟨24, 25, 1, 12, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od22_3 :
    lm6HiA02a_odBoxOk 22 ⟨25, 26, 1, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od22_4 :
    lm6HiA02a_odBoxOk 22 ⟨26, 27, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od22_5 :
    lm6HiA02a_odBoxOk 22 ⟨27, 29, 1, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od22_6 :
    lm6HiA02a_odBoxOk 22 ⟨29, 31, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od22_7 :
    lm6HiA02a_odBoxOk 22 ⟨31, 33, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od22_8 :
    lm6HiA02a_odBoxOk 22 ⟨33, 36, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA02a_od22_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA02a_pPos lm6HiA02a_pNeg
      lm6HiA02a_pPosCol lm6HiA02a_pNegCol 1024 1029 2000 2050 2000 22
      36 1 23 1 lm6HiA02a_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od22_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA02a_od23_0 :
    lm6HiA02a_odBoxOk 23 ⟨48, 49, 2, 12, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od23_1 :
    lm6HiA02a_odBoxOk 23 ⟨49, 50, 2, 12, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od23_2 :
    lm6HiA02a_odBoxOk 23 ⟨25, 26, 1, 11, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od23_3 :
    lm6HiA02a_odBoxOk 23 ⟨26, 27, 1, 10, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od23_4 :
    lm6HiA02a_odBoxOk 23 ⟨27, 28, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od23_5 :
    lm6HiA02a_odBoxOk 23 ⟨28, 30, 1, 8, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od23_6 :
    lm6HiA02a_odBoxOk 23 ⟨30, 32, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od23_7 :
    lm6HiA02a_odBoxOk 23 ⟨32, 34, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od23_8 :
    lm6HiA02a_odBoxOk 23 ⟨34, 36, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA02a_od23_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA02a_pPos lm6HiA02a_pNeg
      lm6HiA02a_pPosCol lm6HiA02a_pNegCol 1024 1029 2000 2050 2000 23
      36 1 24 1 lm6HiA02a_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od23_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA02a_od24_0 :
    lm6HiA02a_odBoxOk 24 ⟨50, 51, 2, 11, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od24_1 :
    lm6HiA02a_odBoxOk 24 ⟨51, 52, 2, 11, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od24_2 :
    lm6HiA02a_odBoxOk 24 ⟨26, 27, 1, 10, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od24_3 :
    lm6HiA02a_odBoxOk 24 ⟨27, 28, 1, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od24_4 :
    lm6HiA02a_odBoxOk 24 ⟨28, 30, 1, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od24_5 :
    lm6HiA02a_odBoxOk 24 ⟨30, 32, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od24_6 :
    lm6HiA02a_odBoxOk 24 ⟨32, 34, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA02a_od24_7 :
    lm6HiA02a_odBoxOk 24 ⟨34, 36, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA02a_od24_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA02a_pPos lm6HiA02a_pNeg
      lm6HiA02a_pPosCol lm6HiA02a_pNegCol 1024 1029 2000 2050 2000 24
      36 1 25 1 lm6HiA02a_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA02a_od24_7 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
