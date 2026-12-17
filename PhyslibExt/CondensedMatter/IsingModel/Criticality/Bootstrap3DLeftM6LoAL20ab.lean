/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAL20abCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAL20abEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAL20abOdd0

/-!
# Mixed Odd Continuum (Final) for `[0.5132, 0.5145] x [0.5200, 0.5275]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..18]` for `lm6LoAL20ab` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6LoAL20ab_od7_0 :
    lm6LoAL20ab_odBoxOk 7 ⟨16, 17, 2, 12, 5, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od7_1 :
    lm6LoAL20ab_odBoxOk 7 ⟨17, 18, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od7_2 :
    lm6LoAL20ab_odBoxOk 7 ⟨18, 19, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od7_3 :
    lm6LoAL20ab_odBoxOk 7 ⟨19, 21, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od7_4 :
    lm6LoAL20ab_odBoxOk 7 ⟨21, 23, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od7_5 :
    lm6LoAL20ab_odBoxOk 7 ⟨23, 25, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od7_6 :
    lm6LoAL20ab_odBoxOk 7 ⟨25, 27, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od7_7 :
    lm6LoAL20ab_odBoxOk 7 ⟨27, 29, 2, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od7_8 :
    lm6LoAL20ab_odBoxOk 7 ⟨29, 33, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od7_9 :
    lm6LoAL20ab_odBoxOk 7 ⟨66, 73, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od7_10 :
    lm6LoAL20ab_odBoxOk 7 ⟨73, 80, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od7_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I
      lm6LoAL20ab_pPos lm6LoAL20ab_pNeg
      lm6LoAL20ab_pPosCol lm6LoAL20ab_pNegCol 2053 2058 2080 2110 4000 7
      20 1 8 1 lm6LoAL20ab_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od7_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAL20ab_od8_0 :
    lm6LoAL20ab_odBoxOk 8 ⟨18, 19, 2, 11, 5, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od8_1 :
    lm6LoAL20ab_odBoxOk 8 ⟨19, 20, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od8_2 :
    lm6LoAL20ab_odBoxOk 8 ⟨20, 21, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od8_3 :
    lm6LoAL20ab_odBoxOk 8 ⟨21, 23, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od8_4 :
    lm6LoAL20ab_odBoxOk 8 ⟨23, 25, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od8_5 :
    lm6LoAL20ab_odBoxOk 8 ⟨25, 27, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od8_6 :
    lm6LoAL20ab_odBoxOk 8 ⟨27, 29, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od8_7 :
    lm6LoAL20ab_odBoxOk 8 ⟨29, 33, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od8_8 :
    lm6LoAL20ab_odBoxOk 8 ⟨66, 73, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od8_9 :
    lm6LoAL20ab_odBoxOk 8 ⟨73, 80, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od8_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I
      lm6LoAL20ab_pPos lm6LoAL20ab_pNeg
      lm6LoAL20ab_pPosCol lm6LoAL20ab_pNegCol 2053 2058 2080 2110 4000 8
      20 1 9 1 lm6LoAL20ab_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od8_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAL20ab_od9_0 :
    lm6LoAL20ab_odBoxOk 9 ⟨20, 21, 2, 10, 4, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od9_1 :
    lm6LoAL20ab_odBoxOk 9 ⟨21, 22, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od9_2 :
    lm6LoAL20ab_odBoxOk 9 ⟨22, 23, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od9_3 :
    lm6LoAL20ab_odBoxOk 9 ⟨23, 25, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od9_4 :
    lm6LoAL20ab_odBoxOk 9 ⟨25, 27, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od9_5 :
    lm6LoAL20ab_odBoxOk 9 ⟨27, 29, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od9_6 :
    lm6LoAL20ab_odBoxOk 9 ⟨29, 31, 2, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od9_7 :
    lm6LoAL20ab_odBoxOk 9 ⟨31, 35, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od9_8 :
    lm6LoAL20ab_odBoxOk 9 ⟨35, 40, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od9_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I
      lm6LoAL20ab_pPos lm6LoAL20ab_pNeg
      lm6LoAL20ab_pPosCol lm6LoAL20ab_pNegCol 2053 2058 2080 2110 4000 9
      20 1 10 1 lm6LoAL20ab_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od9_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAL20ab_od10_0 :
    lm6LoAL20ab_odBoxOk 10 ⟨22, 23, 2, 9, 4, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od10_1 :
    lm6LoAL20ab_odBoxOk 10 ⟨23, 24, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od10_2 :
    lm6LoAL20ab_odBoxOk 10 ⟨12, 13, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od10_3 :
    lm6LoAL20ab_odBoxOk 10 ⟨13, 14, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od10_4 :
    lm6LoAL20ab_odBoxOk 10 ⟨14, 15, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od10_5 :
    lm6LoAL20ab_odBoxOk 10 ⟨15, 17, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od10_6 :
    lm6LoAL20ab_odBoxOk 10 ⟨34, 37, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od10_7 :
    lm6LoAL20ab_odBoxOk 10 ⟨37, 40, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od10_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I
      lm6LoAL20ab_pPos lm6LoAL20ab_pNeg
      lm6LoAL20ab_pPosCol lm6LoAL20ab_pNegCol 2053 2058 2080 2110 4000 10
      20 1 11 1 lm6LoAL20ab_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od10_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAL20ab_od11_0 :
    lm6LoAL20ab_odBoxOk 11 ⟨24, 25, 2, 8, 4, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od11_1 :
    lm6LoAL20ab_odBoxOk 11 ⟨25, 26, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od11_2 :
    lm6LoAL20ab_odBoxOk 11 ⟨13, 14, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od11_3 :
    lm6LoAL20ab_odBoxOk 11 ⟨14, 15, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od11_4 :
    lm6LoAL20ab_odBoxOk 11 ⟨15, 16, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od11_5 :
    lm6LoAL20ab_odBoxOk 11 ⟨16, 18, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od11_6 :
    lm6LoAL20ab_odBoxOk 11 ⟨18, 20, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od11_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I
      lm6LoAL20ab_pPos lm6LoAL20ab_pNeg
      lm6LoAL20ab_pPosCol lm6LoAL20ab_pNegCol 2053 2058 2080 2110 4000 11
      20 1 12 1 lm6LoAL20ab_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od11_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAL20ab_od12_0 :
    lm6LoAL20ab_odBoxOk 12 ⟨26, 27, 2, 7, 4, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od12_1 :
    lm6LoAL20ab_odBoxOk 12 ⟨27, 28, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od12_2 :
    lm6LoAL20ab_odBoxOk 12 ⟨14, 15, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od12_3 :
    lm6LoAL20ab_odBoxOk 12 ⟨15, 16, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od12_4 :
    lm6LoAL20ab_odBoxOk 12 ⟨16, 18, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od12_5 :
    lm6LoAL20ab_odBoxOk 12 ⟨18, 20, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od12_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I
      lm6LoAL20ab_pPos lm6LoAL20ab_pNeg
      lm6LoAL20ab_pPosCol lm6LoAL20ab_pNegCol 2053 2058 2080 2110 4000 12
      20 1 13 1 lm6LoAL20ab_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od12_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAL20ab_od13_0 :
    lm6LoAL20ab_odBoxOk 13 ⟨28, 29, 2, 6, 4, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od13_1 :
    lm6LoAL20ab_odBoxOk 13 ⟨29, 30, 2, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od13_2 :
    lm6LoAL20ab_odBoxOk 13 ⟨15, 16, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od13_3 :
    lm6LoAL20ab_odBoxOk 13 ⟨16, 17, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od13_4 :
    lm6LoAL20ab_odBoxOk 13 ⟨17, 19, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od13_5 :
    lm6LoAL20ab_odBoxOk 13 ⟨19, 20, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od13_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I
      lm6LoAL20ab_pPos lm6LoAL20ab_pNeg
      lm6LoAL20ab_pPosCol lm6LoAL20ab_pNegCol 2053 2058 2080 2110 4000 13
      20 1 14 1 lm6LoAL20ab_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od13_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAL20ab_od14_0 :
    lm6LoAL20ab_odBoxOk 14 ⟨30, 31, 2, 5, 4, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od14_1 :
    lm6LoAL20ab_odBoxOk 14 ⟨31, 32, 2, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od14_2 :
    lm6LoAL20ab_odBoxOk 14 ⟨16, 17, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od14_3 :
    lm6LoAL20ab_odBoxOk 14 ⟨17, 18, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od14_4 :
    lm6LoAL20ab_odBoxOk 14 ⟨18, 20, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od14_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I
      lm6LoAL20ab_pPos lm6LoAL20ab_pNeg
      lm6LoAL20ab_pPosCol lm6LoAL20ab_pNegCol 2053 2058 2080 2110 4000 14
      20 1 15 1 lm6LoAL20ab_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od14_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAL20ab_od15_0 :
    lm6LoAL20ab_odBoxOk 15 ⟨32, 33, 2, 4, 3, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od15_1 :
    lm6LoAL20ab_odBoxOk 15 ⟨33, 34, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od15_2 :
    lm6LoAL20ab_odBoxOk 15 ⟨17, 18, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od15_3 :
    lm6LoAL20ab_odBoxOk 15 ⟨18, 19, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od15_4 :
    lm6LoAL20ab_odBoxOk 15 ⟨19, 20, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od15_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I
      lm6LoAL20ab_pPos lm6LoAL20ab_pNeg
      lm6LoAL20ab_pPosCol lm6LoAL20ab_pNegCol 2053 2058 2080 2110 4000 15
      20 1 16 1 lm6LoAL20ab_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od15_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAL20ab_od16_0 :
    lm6LoAL20ab_odBoxOk 16 ⟨34, 35, 2, 3, 3, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od16_1 :
    lm6LoAL20ab_odBoxOk 16 ⟨35, 37, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od16_2 :
    lm6LoAL20ab_odBoxOk 16 ⟨37, 40, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od16_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I
      lm6LoAL20ab_pPos lm6LoAL20ab_pNeg
      lm6LoAL20ab_pPosCol lm6LoAL20ab_pNegCol 2053 2058 2080 2110 4000 16
      20 1 17 1 lm6LoAL20ab_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od16_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAL20ab_od17_0 :
    lm6LoAL20ab_odBoxOk 17 ⟨36, 37, 2, 2, 2, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od17_1 :
    lm6LoAL20ab_odBoxOk 17 ⟨37, 39, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od17_2 :
    lm6LoAL20ab_odBoxOk 17 ⟨39, 40, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od17_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I
      lm6LoAL20ab_pPos lm6LoAL20ab_pNeg
      lm6LoAL20ab_pPosCol lm6LoAL20ab_pNegCol 2053 2058 2080 2110 4000 17
      20 1 18 1 lm6LoAL20ab_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od17_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAL20ab_od18_0 :
    lm6LoAL20ab_odBoxOk 18 ⟨38, 39, 2, 2, 2, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od18_1 :
    lm6LoAL20ab_odBoxOk 18 ⟨39, 40, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od18_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I
      lm6LoAL20ab_pPos lm6LoAL20ab_pNeg
      lm6LoAL20ab_pPosCol lm6LoAL20ab_pNegCol 2053 2058 2080 2110 4000 18
      20 1 19 1 lm6LoAL20ab_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od18_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAL20ab_odd_ok :
    checkOddContinuumFast s20_scale 9 s20_sqrt2I
      lm6LoAL20ab_pPos lm6LoAL20ab_pNeg
      lm6LoAL20ab_pPosCol lm6LoAL20ab_pNegCol 2053 2058 2080 2110 4000
      20 1 lm6LoAL20ab_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact lm6LoAL20ab_od0_ok
  | 1 => exact lm6LoAL20ab_od1_ok
  | 2 => exact lm6LoAL20ab_od2_ok
  | 3 => exact lm6LoAL20ab_od3_ok
  | 4 => exact lm6LoAL20ab_od4_ok
  | 5 => exact lm6LoAL20ab_od5_ok
  | 6 => exact lm6LoAL20ab_od6_ok
  | 7 => exact lm6LoAL20ab_od7_ok
  | 8 => exact lm6LoAL20ab_od8_ok
  | 9 => exact lm6LoAL20ab_od9_ok
  | 10 => exact lm6LoAL20ab_od10_ok
  | 11 => exact lm6LoAL20ab_od11_ok
  | 12 => exact lm6LoAL20ab_od12_ok
  | 13 => exact lm6LoAL20ab_od13_ok
  | 14 => exact lm6LoAL20ab_od14_ok
  | 15 => exact lm6LoAL20ab_od15_ok
  | 16 => exact lm6LoAL20ab_od16_ok
  | 17 => exact lm6LoAL20ab_od17_ok
  | 18 => exact lm6LoAL20ab_od18_ok
  | _ + 19 => simp [lm6LoAL20ab_oddSpins] at hℓ

theorem lm6LoAL20ab_excluded.{u, v} {ds de : ℝ}
    (hs0 : (2053 : ℝ) / 4000 ≤ ds) (hs1 : ds ≤ (2058 : ℝ) / 4000)
    (he0 : (2080 : ℝ) / 4000 ≤ de) (he1 : de ≤ (2110 : ℝ) / 4000) :
    ¬ isingMixedODE.{u, v} 9 (by decide) ds de :=
  lm6LoAL20ab_excluded_of_cont
    lm6LoAL20ab_even_ok
    lm6LoAL20ab_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
