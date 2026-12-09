/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAT1bbCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAT1bbEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAT1bbOdd0

/-!
# Mixed Odd Continuum (Final) for `[0.5090, 0.5120] x [0.6813, 0.7000]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..18]` for `lm3LoAT1bb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3LoAT1bb_od9_0 :
    lm3LoAT1bb_odBoxOk 9 ⟨20, 21, 2, 10, 4, 3, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od9_1 :
    lm3LoAT1bb_odBoxOk 9 ⟨21, 22, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od9_2 :
    lm3LoAT1bb_odBoxOk 9 ⟨11, 12, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od9_3 :
    lm3LoAT1bb_odBoxOk 9 ⟨12, 13, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od9_4 :
    lm3LoAT1bb_odBoxOk 9 ⟨13, 14, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od9_5 :
    lm3LoAT1bb_odBoxOk 9 ⟨14, 16, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od9_6 :
    lm3LoAT1bb_odBoxOk 9 ⟨16, 18, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od9_7 :
    lm3LoAT1bb_odBoxOk 9 ⟨18, 20, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od9_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT1bb_pPos lm3LoAT1bb_pNeg
      lm3LoAT1bb_pPosCol lm3LoAT1bb_pNegCol 2036 2048 2725 2800 4000 9
      20 1 10 1 lm3LoAT1bb_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od9_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAT1bb_od10_0 :
    lm3LoAT1bb_odBoxOk 10 ⟨22, 23, 2, 9, 4, 3, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od10_1 :
    lm3LoAT1bb_odBoxOk 10 ⟨23, 24, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od10_2 :
    lm3LoAT1bb_odBoxOk 10 ⟨12, 13, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od10_3 :
    lm3LoAT1bb_odBoxOk 10 ⟨13, 14, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od10_4 :
    lm3LoAT1bb_odBoxOk 10 ⟨14, 15, 1, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od10_5 :
    lm3LoAT1bb_odBoxOk 10 ⟨15, 17, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od10_6 :
    lm3LoAT1bb_odBoxOk 10 ⟨17, 20, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od10_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT1bb_pPos lm3LoAT1bb_pNeg
      lm3LoAT1bb_pPosCol lm3LoAT1bb_pNegCol 2036 2048 2725 2800 4000 10
      20 1 11 1 lm3LoAT1bb_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od10_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAT1bb_od11_0 :
    lm3LoAT1bb_odBoxOk 11 ⟨24, 25, 2, 8, 4, 3, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od11_1 :
    lm3LoAT1bb_odBoxOk 11 ⟨25, 26, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od11_2 :
    lm3LoAT1bb_odBoxOk 11 ⟨13, 14, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od11_3 :
    lm3LoAT1bb_odBoxOk 11 ⟨14, 15, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od11_4 :
    lm3LoAT1bb_odBoxOk 11 ⟨15, 17, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od11_5 :
    lm3LoAT1bb_odBoxOk 11 ⟨34, 37, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od11_6 :
    lm3LoAT1bb_odBoxOk 11 ⟨37, 40, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od11_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT1bb_pPos lm3LoAT1bb_pNeg
      lm3LoAT1bb_pPosCol lm3LoAT1bb_pNegCol 2036 2048 2725 2800 4000 11
      20 1 12 1 lm3LoAT1bb_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od11_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAT1bb_od12_0 :
    lm3LoAT1bb_odBoxOk 12 ⟨26, 27, 2, 7, 4, 3, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od12_1 :
    lm3LoAT1bb_odBoxOk 12 ⟨27, 28, 2, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od12_2 :
    lm3LoAT1bb_odBoxOk 12 ⟨14, 15, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od12_3 :
    lm3LoAT1bb_odBoxOk 12 ⟨15, 16, 1, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od12_4 :
    lm3LoAT1bb_odBoxOk 12 ⟨16, 18, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od12_5 :
    lm3LoAT1bb_odBoxOk 12 ⟨18, 20, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od12_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT1bb_pPos lm3LoAT1bb_pNeg
      lm3LoAT1bb_pPosCol lm3LoAT1bb_pNegCol 2036 2048 2725 2800 4000 12
      20 1 13 1 lm3LoAT1bb_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od12_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAT1bb_od13_0 :
    lm3LoAT1bb_odBoxOk 13 ⟨28, 29, 2, 6, 4, 3, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od13_1 :
    lm3LoAT1bb_odBoxOk 13 ⟨29, 30, 2, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od13_2 :
    lm3LoAT1bb_odBoxOk 13 ⟨15, 16, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od13_3 :
    lm3LoAT1bb_odBoxOk 13 ⟨16, 17, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od13_4 :
    lm3LoAT1bb_odBoxOk 13 ⟨17, 19, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od13_5 :
    lm3LoAT1bb_odBoxOk 13 ⟨19, 20, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od13_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT1bb_pPos lm3LoAT1bb_pNeg
      lm3LoAT1bb_pPosCol lm3LoAT1bb_pNegCol 2036 2048 2725 2800 4000 13
      20 1 14 1 lm3LoAT1bb_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od13_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAT1bb_od14_0 :
    lm3LoAT1bb_odBoxOk 14 ⟨30, 31, 2, 5, 4, 3, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od14_1 :
    lm3LoAT1bb_odBoxOk 14 ⟨31, 32, 2, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od14_2 :
    lm3LoAT1bb_odBoxOk 14 ⟨16, 17, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od14_3 :
    lm3LoAT1bb_odBoxOk 14 ⟨17, 19, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od14_4 :
    lm3LoAT1bb_odBoxOk 14 ⟨19, 20, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od14_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT1bb_pPos lm3LoAT1bb_pNeg
      lm3LoAT1bb_pPosCol lm3LoAT1bb_pNegCol 2036 2048 2725 2800 4000 14
      20 1 15 1 lm3LoAT1bb_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od14_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAT1bb_od15_0 :
    lm3LoAT1bb_odBoxOk 15 ⟨32, 33, 2, 4, 3, 3, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od15_1 :
    lm3LoAT1bb_odBoxOk 15 ⟨33, 34, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od15_2 :
    lm3LoAT1bb_odBoxOk 15 ⟨17, 18, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od15_3 :
    lm3LoAT1bb_odBoxOk 15 ⟨18, 20, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od15_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT1bb_pPos lm3LoAT1bb_pNeg
      lm3LoAT1bb_pPosCol lm3LoAT1bb_pNegCol 2036 2048 2725 2800 4000 15
      20 1 16 1 lm3LoAT1bb_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od15_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAT1bb_od16_0 :
    lm3LoAT1bb_odBoxOk 16 ⟨34, 35, 2, 3, 3, 3, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od16_1 :
    lm3LoAT1bb_odBoxOk 16 ⟨35, 36, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od16_2 :
    lm3LoAT1bb_odBoxOk 16 ⟨18, 19, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od16_3 :
    lm3LoAT1bb_odBoxOk 16 ⟨19, 20, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od16_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT1bb_pPos lm3LoAT1bb_pNeg
      lm3LoAT1bb_pPosCol lm3LoAT1bb_pNegCol 2036 2048 2725 2800 4000 16
      20 1 17 1 lm3LoAT1bb_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od16_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAT1bb_od17_0 :
    lm3LoAT1bb_odBoxOk 17 ⟨36, 37, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od17_1 :
    lm3LoAT1bb_odBoxOk 17 ⟨37, 38, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od17_2 :
    lm3LoAT1bb_odBoxOk 17 ⟨19, 20, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od17_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT1bb_pPos lm3LoAT1bb_pNeg
      lm3LoAT1bb_pPosCol lm3LoAT1bb_pNegCol 2036 2048 2725 2800 4000 17
      20 1 18 1 lm3LoAT1bb_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od17_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAT1bb_od18_0 :
    lm3LoAT1bb_odBoxOk 18 ⟨38, 39, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od18_1 :
    lm3LoAT1bb_odBoxOk 18 ⟨39, 40, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1bb_od18_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT1bb_pPos lm3LoAT1bb_pNeg
      lm3LoAT1bb_pPosCol lm3LoAT1bb_pNegCol 2036 2048 2725 2800 4000 18
      20 1 19 1 lm3LoAT1bb_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1bb_od18_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAT1bb_odd_ok :
    checkOddContinuumFast s20_scale 7 s20_sqrt2I
      lm3LoAT1bb_pPos lm3LoAT1bb_pNeg
      lm3LoAT1bb_pPosCol lm3LoAT1bb_pNegCol 2036 2048 2725 2800 4000
      20 1 lm3LoAT1bb_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact lm3LoAT1bb_od0_ok
  | 1 => exact lm3LoAT1bb_od1_ok
  | 2 => exact lm3LoAT1bb_od2_ok
  | 3 => exact lm3LoAT1bb_od3_ok
  | 4 => exact lm3LoAT1bb_od4_ok
  | 5 => exact lm3LoAT1bb_od5_ok
  | 6 => exact lm3LoAT1bb_od6_ok
  | 7 => exact lm3LoAT1bb_od7_ok
  | 8 => exact lm3LoAT1bb_od8_ok
  | 9 => exact lm3LoAT1bb_od9_ok
  | 10 => exact lm3LoAT1bb_od10_ok
  | 11 => exact lm3LoAT1bb_od11_ok
  | 12 => exact lm3LoAT1bb_od12_ok
  | 13 => exact lm3LoAT1bb_od13_ok
  | 14 => exact lm3LoAT1bb_od14_ok
  | 15 => exact lm3LoAT1bb_od15_ok
  | 16 => exact lm3LoAT1bb_od16_ok
  | 17 => exact lm3LoAT1bb_od17_ok
  | 18 => exact lm3LoAT1bb_od18_ok
  | _ + 19 => simp [lm3LoAT1bb_oddSpins] at hℓ

theorem lm3LoAT1bb_excluded.{u, v} {ds de : ℝ}
    (hs0 : (2036 : ℝ) / 4000 ≤ ds) (hs1 : ds ≤ (2048 : ℝ) / 4000)
    (he0 : (2725 : ℝ) / 4000 ≤ de) (he1 : de ≤ (2800 : ℝ) / 4000) :
    ¬ isingMixedODE.{u, v} 7 (by decide) ds de :=
  lm3LoAT1bb_excluded_of_cont lm3LoAT1bb_even_ok lm3LoAT1bb_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
