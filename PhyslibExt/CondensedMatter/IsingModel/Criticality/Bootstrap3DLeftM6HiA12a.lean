/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA12aCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA12aCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA12aEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA12aOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA12aOdd1

/-!
# Mixed Odd Continuum (Final) for `[0.5145, 0.5170] x [1.0000, 1.0250]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [25..34]` for `lm6HiA12a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiA12a_od25_0 :
    lm6HiA12a_odBoxOk 25 ⟨52, 53, 2, 10, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od25_1 :
    lm6HiA12a_odBoxOk 25 ⟨53, 54, 2, 10, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od25_2 :
    lm6HiA12a_odBoxOk 25 ⟨27, 28, 1, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od25_3 :
    lm6HiA12a_odBoxOk 25 ⟨28, 29, 1, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od25_4 :
    lm6HiA12a_odBoxOk 25 ⟨29, 30, 1, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od25_5 :
    lm6HiA12a_odBoxOk 25 ⟨30, 32, 1, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od25_6 :
    lm6HiA12a_odBoxOk 25 ⟨32, 34, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od25_7 :
    lm6HiA12a_odBoxOk 25 ⟨34, 36, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od25_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12a_pPos lm6HiA12a_pNeg
      lm6HiA12a_pPosCol lm6HiA12a_pNegCol 1029 1034 2000 2050 2000 25
      36 1 26 1 lm6HiA12a_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od25_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12a_od26_0 :
    lm6HiA12a_odBoxOk 26 ⟨54, 55, 2, 9, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od26_1 :
    lm6HiA12a_odBoxOk 26 ⟨55, 56, 2, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od26_2 :
    lm6HiA12a_odBoxOk 26 ⟨28, 29, 1, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od26_3 :
    lm6HiA12a_odBoxOk 26 ⟨29, 30, 1, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od26_4 :
    lm6HiA12a_odBoxOk 26 ⟨30, 32, 1, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od26_5 :
    lm6HiA12a_odBoxOk 26 ⟨32, 34, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od26_6 :
    lm6HiA12a_odBoxOk 26 ⟨34, 36, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od26_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12a_pPos lm6HiA12a_pNeg
      lm6HiA12a_pPosCol lm6HiA12a_pNegCol 1029 1034 2000 2050 2000 26
      36 1 27 1 lm6HiA12a_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od26_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12a_od27_0 :
    lm6HiA12a_odBoxOk 27 ⟨56, 57, 2, 8, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od27_1 :
    lm6HiA12a_odBoxOk 27 ⟨57, 58, 2, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od27_2 :
    lm6HiA12a_odBoxOk 27 ⟨29, 30, 1, 7, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od27_3 :
    lm6HiA12a_odBoxOk 27 ⟨30, 31, 1, 6, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od27_4 :
    lm6HiA12a_odBoxOk 27 ⟨31, 33, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od27_5 :
    lm6HiA12a_odBoxOk 27 ⟨66, 69, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od27_6 :
    lm6HiA12a_odBoxOk 27 ⟨69, 72, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od27_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12a_pPos lm6HiA12a_pNeg
      lm6HiA12a_pPosCol lm6HiA12a_pNegCol 1029 1034 2000 2050 2000 27
      36 1 28 1 lm6HiA12a_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od27_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12a_od28_0 :
    lm6HiA12a_odBoxOk 28 ⟨58, 59, 2, 7, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od28_1 :
    lm6HiA12a_odBoxOk 28 ⟨59, 60, 2, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od28_2 :
    lm6HiA12a_odBoxOk 28 ⟨30, 31, 1, 6, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od28_3 :
    lm6HiA12a_odBoxOk 28 ⟨31, 32, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od28_4 :
    lm6HiA12a_odBoxOk 28 ⟨32, 34, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od28_5 :
    lm6HiA12a_odBoxOk 28 ⟨34, 36, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od28_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12a_pPos lm6HiA12a_pNeg
      lm6HiA12a_pPosCol lm6HiA12a_pNegCol 1029 1034 2000 2050 2000 28
      36 1 29 1 lm6HiA12a_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od28_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12a_od29_0 :
    lm6HiA12a_odBoxOk 29 ⟨60, 61, 2, 6, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od29_1 :
    lm6HiA12a_odBoxOk 29 ⟨61, 62, 2, 6, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od29_2 :
    lm6HiA12a_odBoxOk 29 ⟨31, 32, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od29_3 :
    lm6HiA12a_odBoxOk 29 ⟨32, 33, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od29_4 :
    lm6HiA12a_odBoxOk 29 ⟨33, 35, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od29_5 :
    lm6HiA12a_odBoxOk 29 ⟨35, 36, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od29_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12a_pPos lm6HiA12a_pNeg
      lm6HiA12a_pPosCol lm6HiA12a_pNegCol 1029 1034 2000 2050 2000 29
      36 1 30 1 lm6HiA12a_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od29_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12a_od30_0 :
    lm6HiA12a_odBoxOk 30 ⟨62, 63, 2, 5, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od30_1 :
    lm6HiA12a_odBoxOk 30 ⟨63, 64, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od30_2 :
    lm6HiA12a_odBoxOk 30 ⟨32, 33, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od30_3 :
    lm6HiA12a_odBoxOk 30 ⟨33, 35, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od30_4 :
    lm6HiA12a_odBoxOk 30 ⟨35, 36, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od30_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12a_pPos lm6HiA12a_pNeg
      lm6HiA12a_pPosCol lm6HiA12a_pNegCol 1029 1034 2000 2050 2000 30
      36 1 31 1 lm6HiA12a_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od30_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12a_od31_0 :
    lm6HiA12a_odBoxOk 31 ⟨64, 65, 2, 4, 4, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od31_1 :
    lm6HiA12a_odBoxOk 31 ⟨65, 66, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od31_2 :
    lm6HiA12a_odBoxOk 31 ⟨33, 34, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od31_3 :
    lm6HiA12a_odBoxOk 31 ⟨34, 36, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od31_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12a_pPos lm6HiA12a_pNeg
      lm6HiA12a_pPosCol lm6HiA12a_pNegCol 1029 1034 2000 2050 2000 31
      36 1 32 1 lm6HiA12a_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od31_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12a_od32_0 :
    lm6HiA12a_odBoxOk 32 ⟨66, 67, 2, 3, 3, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od32_1 :
    lm6HiA12a_odBoxOk 32 ⟨67, 68, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od32_2 :
    lm6HiA12a_odBoxOk 32 ⟨34, 35, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od32_3 :
    lm6HiA12a_odBoxOk 32 ⟨35, 36, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od32_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12a_pPos lm6HiA12a_pNeg
      lm6HiA12a_pPosCol lm6HiA12a_pNegCol 1029 1034 2000 2050 2000 32
      36 1 33 1 lm6HiA12a_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od32_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12a_od33_0 :
    lm6HiA12a_odBoxOk 33 ⟨68, 69, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od33_1 :
    lm6HiA12a_odBoxOk 33 ⟨69, 70, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od33_2 :
    lm6HiA12a_odBoxOk 33 ⟨35, 36, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od33_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12a_pPos lm6HiA12a_pNeg
      lm6HiA12a_pPosCol lm6HiA12a_pNegCol 1029 1034 2000 2050 2000 33
      36 1 34 1 lm6HiA12a_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od33_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12a_od34_0 :
    lm6HiA12a_odBoxOk 34 ⟨70, 71, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od34_1 :
    lm6HiA12a_odBoxOk 34 ⟨71, 72, 2, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od34_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12a_pPos lm6HiA12a_pNeg
      lm6HiA12a_pPosCol lm6HiA12a_pNegCol 1029 1034 2000 2050 2000 34
      36 1 35 1 lm6HiA12a_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od34_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12a_odd_ok :
    checkOddContinuumFast s20_scale 7 s20_sqrt2I
      lm6HiA12a_pPos lm6HiA12a_pNeg
      lm6HiA12a_pPosCol lm6HiA12a_pNegCol 1029 1034 2000 2050 2000
      36 1 lm6HiA12a_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact lm6HiA12a_od0_ok
  | 1 => exact lm6HiA12a_od1_ok
  | 2 => exact lm6HiA12a_od2_ok
  | 3 => exact lm6HiA12a_od3_ok
  | 4 => exact lm6HiA12a_od4_ok
  | 5 => exact lm6HiA12a_od5_ok
  | 6 => exact lm6HiA12a_od6_ok
  | 7 => exact lm6HiA12a_od7_ok
  | 8 => exact lm6HiA12a_od8_ok
  | 9 => exact lm6HiA12a_od9_ok
  | 10 => exact lm6HiA12a_od10_ok
  | 11 => exact lm6HiA12a_od11_ok
  | 12 => exact lm6HiA12a_od12_ok
  | 13 => exact lm6HiA12a_od13_ok
  | 14 => exact lm6HiA12a_od14_ok
  | 15 => exact lm6HiA12a_od15_ok
  | 16 => exact lm6HiA12a_od16_ok
  | 17 => exact lm6HiA12a_od17_ok
  | 18 => exact lm6HiA12a_od18_ok
  | 19 => exact lm6HiA12a_od19_ok
  | 20 => exact lm6HiA12a_od20_ok
  | 21 => exact lm6HiA12a_od21_ok
  | 22 => exact lm6HiA12a_od22_ok
  | 23 => exact lm6HiA12a_od23_ok
  | 24 => exact lm6HiA12a_od24_ok
  | 25 => exact lm6HiA12a_od25_ok
  | 26 => exact lm6HiA12a_od26_ok
  | 27 => exact lm6HiA12a_od27_ok
  | 28 => exact lm6HiA12a_od28_ok
  | 29 => exact lm6HiA12a_od29_ok
  | 30 => exact lm6HiA12a_od30_ok
  | 31 => exact lm6HiA12a_od31_ok
  | 32 => exact lm6HiA12a_od32_ok
  | 33 => exact lm6HiA12a_od33_ok
  | 34 => exact lm6HiA12a_od34_ok
  | _ + 35 => simp [lm6HiA12a_oddSpins] at hℓ

theorem lm6HiA12a_excluded.{u, v} {ds de : ℝ}
    (hs0 : (1029 : ℝ) / 2000 ≤ ds) (hs1 : ds ≤ (1034 : ℝ) / 2000)
    (he0 : (2000 : ℝ) / 2000 ≤ de) (he1 : de ≤ (2050 : ℝ) / 2000) :
    ¬ isingMixedODE.{u, v} 7 (by decide) ds de :=
  lm6HiA12a_excluded_of_parts
    lm6HiA12a_coneE_ok lm6HiA12a_coneP_ok lm6HiA12a_coneN_ok
    lm6HiA12a_even_ok
    lm6HiA12a_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
