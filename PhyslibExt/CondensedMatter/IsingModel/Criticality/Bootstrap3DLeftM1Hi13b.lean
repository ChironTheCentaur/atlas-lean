/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13bCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13bCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13bEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13bOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13bOdd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13bOdd2

/-!
# Mixed Odd Continuum (Final) for `[0.5045, 0.5060] x [1.0450, 1.0900]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [25..34]` for `lm1Hi13b` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi13b_od25_0 :
    lm1Hi13b_odBoxOk 25 ⟨52, 53, 2, 10, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od25_1 :
    lm1Hi13b_odBoxOk 25 ⟨106, 107, 4, 10, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od25_2 :
    lm1Hi13b_odBoxOk 25 ⟨107, 109, 4, 10, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od25_3 :
    lm1Hi13b_odBoxOk 25 ⟨109, 111, 4, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od25_4 :
    lm1Hi13b_odBoxOk 25 ⟨111, 115, 4, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od25_5 :
    lm1Hi13b_odBoxOk 25 ⟨115, 119, 4, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od25_6 :
    lm1Hi13b_odBoxOk 25 ⟨119, 127, 4, 7, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od25_7 :
    lm1Hi13b_odBoxOk 25 ⟨127, 135, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od25_8 :
    lm1Hi13b_odBoxOk 25 ⟨135, 144, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od25_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13b_pPos lm1Hi13b_pNeg
      lm1Hi13b_pPosCol lm1Hi13b_pNegCol 1009 1012 2090 2180 2000 25
      36 1 26 1 lm1Hi13b_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od25_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13b_od26_0 :
    lm1Hi13b_odBoxOk 26 ⟨54, 55, 2, 9, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od26_1 :
    lm1Hi13b_odBoxOk 26 ⟨55, 56, 2, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od26_2 :
    lm1Hi13b_odBoxOk 26 ⟨28, 29, 1, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od26_3 :
    lm1Hi13b_odBoxOk 26 ⟨29, 30, 1, 7, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od26_4 :
    lm1Hi13b_odBoxOk 26 ⟨30, 31, 1, 6, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od26_5 :
    lm1Hi13b_odBoxOk 26 ⟨31, 33, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od26_6 :
    lm1Hi13b_odBoxOk 26 ⟨33, 36, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od26_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13b_pPos lm1Hi13b_pNeg
      lm1Hi13b_pPosCol lm1Hi13b_pNegCol 1009 1012 2090 2180 2000 26
      36 1 27 1 lm1Hi13b_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od26_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13b_od27_0 :
    lm1Hi13b_odBoxOk 27 ⟨56, 57, 2, 8, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od27_1 :
    lm1Hi13b_odBoxOk 27 ⟨57, 58, 2, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od27_2 :
    lm1Hi13b_odBoxOk 27 ⟨58, 59, 2, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od27_3 :
    lm1Hi13b_odBoxOk 27 ⟨59, 61, 2, 7, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od27_4 :
    lm1Hi13b_odBoxOk 27 ⟨61, 63, 2, 6, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od27_5 :
    lm1Hi13b_odBoxOk 27 ⟨63, 65, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od27_6 :
    lm1Hi13b_odBoxOk 27 ⟨65, 69, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od27_7 :
    lm1Hi13b_odBoxOk 27 ⟨69, 72, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od27_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13b_pPos lm1Hi13b_pNeg
      lm1Hi13b_pPosCol lm1Hi13b_pNegCol 1009 1012 2090 2180 2000 27
      36 1 28 1 lm1Hi13b_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od27_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13b_od28_0 :
    lm1Hi13b_odBoxOk 28 ⟨58, 59, 2, 7, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od28_1 :
    lm1Hi13b_odBoxOk 28 ⟨59, 60, 2, 7, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od28_2 :
    lm1Hi13b_odBoxOk 28 ⟨30, 31, 1, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od28_3 :
    lm1Hi13b_odBoxOk 28 ⟨31, 32, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od28_4 :
    lm1Hi13b_odBoxOk 28 ⟨32, 33, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od28_5 :
    lm1Hi13b_odBoxOk 28 ⟨33, 35, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od28_6 :
    lm1Hi13b_odBoxOk 28 ⟨35, 36, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od28_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13b_pPos lm1Hi13b_pNeg
      lm1Hi13b_pPosCol lm1Hi13b_pNegCol 1009 1012 2090 2180 2000 28
      36 1 29 1 lm1Hi13b_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od28_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13b_od29_0 :
    lm1Hi13b_odBoxOk 29 ⟨60, 61, 2, 6, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od29_1 :
    lm1Hi13b_odBoxOk 29 ⟨61, 62, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od29_2 :
    lm1Hi13b_odBoxOk 29 ⟨62, 63, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od29_3 :
    lm1Hi13b_odBoxOk 29 ⟨63, 65, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od29_4 :
    lm1Hi13b_odBoxOk 29 ⟨65, 67, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od29_5 :
    lm1Hi13b_odBoxOk 29 ⟨67, 71, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od29_6 :
    lm1Hi13b_odBoxOk 29 ⟨71, 72, 2, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od29_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13b_pPos lm1Hi13b_pNeg
      lm1Hi13b_pPosCol lm1Hi13b_pNegCol 1009 1012 2090 2180 2000 29
      36 1 30 1 lm1Hi13b_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od29_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13b_od30_0 :
    lm1Hi13b_odBoxOk 30 ⟨62, 63, 2, 5, 5, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od30_1 :
    lm1Hi13b_odBoxOk 30 ⟨63, 64, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od30_2 :
    lm1Hi13b_odBoxOk 30 ⟨32, 33, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od30_3 :
    lm1Hi13b_odBoxOk 30 ⟨33, 34, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od30_4 :
    lm1Hi13b_odBoxOk 30 ⟨34, 36, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od30_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13b_pPos lm1Hi13b_pNeg
      lm1Hi13b_pPosCol lm1Hi13b_pNegCol 1009 1012 2090 2180 2000 30
      36 1 31 1 lm1Hi13b_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od30_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13b_od31_0 :
    lm1Hi13b_odBoxOk 31 ⟨64, 65, 2, 4, 4, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od31_1 :
    lm1Hi13b_odBoxOk 31 ⟨65, 66, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od31_2 :
    lm1Hi13b_odBoxOk 31 ⟨33, 34, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od31_3 :
    lm1Hi13b_odBoxOk 31 ⟨34, 35, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od31_4 :
    lm1Hi13b_odBoxOk 31 ⟨35, 36, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od31_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13b_pPos lm1Hi13b_pNeg
      lm1Hi13b_pPosCol lm1Hi13b_pNegCol 1009 1012 2090 2180 2000 31
      36 1 32 1 lm1Hi13b_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od31_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13b_od32_0 :
    lm1Hi13b_odBoxOk 32 ⟨66, 67, 2, 3, 3, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od32_1 :
    lm1Hi13b_odBoxOk 32 ⟨67, 68, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od32_2 :
    lm1Hi13b_odBoxOk 32 ⟨34, 35, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od32_3 :
    lm1Hi13b_odBoxOk 32 ⟨35, 36, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od32_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13b_pPos lm1Hi13b_pNeg
      lm1Hi13b_pPosCol lm1Hi13b_pNegCol 1009 1012 2090 2180 2000 32
      36 1 33 1 lm1Hi13b_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od32_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13b_od33_0 :
    lm1Hi13b_odBoxOk 33 ⟨68, 69, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od33_1 :
    lm1Hi13b_odBoxOk 33 ⟨69, 70, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od33_2 :
    lm1Hi13b_odBoxOk 33 ⟨35, 36, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od33_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13b_pPos lm1Hi13b_pNeg
      lm1Hi13b_pPosCol lm1Hi13b_pNegCol 1009 1012 2090 2180 2000 33
      36 1 34 1 lm1Hi13b_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od33_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13b_od34_0 :
    lm1Hi13b_odBoxOk 34 ⟨70, 71, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od34_1 :
    lm1Hi13b_odBoxOk 34 ⟨71, 72, 2, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13b_od34_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13b_pPos lm1Hi13b_pNeg
      lm1Hi13b_pPosCol lm1Hi13b_pNegCol 1009 1012 2090 2180 2000 34
      36 1 35 1 lm1Hi13b_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13b_od34_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13b_odd_ok :
    checkOddContinuumFast s20_scale 7 s20_sqrt2I
      lm1Hi13b_pPos lm1Hi13b_pNeg
      lm1Hi13b_pPosCol lm1Hi13b_pNegCol 1009 1012 2090 2180 2000
      36 1 lm1Hi13b_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact lm1Hi13b_od0_ok
  | 1 => exact lm1Hi13b_od1_ok
  | 2 => exact lm1Hi13b_od2_ok
  | 3 => exact lm1Hi13b_od3_ok
  | 4 => exact lm1Hi13b_od4_ok
  | 5 => exact lm1Hi13b_od5_ok
  | 6 => exact lm1Hi13b_od6_ok
  | 7 => exact lm1Hi13b_od7_ok
  | 8 => exact lm1Hi13b_od8_ok
  | 9 => exact lm1Hi13b_od9_ok
  | 10 => exact lm1Hi13b_od10_ok
  | 11 => exact lm1Hi13b_od11_ok
  | 12 => exact lm1Hi13b_od12_ok
  | 13 => exact lm1Hi13b_od13_ok
  | 14 => exact lm1Hi13b_od14_ok
  | 15 => exact lm1Hi13b_od15_ok
  | 16 => exact lm1Hi13b_od16_ok
  | 17 => exact lm1Hi13b_od17_ok
  | 18 => exact lm1Hi13b_od18_ok
  | 19 => exact lm1Hi13b_od19_ok
  | 20 => exact lm1Hi13b_od20_ok
  | 21 => exact lm1Hi13b_od21_ok
  | 22 => exact lm1Hi13b_od22_ok
  | 23 => exact lm1Hi13b_od23_ok
  | 24 => exact lm1Hi13b_od24_ok
  | 25 => exact lm1Hi13b_od25_ok
  | 26 => exact lm1Hi13b_od26_ok
  | 27 => exact lm1Hi13b_od27_ok
  | 28 => exact lm1Hi13b_od28_ok
  | 29 => exact lm1Hi13b_od29_ok
  | 30 => exact lm1Hi13b_od30_ok
  | 31 => exact lm1Hi13b_od31_ok
  | 32 => exact lm1Hi13b_od32_ok
  | 33 => exact lm1Hi13b_od33_ok
  | 34 => exact lm1Hi13b_od34_ok
  | _ + 35 => simp [lm1Hi13b_oddSpins] at hℓ

theorem lm1Hi13b_excluded.{u, v} {ds de : ℝ}
    (hs0 : (1009 : ℝ) / 2000 ≤ ds) (hs1 : ds ≤ (1012 : ℝ) / 2000)
    (he0 : (2090 : ℝ) / 2000 ≤ de) (he1 : de ≤ (2180 : ℝ) / 2000) :
    ¬ isingMixedODE.{u, v} 7 (by decide) ds de :=
  lm1Hi13b_excluded_of_parts
    lm1Hi13b_coneE_ok lm1Hi13b_coneP_ok lm1Hi13b_coneN_ok
    lm1Hi13b_even_ok
    lm1Hi13b_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
