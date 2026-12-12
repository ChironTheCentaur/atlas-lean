/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi01baCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi01baCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi01baIso
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi01baEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi01baOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi01baOdd1

/-!
# Mixed Odd Continuum (Final) for `[0.5000, 0.5030] x [0.9750, 0.9875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [21..34]` for `lm1Hi01ba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi01ba_od21_0 :
    lm1Hi01ba_odBoxOk 21 ⟨44, 45, 2, 14, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od21_1 :
    lm1Hi01ba_odBoxOk 21 ⟨90, 91, 4, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od21_2 :
    lm1Hi01ba_odBoxOk 21 ⟨91, 93, 4, 14, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od21_3 :
    lm1Hi01ba_odBoxOk 21 ⟨93, 95, 4, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od21_4 :
    lm1Hi01ba_odBoxOk 21 ⟨95, 99, 4, 13, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od21_5 :
    lm1Hi01ba_odBoxOk 21 ⟨99, 103, 4, 12, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od21_6 :
    lm1Hi01ba_odBoxOk 21 ⟨103, 107, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od21_7 :
    lm1Hi01ba_odBoxOk 21 ⟨107, 115, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od21_8 :
    lm1Hi01ba_odBoxOk 21 ⟨115, 123, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od21_9 :
    lm1Hi01ba_odBoxOk 21 ⟨123, 131, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od21_10 :
    lm1Hi01ba_odBoxOk 21 ⟨131, 144, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od21_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01ba_pPos lm1Hi01ba_pNeg
      lm1Hi01ba_pPosCol lm1Hi01ba_pNegCol 1000 1006 1950 1975 2000 21
      36 1 22 1 lm1Hi01ba_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od21_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi01ba_od22_0 :
    lm1Hi01ba_odBoxOk 22 ⟨46, 47, 2, 13, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od22_1 :
    lm1Hi01ba_odBoxOk 22 ⟨47, 48, 2, 13, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od22_2 :
    lm1Hi01ba_odBoxOk 22 ⟨48, 49, 2, 12, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od22_3 :
    lm1Hi01ba_odBoxOk 22 ⟨49, 51, 2, 12, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od22_4 :
    lm1Hi01ba_odBoxOk 22 ⟨51, 53, 2, 11, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od22_5 :
    lm1Hi01ba_odBoxOk 22 ⟨53, 55, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od22_6 :
    lm1Hi01ba_odBoxOk 22 ⟨55, 59, 2, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od22_7 :
    lm1Hi01ba_odBoxOk 22 ⟨59, 63, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od22_8 :
    lm1Hi01ba_odBoxOk 22 ⟨63, 67, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od22_9 :
    lm1Hi01ba_odBoxOk 22 ⟨67, 72, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od22_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01ba_pPos lm1Hi01ba_pNeg
      lm1Hi01ba_pPosCol lm1Hi01ba_pNegCol 1000 1006 1950 1975 2000 22
      36 1 23 1 lm1Hi01ba_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od22_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi01ba_od23_0 :
    lm1Hi01ba_odBoxOk 23 ⟨48, 49, 2, 12, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od23_1 :
    lm1Hi01ba_odBoxOk 23 ⟨49, 50, 2, 12, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od23_2 :
    lm1Hi01ba_odBoxOk 23 ⟨50, 51, 2, 11, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od23_3 :
    lm1Hi01ba_odBoxOk 23 ⟨51, 53, 2, 11, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od23_4 :
    lm1Hi01ba_odBoxOk 23 ⟨53, 55, 2, 10, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od23_5 :
    lm1Hi01ba_odBoxOk 23 ⟨55, 57, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od23_6 :
    lm1Hi01ba_odBoxOk 23 ⟨57, 61, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od23_7 :
    lm1Hi01ba_odBoxOk 23 ⟨61, 65, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od23_8 :
    lm1Hi01ba_odBoxOk 23 ⟨65, 72, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od23_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01ba_pPos lm1Hi01ba_pNeg
      lm1Hi01ba_pPosCol lm1Hi01ba_pNegCol 1000 1006 1950 1975 2000 23
      36 1 24 1 lm1Hi01ba_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od23_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi01ba_od24_0 :
    lm1Hi01ba_odBoxOk 24 ⟨50, 51, 2, 11, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od24_1 :
    lm1Hi01ba_odBoxOk 24 ⟨51, 52, 2, 11, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od24_2 :
    lm1Hi01ba_odBoxOk 24 ⟨26, 27, 1, 10, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od24_3 :
    lm1Hi01ba_odBoxOk 24 ⟨27, 28, 1, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od24_4 :
    lm1Hi01ba_odBoxOk 24 ⟨28, 29, 1, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od24_5 :
    lm1Hi01ba_odBoxOk 24 ⟨29, 30, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od24_6 :
    lm1Hi01ba_odBoxOk 24 ⟨30, 32, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od24_7 :
    lm1Hi01ba_odBoxOk 24 ⟨32, 34, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od24_8 :
    lm1Hi01ba_odBoxOk 24 ⟨34, 36, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od24_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01ba_pPos lm1Hi01ba_pNeg
      lm1Hi01ba_pPosCol lm1Hi01ba_pNegCol 1000 1006 1950 1975 2000 24
      36 1 25 1 lm1Hi01ba_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od24_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi01ba_od25_0 :
    lm1Hi01ba_odBoxOk 25 ⟨52, 53, 2, 10, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od25_1 :
    lm1Hi01ba_odBoxOk 25 ⟨53, 54, 2, 10, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od25_2 :
    lm1Hi01ba_odBoxOk 25 ⟨54, 55, 2, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od25_3 :
    lm1Hi01ba_odBoxOk 25 ⟨55, 57, 2, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od25_4 :
    lm1Hi01ba_odBoxOk 25 ⟨57, 59, 2, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od25_5 :
    lm1Hi01ba_odBoxOk 25 ⟨59, 61, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od25_6 :
    lm1Hi01ba_odBoxOk 25 ⟨61, 65, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od25_7 :
    lm1Hi01ba_odBoxOk 25 ⟨130, 137, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od25_8 :
    lm1Hi01ba_odBoxOk 25 ⟨137, 144, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od25_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01ba_pPos lm1Hi01ba_pNeg
      lm1Hi01ba_pPosCol lm1Hi01ba_pNegCol 1000 1006 1950 1975 2000 25
      36 1 26 1 lm1Hi01ba_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od25_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi01ba_od26_0 :
    lm1Hi01ba_odBoxOk 26 ⟨54, 55, 2, 9, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od26_1 :
    lm1Hi01ba_odBoxOk 26 ⟨55, 56, 2, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od26_2 :
    lm1Hi01ba_odBoxOk 26 ⟨28, 29, 1, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od26_3 :
    lm1Hi01ba_odBoxOk 26 ⟨29, 30, 1, 7, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od26_4 :
    lm1Hi01ba_odBoxOk 26 ⟨30, 31, 1, 6, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od26_5 :
    lm1Hi01ba_odBoxOk 26 ⟨31, 33, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od26_6 :
    lm1Hi01ba_odBoxOk 26 ⟨66, 69, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od26_7 :
    lm1Hi01ba_odBoxOk 26 ⟨69, 72, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od26_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01ba_pPos lm1Hi01ba_pNeg
      lm1Hi01ba_pPosCol lm1Hi01ba_pNegCol 1000 1006 1950 1975 2000 26
      36 1 27 1 lm1Hi01ba_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od26_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi01ba_od27_0 :
    lm1Hi01ba_odBoxOk 27 ⟨56, 57, 2, 8, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od27_1 :
    lm1Hi01ba_odBoxOk 27 ⟨57, 58, 2, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od27_2 :
    lm1Hi01ba_odBoxOk 27 ⟨58, 59, 2, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od27_3 :
    lm1Hi01ba_odBoxOk 27 ⟨59, 61, 2, 7, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od27_4 :
    lm1Hi01ba_odBoxOk 27 ⟨61, 63, 2, 6, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od27_5 :
    lm1Hi01ba_odBoxOk 27 ⟨63, 65, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od27_6 :
    lm1Hi01ba_odBoxOk 27 ⟨65, 69, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od27_7 :
    lm1Hi01ba_odBoxOk 27 ⟨69, 72, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od27_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01ba_pPos lm1Hi01ba_pNeg
      lm1Hi01ba_pPosCol lm1Hi01ba_pNegCol 1000 1006 1950 1975 2000 27
      36 1 28 1 lm1Hi01ba_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od27_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi01ba_od28_0 :
    lm1Hi01ba_odBoxOk 28 ⟨58, 59, 2, 7, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od28_1 :
    lm1Hi01ba_odBoxOk 28 ⟨59, 60, 2, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od28_2 :
    lm1Hi01ba_odBoxOk 28 ⟨30, 31, 1, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od28_3 :
    lm1Hi01ba_odBoxOk 28 ⟨31, 32, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od28_4 :
    lm1Hi01ba_odBoxOk 28 ⟨32, 33, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od28_5 :
    lm1Hi01ba_odBoxOk 28 ⟨33, 35, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od28_6 :
    lm1Hi01ba_odBoxOk 28 ⟨35, 36, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od28_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01ba_pPos lm1Hi01ba_pNeg
      lm1Hi01ba_pPosCol lm1Hi01ba_pNegCol 1000 1006 1950 1975 2000 28
      36 1 29 1 lm1Hi01ba_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od28_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi01ba_od29_0 :
    lm1Hi01ba_odBoxOk 29 ⟨60, 61, 2, 6, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od29_1 :
    lm1Hi01ba_odBoxOk 29 ⟨61, 62, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od29_2 :
    lm1Hi01ba_odBoxOk 29 ⟨62, 63, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od29_3 :
    lm1Hi01ba_odBoxOk 29 ⟨63, 65, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od29_4 :
    lm1Hi01ba_odBoxOk 29 ⟨65, 67, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od29_5 :
    lm1Hi01ba_odBoxOk 29 ⟨67, 71, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od29_6 :
    lm1Hi01ba_odBoxOk 29 ⟨71, 72, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od29_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01ba_pPos lm1Hi01ba_pNeg
      lm1Hi01ba_pPosCol lm1Hi01ba_pNegCol 1000 1006 1950 1975 2000 29
      36 1 30 1 lm1Hi01ba_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od29_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi01ba_od30_0 :
    lm1Hi01ba_odBoxOk 30 ⟨62, 63, 2, 5, 5, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od30_1 :
    lm1Hi01ba_odBoxOk 30 ⟨63, 64, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od30_2 :
    lm1Hi01ba_odBoxOk 30 ⟨32, 33, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od30_3 :
    lm1Hi01ba_odBoxOk 30 ⟨33, 34, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od30_4 :
    lm1Hi01ba_odBoxOk 30 ⟨34, 35, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od30_5 :
    lm1Hi01ba_odBoxOk 30 ⟨35, 36, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od30_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01ba_pPos lm1Hi01ba_pNeg
      lm1Hi01ba_pPosCol lm1Hi01ba_pNegCol 1000 1006 1950 1975 2000 30
      36 1 31 1 lm1Hi01ba_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od30_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi01ba_od31_0 :
    lm1Hi01ba_odBoxOk 31 ⟨64, 65, 2, 4, 4, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od31_1 :
    lm1Hi01ba_odBoxOk 31 ⟨65, 66, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od31_2 :
    lm1Hi01ba_odBoxOk 31 ⟨33, 34, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od31_3 :
    lm1Hi01ba_odBoxOk 31 ⟨34, 35, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od31_4 :
    lm1Hi01ba_odBoxOk 31 ⟨35, 36, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od31_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01ba_pPos lm1Hi01ba_pNeg
      lm1Hi01ba_pPosCol lm1Hi01ba_pNegCol 1000 1006 1950 1975 2000 31
      36 1 32 1 lm1Hi01ba_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od31_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi01ba_od32_0 :
    lm1Hi01ba_odBoxOk 32 ⟨66, 67, 2, 3, 3, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od32_1 :
    lm1Hi01ba_odBoxOk 32 ⟨67, 68, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od32_2 :
    lm1Hi01ba_odBoxOk 32 ⟨34, 35, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od32_3 :
    lm1Hi01ba_odBoxOk 32 ⟨35, 36, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od32_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01ba_pPos lm1Hi01ba_pNeg
      lm1Hi01ba_pPosCol lm1Hi01ba_pNegCol 1000 1006 1950 1975 2000 32
      36 1 33 1 lm1Hi01ba_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od32_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi01ba_od33_0 :
    lm1Hi01ba_odBoxOk 33 ⟨68, 69, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od33_1 :
    lm1Hi01ba_odBoxOk 33 ⟨69, 70, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od33_2 :
    lm1Hi01ba_odBoxOk 33 ⟨35, 36, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od33_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01ba_pPos lm1Hi01ba_pNeg
      lm1Hi01ba_pPosCol lm1Hi01ba_pNegCol 1000 1006 1950 1975 2000 33
      36 1 34 1 lm1Hi01ba_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od33_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi01ba_od34_0 :
    lm1Hi01ba_odBoxOk 34 ⟨70, 71, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od34_1 :
    lm1Hi01ba_odBoxOk 34 ⟨71, 72, 2, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_od34_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01ba_pPos lm1Hi01ba_pNeg
      lm1Hi01ba_pPosCol lm1Hi01ba_pNegCol 1000 1006 1950 1975 2000 34
      36 1 35 1 lm1Hi01ba_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_od34_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi01ba_odd_ok :
    checkOddContinuumFast s20_scale 7 s20_sqrt2I
      lm1Hi01ba_pPos lm1Hi01ba_pNeg
      lm1Hi01ba_pPosCol lm1Hi01ba_pNegCol 1000 1006 1950 1975 2000
      36 1 lm1Hi01ba_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact lm1Hi01ba_od0_ok
  | 1 => exact lm1Hi01ba_od1_ok
  | 2 => exact lm1Hi01ba_od2_ok
  | 3 => exact lm1Hi01ba_od3_ok
  | 4 => exact lm1Hi01ba_od4_ok
  | 5 => exact lm1Hi01ba_od5_ok
  | 6 => exact lm1Hi01ba_od6_ok
  | 7 => exact lm1Hi01ba_od7_ok
  | 8 => exact lm1Hi01ba_od8_ok
  | 9 => exact lm1Hi01ba_od9_ok
  | 10 => exact lm1Hi01ba_od10_ok
  | 11 => exact lm1Hi01ba_od11_ok
  | 12 => exact lm1Hi01ba_od12_ok
  | 13 => exact lm1Hi01ba_od13_ok
  | 14 => exact lm1Hi01ba_od14_ok
  | 15 => exact lm1Hi01ba_od15_ok
  | 16 => exact lm1Hi01ba_od16_ok
  | 17 => exact lm1Hi01ba_od17_ok
  | 18 => exact lm1Hi01ba_od18_ok
  | 19 => exact lm1Hi01ba_od19_ok
  | 20 => exact lm1Hi01ba_od20_ok
  | 21 => exact lm1Hi01ba_od21_ok
  | 22 => exact lm1Hi01ba_od22_ok
  | 23 => exact lm1Hi01ba_od23_ok
  | 24 => exact lm1Hi01ba_od24_ok
  | 25 => exact lm1Hi01ba_od25_ok
  | 26 => exact lm1Hi01ba_od26_ok
  | 27 => exact lm1Hi01ba_od27_ok
  | 28 => exact lm1Hi01ba_od28_ok
  | 29 => exact lm1Hi01ba_od29_ok
  | 30 => exact lm1Hi01ba_od30_ok
  | 31 => exact lm1Hi01ba_od31_ok
  | 32 => exact lm1Hi01ba_od32_ok
  | 33 => exact lm1Hi01ba_od33_ok
  | 34 => exact lm1Hi01ba_od34_ok
  | _ + 35 => simp [lm1Hi01ba_oddSpins] at hℓ

theorem lm1Hi01ba_excluded.{u, v} {ds de : ℝ}
    (hs0 : (1000 : ℝ) / 2000 ≤ ds) (hs1 : ds ≤ (1006 : ℝ) / 2000)
    (he0 : (1950 : ℝ) / 2000 ≤ de) (he1 : de ≤ (1975 : ℝ) / 2000) :
    ¬ isingMixedODE.{u, v} 7 (by decide) ds de :=
  lm1Hi01ba_excluded_of_parts
    lm1Hi01ba_coneE_ok lm1Hi01ba_coneP_ok lm1Hi01ba_coneN_ok
    lm1Hi01ba_iso_ok
    lm1Hi01ba_even_ok
    lm1Hi01ba_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
