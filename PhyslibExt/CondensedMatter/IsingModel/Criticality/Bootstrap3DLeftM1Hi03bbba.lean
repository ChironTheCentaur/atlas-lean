/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi03bbbaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi03bbbaCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi03bbbaIso
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi03bbbaEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi03bbbaOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi03bbbaOdd1

/-!
# Mixed Odd Continuum (Final) for `[0.5000, 0.5005] x [1.084375, 1.0900]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [25..38]` for `lm1Hi03bbba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi03bbba_od25_0 :
    lm1Hi03bbba_odBoxOk 25 ⟨52, 53, 2, 14, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od25_1 :
    lm1Hi03bbba_odBoxOk 25 ⟨106, 107, 4, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od25_2 :
    lm1Hi03bbba_odBoxOk 25 ⟨107, 109, 4, 14, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od25_3 :
    lm1Hi03bbba_odBoxOk 25 ⟨109, 111, 4, 13, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od25_4 :
    lm1Hi03bbba_odBoxOk 25 ⟨111, 115, 4, 13, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od25_5 :
    lm1Hi03bbba_odBoxOk 25 ⟨115, 119, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od25_6 :
    lm1Hi03bbba_odBoxOk 25 ⟨119, 123, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od25_7 :
    lm1Hi03bbba_odBoxOk 25 ⟨123, 131, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od25_8 :
    lm1Hi03bbba_odBoxOk 25 ⟨131, 139, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od25_9 :
    lm1Hi03bbba_odBoxOk 25 ⟨139, 147, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od25_10 :
    lm1Hi03bbba_odBoxOk 25 ⟨147, 160, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od25_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi03bbba_pPos lm1Hi03bbba_pNeg
      lm1Hi03bbba_pPosCol lm1Hi03bbba_pNegCol 4000 4004 8675 8720 8000 25
      40 1 26 1 lm1Hi03bbba_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od25_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi03bbba_od26_0 :
    lm1Hi03bbba_odBoxOk 26 ⟨54, 55, 2, 13, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od26_1 :
    lm1Hi03bbba_odBoxOk 26 ⟨55, 56, 2, 13, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od26_2 :
    lm1Hi03bbba_odBoxOk 26 ⟨56, 57, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od26_3 :
    lm1Hi03bbba_odBoxOk 26 ⟨57, 59, 2, 12, 10, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od26_4 :
    lm1Hi03bbba_odBoxOk 26 ⟨59, 61, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od26_5 :
    lm1Hi03bbba_odBoxOk 26 ⟨61, 63, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od26_6 :
    lm1Hi03bbba_odBoxOk 26 ⟨63, 67, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od26_7 :
    lm1Hi03bbba_odBoxOk 26 ⟨67, 71, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od26_8 :
    lm1Hi03bbba_odBoxOk 26 ⟨71, 75, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od26_9 :
    lm1Hi03bbba_odBoxOk 26 ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od26_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi03bbba_pPos lm1Hi03bbba_pNeg
      lm1Hi03bbba_pPosCol lm1Hi03bbba_pNegCol 4000 4004 8675 8720 8000 26
      40 1 27 1 lm1Hi03bbba_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od26_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi03bbba_od27_0 :
    lm1Hi03bbba_odBoxOk 27 ⟨56, 57, 2, 12, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od27_1 :
    lm1Hi03bbba_odBoxOk 27 ⟨114, 115, 4, 12, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od27_2 :
    lm1Hi03bbba_odBoxOk 27 ⟨115, 117, 4, 12, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od27_3 :
    lm1Hi03bbba_odBoxOk 27 ⟨117, 119, 4, 11, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od27_4 :
    lm1Hi03bbba_odBoxOk 27 ⟨119, 123, 4, 11, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od27_5 :
    lm1Hi03bbba_odBoxOk 27 ⟨123, 127, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od27_6 :
    lm1Hi03bbba_odBoxOk 27 ⟨127, 131, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od27_7 :
    lm1Hi03bbba_odBoxOk 27 ⟨131, 139, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od27_8 :
    lm1Hi03bbba_odBoxOk 27 ⟨139, 147, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od27_9 :
    lm1Hi03bbba_odBoxOk 27 ⟨147, 160, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od27_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi03bbba_pPos lm1Hi03bbba_pNeg
      lm1Hi03bbba_pPosCol lm1Hi03bbba_pNegCol 4000 4004 8675 8720 8000 27
      40 1 28 1 lm1Hi03bbba_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od27_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od27_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi03bbba_od28_0 :
    lm1Hi03bbba_odBoxOk 28 ⟨58, 59, 2, 11, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od28_1 :
    lm1Hi03bbba_odBoxOk 28 ⟨59, 60, 2, 11, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od28_2 :
    lm1Hi03bbba_odBoxOk 28 ⟨60, 61, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od28_3 :
    lm1Hi03bbba_odBoxOk 28 ⟨61, 63, 2, 10, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od28_4 :
    lm1Hi03bbba_odBoxOk 28 ⟨63, 65, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od28_5 :
    lm1Hi03bbba_odBoxOk 28 ⟨65, 67, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od28_6 :
    lm1Hi03bbba_odBoxOk 28 ⟨67, 71, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od28_7 :
    lm1Hi03bbba_odBoxOk 28 ⟨71, 75, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od28_8 :
    lm1Hi03bbba_odBoxOk 28 ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od28_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi03bbba_pPos lm1Hi03bbba_pNeg
      lm1Hi03bbba_pPosCol lm1Hi03bbba_pNegCol 4000 4004 8675 8720 8000 28
      40 1 29 1 lm1Hi03bbba_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od28_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od28_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi03bbba_od29_0 :
    lm1Hi03bbba_odBoxOk 29 ⟨60, 61, 2, 10, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od29_1 :
    lm1Hi03bbba_odBoxOk 29 ⟨61, 62, 2, 10, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od29_2 :
    lm1Hi03bbba_odBoxOk 29 ⟨62, 63, 2, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od29_3 :
    lm1Hi03bbba_odBoxOk 29 ⟨63, 65, 2, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od29_4 :
    lm1Hi03bbba_odBoxOk 29 ⟨65, 67, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od29_5 :
    lm1Hi03bbba_odBoxOk 29 ⟨67, 69, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od29_6 :
    lm1Hi03bbba_odBoxOk 29 ⟨69, 73, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od29_7 :
    lm1Hi03bbba_odBoxOk 29 ⟨146, 153, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od29_8 :
    lm1Hi03bbba_odBoxOk 29 ⟨153, 160, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od29_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi03bbba_pPos lm1Hi03bbba_pNeg
      lm1Hi03bbba_pPosCol lm1Hi03bbba_pNegCol 4000 4004 8675 8720 8000 29
      40 1 30 1 lm1Hi03bbba_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od29_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od29_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od29_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi03bbba_od30_0 :
    lm1Hi03bbba_odBoxOk 30 ⟨62, 63, 2, 9, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od30_1 :
    lm1Hi03bbba_odBoxOk 30 ⟨63, 64, 2, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od30_2 :
    lm1Hi03bbba_odBoxOk 30 ⟨32, 33, 1, 8, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od30_3 :
    lm1Hi03bbba_odBoxOk 30 ⟨33, 34, 1, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od30_4 :
    lm1Hi03bbba_odBoxOk 30 ⟨34, 35, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od30_5 :
    lm1Hi03bbba_odBoxOk 30 ⟨35, 37, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od30_6 :
    lm1Hi03bbba_odBoxOk 30 ⟨74, 77, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od30_7 :
    lm1Hi03bbba_odBoxOk 30 ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od30_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi03bbba_pPos lm1Hi03bbba_pNeg
      lm1Hi03bbba_pPosCol lm1Hi03bbba_pNegCol 4000 4004 8675 8720 8000 30
      40 1 31 1 lm1Hi03bbba_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od30_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od30_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi03bbba_od31_0 :
    lm1Hi03bbba_odBoxOk 31 ⟨64, 65, 2, 8, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od31_1 :
    lm1Hi03bbba_odBoxOk 31 ⟨65, 66, 2, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od31_2 :
    lm1Hi03bbba_odBoxOk 31 ⟨66, 67, 2, 7, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od31_3 :
    lm1Hi03bbba_odBoxOk 31 ⟨67, 69, 2, 7, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od31_4 :
    lm1Hi03bbba_odBoxOk 31 ⟨69, 71, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od31_5 :
    lm1Hi03bbba_odBoxOk 31 ⟨71, 73, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od31_6 :
    lm1Hi03bbba_odBoxOk 31 ⟨73, 77, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od31_7 :
    lm1Hi03bbba_odBoxOk 31 ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od31_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi03bbba_pPos lm1Hi03bbba_pNeg
      lm1Hi03bbba_pPosCol lm1Hi03bbba_pNegCol 4000 4004 8675 8720 8000 31
      40 1 32 1 lm1Hi03bbba_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od31_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od31_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od31_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi03bbba_od32_0 :
    lm1Hi03bbba_odBoxOk 32 ⟨66, 67, 2, 7, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od32_1 :
    lm1Hi03bbba_odBoxOk 32 ⟨67, 68, 2, 7, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od32_2 :
    lm1Hi03bbba_odBoxOk 32 ⟨34, 35, 1, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od32_3 :
    lm1Hi03bbba_odBoxOk 32 ⟨35, 36, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od32_4 :
    lm1Hi03bbba_odBoxOk 32 ⟨36, 37, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od32_5 :
    lm1Hi03bbba_odBoxOk 32 ⟨37, 39, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od32_6 :
    lm1Hi03bbba_odBoxOk 32 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od32_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi03bbba_pPos lm1Hi03bbba_pNeg
      lm1Hi03bbba_pPosCol lm1Hi03bbba_pNegCol 4000 4004 8675 8720 8000 32
      40 1 33 1 lm1Hi03bbba_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od32_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od32_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi03bbba_od33_0 :
    lm1Hi03bbba_odBoxOk 33 ⟨68, 69, 2, 6, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od33_1 :
    lm1Hi03bbba_odBoxOk 33 ⟨69, 70, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od33_2 :
    lm1Hi03bbba_odBoxOk 33 ⟨70, 71, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od33_3 :
    lm1Hi03bbba_odBoxOk 33 ⟨71, 73, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od33_4 :
    lm1Hi03bbba_odBoxOk 33 ⟨73, 75, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od33_5 :
    lm1Hi03bbba_odBoxOk 33 ⟨75, 79, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od33_6 :
    lm1Hi03bbba_odBoxOk 33 ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od33_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi03bbba_pPos lm1Hi03bbba_pNeg
      lm1Hi03bbba_pPosCol lm1Hi03bbba_pNegCol 4000 4004 8675 8720 8000 33
      40 1 34 1 lm1Hi03bbba_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od33_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od33_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od33_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi03bbba_od34_0 :
    lm1Hi03bbba_odBoxOk 34 ⟨70, 71, 2, 5, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od34_1 :
    lm1Hi03bbba_odBoxOk 34 ⟨71, 72, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od34_2 :
    lm1Hi03bbba_odBoxOk 34 ⟨36, 37, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od34_3 :
    lm1Hi03bbba_odBoxOk 34 ⟨37, 38, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od34_4 :
    lm1Hi03bbba_odBoxOk 34 ⟨38, 39, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od34_5 :
    lm1Hi03bbba_odBoxOk 34 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od34_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi03bbba_pPos lm1Hi03bbba_pNeg
      lm1Hi03bbba_pPosCol lm1Hi03bbba_pNegCol 4000 4004 8675 8720 8000 34
      40 1 35 1 lm1Hi03bbba_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od34_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od34_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi03bbba_od35_0 :
    lm1Hi03bbba_odBoxOk 35 ⟨72, 73, 2, 4, 4, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od35_1 :
    lm1Hi03bbba_odBoxOk 35 ⟨73, 74, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od35_2 :
    lm1Hi03bbba_odBoxOk 35 ⟨37, 38, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od35_3 :
    lm1Hi03bbba_odBoxOk 35 ⟨38, 39, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od35_4 :
    lm1Hi03bbba_odBoxOk 35 ⟨39, 40, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od35_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi03bbba_pPos lm1Hi03bbba_pNeg
      lm1Hi03bbba_pPosCol lm1Hi03bbba_pNegCol 4000 4004 8675 8720 8000 35
      40 1 36 1 lm1Hi03bbba_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od35_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od35_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi03bbba_od36_0 :
    lm1Hi03bbba_odBoxOk 36 ⟨74, 75, 2, 3, 3, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od36_1 :
    lm1Hi03bbba_odBoxOk 36 ⟨75, 76, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od36_2 :
    lm1Hi03bbba_odBoxOk 36 ⟨38, 39, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od36_3 :
    lm1Hi03bbba_odBoxOk 36 ⟨39, 40, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od36_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi03bbba_pPos lm1Hi03bbba_pNeg
      lm1Hi03bbba_pPosCol lm1Hi03bbba_pNegCol 4000 4004 8675 8720 8000 36
      40 1 37 1 lm1Hi03bbba_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od36_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi03bbba_od37_0 :
    lm1Hi03bbba_odBoxOk 37 ⟨76, 77, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od37_1 :
    lm1Hi03bbba_odBoxOk 37 ⟨77, 78, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od37_2 :
    lm1Hi03bbba_odBoxOk 37 ⟨39, 40, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od37_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi03bbba_pPos lm1Hi03bbba_pNeg
      lm1Hi03bbba_pPosCol lm1Hi03bbba_pNegCol 4000 4004 8675 8720 8000 37
      40 1 38 1 lm1Hi03bbba_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od37_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi03bbba_od38_0 :
    lm1Hi03bbba_odBoxOk 38 ⟨78, 79, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od38_1 :
    lm1Hi03bbba_odBoxOk 38 ⟨79, 80, 2, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbba_od38_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi03bbba_pPos lm1Hi03bbba_pNeg
      lm1Hi03bbba_pPosCol lm1Hi03bbba_pNegCol 4000 4004 8675 8720 8000 38
      40 1 39 1 lm1Hi03bbba_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbba_od38_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi03bbba_odd_ok :
    checkOddContinuumFast s20_scale 7 s20_sqrt2I
      lm1Hi03bbba_pPos lm1Hi03bbba_pNeg
      lm1Hi03bbba_pPosCol lm1Hi03bbba_pNegCol 4000 4004 8675 8720 8000
      40 1 lm1Hi03bbba_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact lm1Hi03bbba_od0_ok
  | 1 => exact lm1Hi03bbba_od1_ok
  | 2 => exact lm1Hi03bbba_od2_ok
  | 3 => exact lm1Hi03bbba_od3_ok
  | 4 => exact lm1Hi03bbba_od4_ok
  | 5 => exact lm1Hi03bbba_od5_ok
  | 6 => exact lm1Hi03bbba_od6_ok
  | 7 => exact lm1Hi03bbba_od7_ok
  | 8 => exact lm1Hi03bbba_od8_ok
  | 9 => exact lm1Hi03bbba_od9_ok
  | 10 => exact lm1Hi03bbba_od10_ok
  | 11 => exact lm1Hi03bbba_od11_ok
  | 12 => exact lm1Hi03bbba_od12_ok
  | 13 => exact lm1Hi03bbba_od13_ok
  | 14 => exact lm1Hi03bbba_od14_ok
  | 15 => exact lm1Hi03bbba_od15_ok
  | 16 => exact lm1Hi03bbba_od16_ok
  | 17 => exact lm1Hi03bbba_od17_ok
  | 18 => exact lm1Hi03bbba_od18_ok
  | 19 => exact lm1Hi03bbba_od19_ok
  | 20 => exact lm1Hi03bbba_od20_ok
  | 21 => exact lm1Hi03bbba_od21_ok
  | 22 => exact lm1Hi03bbba_od22_ok
  | 23 => exact lm1Hi03bbba_od23_ok
  | 24 => exact lm1Hi03bbba_od24_ok
  | 25 => exact lm1Hi03bbba_od25_ok
  | 26 => exact lm1Hi03bbba_od26_ok
  | 27 => exact lm1Hi03bbba_od27_ok
  | 28 => exact lm1Hi03bbba_od28_ok
  | 29 => exact lm1Hi03bbba_od29_ok
  | 30 => exact lm1Hi03bbba_od30_ok
  | 31 => exact lm1Hi03bbba_od31_ok
  | 32 => exact lm1Hi03bbba_od32_ok
  | 33 => exact lm1Hi03bbba_od33_ok
  | 34 => exact lm1Hi03bbba_od34_ok
  | 35 => exact lm1Hi03bbba_od35_ok
  | 36 => exact lm1Hi03bbba_od36_ok
  | 37 => exact lm1Hi03bbba_od37_ok
  | 38 => exact lm1Hi03bbba_od38_ok
  | _ + 39 => simp [lm1Hi03bbba_oddSpins] at hℓ

theorem lm1Hi03bbba_excluded.{u, v} {ds de : ℝ}
    (hs0 : (4000 : ℝ) / 8000 ≤ ds) (hs1 : ds ≤ (4004 : ℝ) / 8000)
    (he0 : (8675 : ℝ) / 8000 ≤ de) (he1 : de ≤ (8720 : ℝ) / 8000) :
    ¬ isingMixedODE.{u, v} 7 (by decide) ds de :=
  lm1Hi03bbba_excluded_of_parts
    lm1Hi03bbba_coneE_ok lm1Hi03bbba_coneP_ok lm1Hi03bbba_coneN_ok
    lm1Hi03bbba_iso_ok
    lm1Hi03bbba_even_ok
    lm1Hi03bbba_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
