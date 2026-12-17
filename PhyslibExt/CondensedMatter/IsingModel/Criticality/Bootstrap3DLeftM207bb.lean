/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM207bbCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM207bbCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM207bbIso
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM207bbEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM207bbOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM207bbOdd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM207bbOdd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM207bbOdd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM207bbOdd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM207bbOdd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM207bbOdd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM207bbOdd7

/-!
# Mixed Odd Continuum (Final) for `[0.5030, 0.5045] x [1.186875, 1.1900]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [17..38]` for `lm207bb` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm207bb_od17_0 :
    lm207bb_odBoxOk 17 ⟨36, 37, 2, 22, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od17_1 :
    lm207bb_odBoxOk 17 ⟨37, 38, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od17_2 :
    lm207bb_odBoxOk 17 ⟨19, 20, 1, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od17_3 :
    lm207bb_odBoxOk 17 ⟨20, 21, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od17_4 :
    lm207bb_odBoxOk 17 ⟨21, 22, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od17_5 :
    lm207bb_odBoxOk 17 ⟨22, 24, 1, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od17_6 :
    lm207bb_odBoxOk 17 ⟨24, 26, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od17_7 :
    lm207bb_odBoxOk 17 ⟨26, 28, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od17_8 :
    lm207bb_odBoxOk 17 ⟨28, 30, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od17_9 :
    lm207bb_odBoxOk 17 ⟨30, 32, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od17_10 :
    lm207bb_odBoxOk 17 ⟨32, 34, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od17_11 :
    lm207bb_odBoxOk 17 ⟨34, 36, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od17_12 :
    lm207bb_odBoxOk 17 ⟨36, 40, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od17_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_pPos lm207bb_pNeg
      lm207bb_pPosCol lm207bb_pNegCol 4024 4036 9495 9520 8000 17
      40 1 18 1 lm207bb_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od17_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm207bb_od18_0 :
    lm207bb_odBoxOk 18 ⟨38, 39, 2, 21, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od18_1 :
    lm207bb_odBoxOk 18 ⟨39, 40, 2, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od18_2 :
    lm207bb_odBoxOk 18 ⟨40, 41, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od18_3 :
    lm207bb_odBoxOk 18 ⟨41, 42, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od18_4 :
    lm207bb_odBoxOk 18 ⟨42, 43, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od18_5 :
    lm207bb_odBoxOk 18 ⟨43, 44, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od18_6 :
    lm207bb_odBoxOk 18 ⟨22, 23, 1, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od18_7 :
    lm207bb_odBoxOk 18 ⟨23, 24, 1, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od18_8 :
    lm207bb_odBoxOk 18 ⟨24, 25, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od18_9 :
    lm207bb_odBoxOk 18 ⟨25, 26, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od18_10 :
    lm207bb_odBoxOk 18 ⟨26, 27, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od18_11 :
    lm207bb_odBoxOk 18 ⟨27, 28, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od18_12 :
    lm207bb_odBoxOk 18 ⟨28, 29, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od18_13 :
    lm207bb_odBoxOk 18 ⟨29, 30, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od18_14 :
    lm207bb_odBoxOk 18 ⟨30, 32, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od18_15 :
    lm207bb_odBoxOk 18 ⟨32, 34, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od18_16 :
    lm207bb_odBoxOk 18 ⟨34, 36, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od18_17 :
    lm207bb_odBoxOk 18 ⟨36, 38, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od18_18 :
    lm207bb_odBoxOk 18 ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od18_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_pPos lm207bb_pNeg
      lm207bb_pPosCol lm207bb_pNegCol 4024 4036 9495 9520 8000 18
      40 1 19 1 lm207bb_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od18_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm207bb_od19_0 :
    lm207bb_odBoxOk 19 ⟨40, 41, 2, 20, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od19_1 :
    lm207bb_odBoxOk 19 ⟨41, 42, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od19_2 :
    lm207bb_odBoxOk 19 ⟨21, 22, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od19_3 :
    lm207bb_odBoxOk 19 ⟨22, 23, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od19_4 :
    lm207bb_odBoxOk 19 ⟨23, 24, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od19_5 :
    lm207bb_odBoxOk 19 ⟨24, 26, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od19_6 :
    lm207bb_odBoxOk 19 ⟨26, 28, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od19_7 :
    lm207bb_odBoxOk 19 ⟨28, 30, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od19_8 :
    lm207bb_odBoxOk 19 ⟨30, 32, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od19_9 :
    lm207bb_odBoxOk 19 ⟨32, 34, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od19_10 :
    lm207bb_odBoxOk 19 ⟨34, 36, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od19_11 :
    lm207bb_odBoxOk 19 ⟨36, 40, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od19_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_pPos lm207bb_pNeg
      lm207bb_pPosCol lm207bb_pNegCol 4024 4036 9495 9520 8000 19
      40 1 20 1 lm207bb_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od19_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm207bb_od20_0 :
    lm207bb_odBoxOk 20 ⟨42, 43, 2, 19, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od20_1 :
    lm207bb_odBoxOk 20 ⟨43, 44, 2, 19, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od20_2 :
    lm207bb_odBoxOk 20 ⟨44, 45, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od20_3 :
    lm207bb_odBoxOk 20 ⟨45, 47, 2, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od20_4 :
    lm207bb_odBoxOk 20 ⟨47, 49, 2, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od20_5 :
    lm207bb_odBoxOk 20 ⟨49, 51, 2, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od20_6 :
    lm207bb_odBoxOk 20 ⟨51, 53, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od20_7 :
    lm207bb_odBoxOk 20 ⟨53, 55, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od20_8 :
    lm207bb_odBoxOk 20 ⟨55, 57, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od20_9 :
    lm207bb_odBoxOk 20 ⟨57, 59, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od20_10 :
    lm207bb_odBoxOk 20 ⟨59, 61, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od20_11 :
    lm207bb_odBoxOk 20 ⟨61, 63, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od20_12 :
    lm207bb_odBoxOk 20 ⟨63, 67, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od20_13 :
    lm207bb_odBoxOk 20 ⟨67, 71, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od20_14 :
    lm207bb_odBoxOk 20 ⟨71, 75, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od20_15 :
    lm207bb_odBoxOk 20 ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od20_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_pPos lm207bb_pNeg
      lm207bb_pPosCol lm207bb_pNegCol 4024 4036 9495 9520 8000 20
      40 1 21 1 lm207bb_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od20_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm207bb_od21_0 :
    lm207bb_odBoxOk 21 ⟨44, 45, 2, 18, 7, 0, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od21_1 :
    lm207bb_odBoxOk 21 ⟨45, 46, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od21_2 :
    lm207bb_odBoxOk 21 ⟨23, 24, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od21_3 :
    lm207bb_odBoxOk 21 ⟨24, 25, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od21_4 :
    lm207bb_odBoxOk 21 ⟨25, 27, 1, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od21_5 :
    lm207bb_odBoxOk 21 ⟨27, 29, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od21_6 :
    lm207bb_odBoxOk 21 ⟨29, 31, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od21_7 :
    lm207bb_odBoxOk 21 ⟨31, 33, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od21_8 :
    lm207bb_odBoxOk 21 ⟨33, 35, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od21_9 :
    lm207bb_odBoxOk 21 ⟨35, 37, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od21_10 :
    lm207bb_odBoxOk 21 ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od21_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_pPos lm207bb_pNeg
      lm207bb_pPosCol lm207bb_pNegCol 4024 4036 9495 9520 8000 21
      40 1 22 1 lm207bb_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od21_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm207bb_od22_0 :
    lm207bb_odBoxOk 22 ⟨46, 47, 2, 17, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od22_1 :
    lm207bb_odBoxOk 22 ⟨47, 48, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od22_2 :
    lm207bb_odBoxOk 22 ⟨48, 49, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od22_3 :
    lm207bb_odBoxOk 22 ⟨49, 51, 2, 16, 9, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od22_4 :
    lm207bb_odBoxOk 22 ⟨51, 53, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od22_5 :
    lm207bb_odBoxOk 22 ⟨53, 55, 2, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od22_6 :
    lm207bb_odBoxOk 22 ⟨55, 57, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od22_7 :
    lm207bb_odBoxOk 22 ⟨57, 59, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od22_8 :
    lm207bb_odBoxOk 22 ⟨59, 61, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od22_9 :
    lm207bb_odBoxOk 22 ⟨61, 63, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od22_10 :
    lm207bb_odBoxOk 22 ⟨63, 65, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od22_11 :
    lm207bb_odBoxOk 22 ⟨65, 69, 2, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od22_12 :
    lm207bb_odBoxOk 22 ⟨69, 73, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od22_13 :
    lm207bb_odBoxOk 22 ⟨146, 153, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od22_14 :
    lm207bb_odBoxOk 22 ⟨153, 160, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od22_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_pPos lm207bb_pNeg
      lm207bb_pPosCol lm207bb_pNegCol 4024 4036 9495 9520 8000 22
      40 1 23 1 lm207bb_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od22_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm207bb_od23_0 :
    lm207bb_odBoxOk 23 ⟨48, 49, 2, 16, 7, 0, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od23_1 :
    lm207bb_odBoxOk 23 ⟨49, 50, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od23_2 :
    lm207bb_odBoxOk 23 ⟨25, 26, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od23_3 :
    lm207bb_odBoxOk 23 ⟨26, 27, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od23_4 :
    lm207bb_odBoxOk 23 ⟨27, 29, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od23_5 :
    lm207bb_odBoxOk 23 ⟨29, 31, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od23_6 :
    lm207bb_odBoxOk 23 ⟨31, 33, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od23_7 :
    lm207bb_odBoxOk 23 ⟨33, 35, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od23_8 :
    lm207bb_odBoxOk 23 ⟨35, 37, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od23_9 :
    lm207bb_odBoxOk 23 ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od23_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_pPos lm207bb_pNeg
      lm207bb_pPosCol lm207bb_pNegCol 4024 4036 9495 9520 8000 23
      40 1 24 1 lm207bb_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od23_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm207bb_od24_0 :
    lm207bb_odBoxOk 24 ⟨50, 51, 2, 15, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od24_1 :
    lm207bb_odBoxOk 24 ⟨51, 52, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od24_2 :
    lm207bb_odBoxOk 24 ⟨26, 27, 1, 14, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od24_3 :
    lm207bb_odBoxOk 24 ⟨27, 28, 1, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od24_4 :
    lm207bb_odBoxOk 24 ⟨28, 29, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od24_5 :
    lm207bb_odBoxOk 24 ⟨29, 30, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od24_6 :
    lm207bb_odBoxOk 24 ⟨30, 31, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od24_7 :
    lm207bb_odBoxOk 24 ⟨31, 32, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od24_8 :
    lm207bb_odBoxOk 24 ⟨32, 33, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od24_9 :
    lm207bb_odBoxOk 24 ⟨33, 34, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od24_10 :
    lm207bb_odBoxOk 24 ⟨34, 35, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od24_11 :
    lm207bb_odBoxOk 24 ⟨35, 37, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od24_12 :
    lm207bb_odBoxOk 24 ⟨74, 77, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od24_13 :
    lm207bb_odBoxOk 24 ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od24_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_pPos lm207bb_pNeg
      lm207bb_pPosCol lm207bb_pNegCol 4024 4036 9495 9520 8000 24
      40 1 25 1 lm207bb_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od24_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od24_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm207bb_od25_0 :
    lm207bb_odBoxOk 25 ⟨52, 53, 2, 14, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od25_1 :
    lm207bb_odBoxOk 25 ⟨53, 54, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od25_2 :
    lm207bb_odBoxOk 25 ⟨27, 28, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od25_3 :
    lm207bb_odBoxOk 25 ⟨28, 29, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od25_4 :
    lm207bb_odBoxOk 25 ⟨29, 31, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od25_5 :
    lm207bb_odBoxOk 25 ⟨31, 33, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od25_6 :
    lm207bb_odBoxOk 25 ⟨33, 35, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od25_7 :
    lm207bb_odBoxOk 25 ⟨35, 37, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od25_8 :
    lm207bb_odBoxOk 25 ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od25_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_pPos lm207bb_pNeg
      lm207bb_pPosCol lm207bb_pNegCol 4024 4036 9495 9520 8000 25
      40 1 26 1 lm207bb_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od25_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm207bb_od26_0 :
    lm207bb_odBoxOk 26 ⟨54, 55, 2, 13, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od26_1 :
    lm207bb_odBoxOk 26 ⟨55, 56, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od26_2 :
    lm207bb_odBoxOk 26 ⟨28, 29, 1, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od26_3 :
    lm207bb_odBoxOk 26 ⟨29, 30, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od26_4 :
    lm207bb_odBoxOk 26 ⟨30, 31, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od26_5 :
    lm207bb_odBoxOk 26 ⟨31, 32, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od26_6 :
    lm207bb_odBoxOk 26 ⟨32, 33, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od26_7 :
    lm207bb_odBoxOk 26 ⟨33, 34, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od26_8 :
    lm207bb_odBoxOk 26 ⟨34, 35, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od26_9 :
    lm207bb_odBoxOk 26 ⟨35, 36, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od26_10 :
    lm207bb_odBoxOk 26 ⟨36, 38, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od26_11 :
    lm207bb_odBoxOk 26 ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od26_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_pPos lm207bb_pNeg
      lm207bb_pPosCol lm207bb_pNegCol 4024 4036 9495 9520 8000 26
      40 1 27 1 lm207bb_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od26_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm207bb_od27_0 :
    lm207bb_odBoxOk 27 ⟨56, 57, 2, 12, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od27_1 :
    lm207bb_odBoxOk 27 ⟨57, 58, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od27_2 :
    lm207bb_odBoxOk 27 ⟨29, 30, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od27_3 :
    lm207bb_odBoxOk 27 ⟨30, 32, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od27_4 :
    lm207bb_odBoxOk 27 ⟨32, 34, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od27_5 :
    lm207bb_odBoxOk 27 ⟨34, 36, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od27_6 :
    lm207bb_odBoxOk 27 ⟨36, 38, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od27_7 :
    lm207bb_odBoxOk 27 ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od27_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_pPos lm207bb_pNeg
      lm207bb_pPosCol lm207bb_pNegCol 4024 4036 9495 9520 8000 27
      40 1 28 1 lm207bb_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od27_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm207bb_od28_0 :
    lm207bb_odBoxOk 28 ⟨58, 59, 2, 11, 5, 0, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od28_1 :
    lm207bb_odBoxOk 28 ⟨59, 60, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od28_2 :
    lm207bb_odBoxOk 28 ⟨30, 31, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od28_3 :
    lm207bb_odBoxOk 28 ⟨31, 32, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od28_4 :
    lm207bb_odBoxOk 28 ⟨32, 33, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od28_5 :
    lm207bb_odBoxOk 28 ⟨33, 34, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od28_6 :
    lm207bb_odBoxOk 28 ⟨34, 35, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od28_7 :
    lm207bb_odBoxOk 28 ⟨35, 36, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od28_8 :
    lm207bb_odBoxOk 28 ⟨36, 37, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od28_9 :
    lm207bb_odBoxOk 28 ⟨37, 38, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od28_10 :
    lm207bb_odBoxOk 28 ⟨38, 40, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od28_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_pPos lm207bb_pNeg
      lm207bb_pPosCol lm207bb_pNegCol 4024 4036 9495 9520 8000 28
      40 1 29 1 lm207bb_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od28_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od28_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od28_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od28_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm207bb_od29_0 :
    lm207bb_odBoxOk 29 ⟨60, 61, 2, 10, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od29_1 :
    lm207bb_odBoxOk 29 ⟨61, 62, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od29_2 :
    lm207bb_odBoxOk 29 ⟨31, 32, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od29_3 :
    lm207bb_odBoxOk 29 ⟨32, 34, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od29_4 :
    lm207bb_odBoxOk 29 ⟨34, 36, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od29_5 :
    lm207bb_odBoxOk 29 ⟨36, 38, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od29_6 :
    lm207bb_odBoxOk 29 ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od29_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_pPos lm207bb_pNeg
      lm207bb_pPosCol lm207bb_pNegCol 4024 4036 9495 9520 8000 29
      40 1 30 1 lm207bb_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od29_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm207bb_od30_0 :
    lm207bb_odBoxOk 30 ⟨62, 63, 2, 9, 5, 0, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od30_1 :
    lm207bb_odBoxOk 30 ⟨63, 64, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od30_2 :
    lm207bb_odBoxOk 30 ⟨32, 33, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od30_3 :
    lm207bb_odBoxOk 30 ⟨33, 34, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od30_4 :
    lm207bb_odBoxOk 30 ⟨34, 35, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od30_5 :
    lm207bb_odBoxOk 30 ⟨35, 36, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od30_6 :
    lm207bb_odBoxOk 30 ⟨36, 37, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od30_7 :
    lm207bb_odBoxOk 30 ⟨37, 38, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od30_8 :
    lm207bb_odBoxOk 30 ⟨38, 39, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od30_9 :
    lm207bb_odBoxOk 30 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od30_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_pPos lm207bb_pNeg
      lm207bb_pPosCol lm207bb_pNegCol 4024 4036 9495 9520 8000 30
      40 1 31 1 lm207bb_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od30_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od30_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od30_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od30_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm207bb_od31_0 :
    lm207bb_odBoxOk 31 ⟨64, 65, 2, 8, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od31_1 :
    lm207bb_odBoxOk 31 ⟨65, 66, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od31_2 :
    lm207bb_odBoxOk 31 ⟨33, 34, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od31_3 :
    lm207bb_odBoxOk 31 ⟨34, 36, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od31_4 :
    lm207bb_odBoxOk 31 ⟨36, 38, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od31_5 :
    lm207bb_odBoxOk 31 ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od31_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_pPos lm207bb_pNeg
      lm207bb_pPosCol lm207bb_pNegCol 4024 4036 9495 9520 8000 31
      40 1 32 1 lm207bb_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od31_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm207bb_od32_0 :
    lm207bb_odBoxOk 32 ⟨66, 67, 2, 7, 5, 0, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od32_1 :
    lm207bb_odBoxOk 32 ⟨67, 68, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od32_2 :
    lm207bb_odBoxOk 32 ⟨34, 35, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od32_3 :
    lm207bb_odBoxOk 32 ⟨35, 36, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od32_4 :
    lm207bb_odBoxOk 32 ⟨36, 37, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od32_5 :
    lm207bb_odBoxOk 32 ⟨37, 38, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od32_6 :
    lm207bb_odBoxOk 32 ⟨38, 39, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od32_7 :
    lm207bb_odBoxOk 32 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od32_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_pPos lm207bb_pNeg
      lm207bb_pPosCol lm207bb_pNegCol 4024 4036 9495 9520 8000 32
      40 1 33 1 lm207bb_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od32_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od32_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od32_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm207bb_od33_0 :
    lm207bb_odBoxOk 33 ⟨68, 69, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od33_1 :
    lm207bb_odBoxOk 33 ⟨69, 70, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od33_2 :
    lm207bb_odBoxOk 33 ⟨35, 36, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od33_3 :
    lm207bb_odBoxOk 33 ⟨36, 38, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od33_4 :
    lm207bb_odBoxOk 33 ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od33_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_pPos lm207bb_pNeg
      lm207bb_pPosCol lm207bb_pNegCol 4024 4036 9495 9520 8000 33
      40 1 34 1 lm207bb_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od33_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm207bb_od34_0 :
    lm207bb_odBoxOk 34 ⟨70, 71, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od34_1 :
    lm207bb_odBoxOk 34 ⟨71, 72, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od34_2 :
    lm207bb_odBoxOk 34 ⟨36, 37, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od34_3 :
    lm207bb_odBoxOk 34 ⟨37, 38, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od34_4 :
    lm207bb_odBoxOk 34 ⟨38, 39, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od34_5 :
    lm207bb_odBoxOk 34 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od34_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_pPos lm207bb_pNeg
      lm207bb_pPosCol lm207bb_pNegCol 4024 4036 9495 9520 8000 34
      40 1 35 1 lm207bb_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od34_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od34_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm207bb_od35_0 :
    lm207bb_odBoxOk 35 ⟨72, 73, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od35_1 :
    lm207bb_odBoxOk 35 ⟨73, 74, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od35_2 :
    lm207bb_odBoxOk 35 ⟨37, 38, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od35_3 :
    lm207bb_odBoxOk 35 ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od35_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_pPos lm207bb_pNeg
      lm207bb_pPosCol lm207bb_pNegCol 4024 4036 9495 9520 8000 35
      40 1 36 1 lm207bb_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od35_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm207bb_od36_0 :
    lm207bb_odBoxOk 36 ⟨74, 75, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od36_1 :
    lm207bb_odBoxOk 36 ⟨75, 76, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od36_2 :
    lm207bb_odBoxOk 36 ⟨38, 39, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od36_3 :
    lm207bb_odBoxOk 36 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od36_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_pPos lm207bb_pNeg
      lm207bb_pPosCol lm207bb_pNegCol 4024 4036 9495 9520 8000 36
      40 1 37 1 lm207bb_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od36_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm207bb_od37_0 :
    lm207bb_odBoxOk 37 ⟨76, 77, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od37_1 :
    lm207bb_odBoxOk 37 ⟨77, 78, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od37_2 :
    lm207bb_odBoxOk 37 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od37_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_pPos lm207bb_pNeg
      lm207bb_pPosCol lm207bb_pNegCol 4024 4036 9495 9520 8000 37
      40 1 38 1 lm207bb_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od37_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm207bb_od38_0 :
    lm207bb_odBoxOk 38 ⟨78, 79, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od38_1 :
    lm207bb_odBoxOk 38 ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od38_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_pPos lm207bb_pNeg
      lm207bb_pPosCol lm207bb_pNegCol 4024 4036 9495 9520 8000 38
      40 1 39 1 lm207bb_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od38_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm207bb_odd_ok :
    checkOddContinuumFast s25_scale 9 s25_sqrt2I
      lm207bb_pPos lm207bb_pNeg
      lm207bb_pPosCol lm207bb_pNegCol 4024 4036 9495 9520 8000
      40 1 lm207bb_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact lm207bb_od0_ok
  | 1 => exact lm207bb_od1_ok
  | 2 => exact lm207bb_od2_ok
  | 3 => exact lm207bb_od3_ok
  | 4 => exact lm207bb_od4_ok
  | 5 => exact lm207bb_od5_ok
  | 6 => exact lm207bb_od6_ok
  | 7 => exact lm207bb_od7_ok
  | 8 => exact lm207bb_od8_ok
  | 9 => exact lm207bb_od9_ok
  | 10 => exact lm207bb_od10_ok
  | 11 => exact lm207bb_od11_ok
  | 12 => exact lm207bb_od12_ok
  | 13 => exact lm207bb_od13_ok
  | 14 => exact lm207bb_od14_ok
  | 15 => exact lm207bb_od15_ok
  | 16 => exact lm207bb_od16_ok
  | 17 => exact lm207bb_od17_ok
  | 18 => exact lm207bb_od18_ok
  | 19 => exact lm207bb_od19_ok
  | 20 => exact lm207bb_od20_ok
  | 21 => exact lm207bb_od21_ok
  | 22 => exact lm207bb_od22_ok
  | 23 => exact lm207bb_od23_ok
  | 24 => exact lm207bb_od24_ok
  | 25 => exact lm207bb_od25_ok
  | 26 => exact lm207bb_od26_ok
  | 27 => exact lm207bb_od27_ok
  | 28 => exact lm207bb_od28_ok
  | 29 => exact lm207bb_od29_ok
  | 30 => exact lm207bb_od30_ok
  | 31 => exact lm207bb_od31_ok
  | 32 => exact lm207bb_od32_ok
  | 33 => exact lm207bb_od33_ok
  | 34 => exact lm207bb_od34_ok
  | 35 => exact lm207bb_od35_ok
  | 36 => exact lm207bb_od36_ok
  | 37 => exact lm207bb_od37_ok
  | 38 => exact lm207bb_od38_ok
  | _ + 39 => simp [lm207bb_oddSpins] at hℓ

theorem lm207bb_excluded.{u, v} {ds de : ℝ}
    (hs0 : (4024 : ℝ) / 8000 ≤ ds) (hs1 : ds ≤ (4036 : ℝ) / 8000)
    (he0 : (9495 : ℝ) / 8000 ≤ de) (he1 : de ≤ (9520 : ℝ) / 8000) :
    ¬ isingMixedODE.{u, v} 9 (by decide) ds de :=
  lm207bb_excluded_of_parts
    lm207bb_coneE_ok lm207bb_coneP_ok lm207bb_coneN_ok
    lm207bb_iso_ok
    lm207bb_even_ok
    lm207bb_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
