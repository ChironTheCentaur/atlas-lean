/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB13c1Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB13c1Cone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB13c1Even
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB13c1Odd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB13c1Odd1

/-!
# Mixed Odd Continuum (Final) for `[0.516375, 0.517000] x [1.19765625, 1.20000000]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [18..38]` for `lm6HiB13c1` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiB13c1_od18_0 :
    lm6HiB13c1_odBoxOk 18 ⟨38, 39, 2, 21, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od18_1 :
    lm6HiB13c1_odBoxOk 18 ⟨78, 79, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od18_2 :
    lm6HiB13c1_odBoxOk 18 ⟨79, 81, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od18_3 :
    lm6HiB13c1_odBoxOk 18 ⟨81, 83, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od18_4 :
    lm6HiB13c1_odBoxOk 18 ⟨83, 87, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od18_5 :
    lm6HiB13c1_odBoxOk 18 ⟨87, 91, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od18_6 :
    lm6HiB13c1_odBoxOk 18 ⟨91, 95, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od18_7 :
    lm6HiB13c1_odBoxOk 18 ⟨95, 103, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od18_8 :
    lm6HiB13c1_odBoxOk 18 ⟨103, 111, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od18_9 :
    lm6HiB13c1_odBoxOk 18 ⟨111, 119, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od18_10 :
    lm6HiB13c1_odBoxOk 18 ⟨119, 127, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od18_11 :
    lm6HiB13c1_odBoxOk 18 ⟨127, 143, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od18_12 :
    lm6HiB13c1_odBoxOk 18 ⟨143, 159, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od18_13 :
    lm6HiB13c1_odBoxOk 18 ⟨159, 160, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od18_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13c1_pPos lm6HiB13c1_pNeg
      lm6HiB13c1_pPosCol lm6HiB13c1_pNegCol 16524 16544 38325 38400 32000 18
      40 1 19 1 lm6HiB13c1_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od18_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13c1_od19_0 :
    lm6HiB13c1_odBoxOk 19 ⟨40, 41, 2, 20, 8, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od19_1 :
    lm6HiB13c1_odBoxOk 19 ⟨82, 83, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od19_2 :
    lm6HiB13c1_odBoxOk 19 ⟨83, 84, 4, 20, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od19_3 :
    lm6HiB13c1_odBoxOk 19 ⟨42, 43, 2, 19, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od19_4 :
    lm6HiB13c1_odBoxOk 19 ⟨43, 44, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od19_5 :
    lm6HiB13c1_odBoxOk 19 ⟨44, 45, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od19_6 :
    lm6HiB13c1_odBoxOk 19 ⟨45, 47, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od19_7 :
    lm6HiB13c1_odBoxOk 19 ⟨47, 49, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od19_8 :
    lm6HiB13c1_odBoxOk 19 ⟨49, 51, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od19_9 :
    lm6HiB13c1_odBoxOk 19 ⟨51, 55, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od19_10 :
    lm6HiB13c1_odBoxOk 19 ⟨55, 59, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od19_11 :
    lm6HiB13c1_odBoxOk 19 ⟨59, 63, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od19_12 :
    lm6HiB13c1_odBoxOk 19 ⟨63, 67, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od19_13 :
    lm6HiB13c1_odBoxOk 19 ⟨67, 75, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od19_14 :
    lm6HiB13c1_odBoxOk 19 ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od19_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13c1_pPos lm6HiB13c1_pNeg
      lm6HiB13c1_pPosCol lm6HiB13c1_pNegCol 16524 16544 38325 38400 32000 19
      40 1 20 1 lm6HiB13c1_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od19_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13c1_od20_0 :
    lm6HiB13c1_odBoxOk 20 ⟨42, 43, 2, 19, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od20_1 :
    lm6HiB13c1_odBoxOk 20 ⟨43, 44, 2, 19, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od20_2 :
    lm6HiB13c1_odBoxOk 20 ⟨44, 45, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od20_3 :
    lm6HiB13c1_odBoxOk 20 ⟨45, 47, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od20_4 :
    lm6HiB13c1_odBoxOk 20 ⟨47, 49, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od20_5 :
    lm6HiB13c1_odBoxOk 20 ⟨49, 51, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od20_6 :
    lm6HiB13c1_odBoxOk 20 ⟨51, 55, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od20_7 :
    lm6HiB13c1_odBoxOk 20 ⟨55, 59, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od20_8 :
    lm6HiB13c1_odBoxOk 20 ⟨59, 63, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od20_9 :
    lm6HiB13c1_odBoxOk 20 ⟨63, 67, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od20_10 :
    lm6HiB13c1_odBoxOk 20 ⟨67, 75, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od20_11 :
    lm6HiB13c1_odBoxOk 20 ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od20_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13c1_pPos lm6HiB13c1_pNeg
      lm6HiB13c1_pPosCol lm6HiB13c1_pNegCol 16524 16544 38325 38400 32000 20
      40 1 21 1 lm6HiB13c1_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od20_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13c1_od21_0 :
    lm6HiB13c1_odBoxOk 21 ⟨44, 45, 2, 18, 8, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od21_1 :
    lm6HiB13c1_odBoxOk 21 ⟨90, 91, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od21_2 :
    lm6HiB13c1_odBoxOk 21 ⟨91, 93, 4, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od21_3 :
    lm6HiB13c1_odBoxOk 21 ⟨93, 95, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od21_4 :
    lm6HiB13c1_odBoxOk 21 ⟨95, 97, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od21_5 :
    lm6HiB13c1_odBoxOk 21 ⟨97, 101, 4, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od21_6 :
    lm6HiB13c1_odBoxOk 21 ⟨101, 105, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od21_7 :
    lm6HiB13c1_odBoxOk 21 ⟨105, 109, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od21_8 :
    lm6HiB13c1_odBoxOk 21 ⟨109, 117, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od21_9 :
    lm6HiB13c1_odBoxOk 21 ⟨117, 125, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od21_10 :
    lm6HiB13c1_odBoxOk 21 ⟨125, 133, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od21_11 :
    lm6HiB13c1_odBoxOk 21 ⟨133, 141, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od21_12 :
    lm6HiB13c1_odBoxOk 21 ⟨141, 157, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od21_13 :
    lm6HiB13c1_odBoxOk 21 ⟨157, 160, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od21_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13c1_pPos lm6HiB13c1_pNeg
      lm6HiB13c1_pPosCol lm6HiB13c1_pNegCol 16524 16544 38325 38400 32000 21
      40 1 22 1 lm6HiB13c1_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od21_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13c1_od22_0 :
    lm6HiB13c1_odBoxOk 22 ⟨46, 47, 2, 17, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od22_1 :
    lm6HiB13c1_odBoxOk 22 ⟨47, 48, 2, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od22_2 :
    lm6HiB13c1_odBoxOk 22 ⟨48, 49, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od22_3 :
    lm6HiB13c1_odBoxOk 22 ⟨49, 51, 2, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od22_4 :
    lm6HiB13c1_odBoxOk 22 ⟨51, 53, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od22_5 :
    lm6HiB13c1_odBoxOk 22 ⟨53, 55, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od22_6 :
    lm6HiB13c1_odBoxOk 22 ⟨55, 59, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od22_7 :
    lm6HiB13c1_odBoxOk 22 ⟨59, 63, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od22_8 :
    lm6HiB13c1_odBoxOk 22 ⟨63, 67, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od22_9 :
    lm6HiB13c1_odBoxOk 22 ⟨67, 75, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od22_10 :
    lm6HiB13c1_odBoxOk 22 ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od22_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13c1_pPos lm6HiB13c1_pNeg
      lm6HiB13c1_pPosCol lm6HiB13c1_pNegCol 16524 16544 38325 38400 32000 22
      40 1 23 1 lm6HiB13c1_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od22_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13c1_od23_0 :
    lm6HiB13c1_odBoxOk 23 ⟨48, 49, 2, 16, 9, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od23_1 :
    lm6HiB13c1_odBoxOk 23 ⟨98, 99, 4, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od23_2 :
    lm6HiB13c1_odBoxOk 23 ⟨99, 101, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od23_3 :
    lm6HiB13c1_odBoxOk 23 ⟨101, 103, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od23_4 :
    lm6HiB13c1_odBoxOk 23 ⟨103, 105, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od23_5 :
    lm6HiB13c1_odBoxOk 23 ⟨105, 109, 4, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od23_6 :
    lm6HiB13c1_odBoxOk 23 ⟨109, 113, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od23_7 :
    lm6HiB13c1_odBoxOk 23 ⟨113, 117, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od23_8 :
    lm6HiB13c1_odBoxOk 23 ⟨117, 125, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od23_9 :
    lm6HiB13c1_odBoxOk 23 ⟨125, 133, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od23_10 :
    lm6HiB13c1_odBoxOk 23 ⟨133, 141, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od23_11 :
    lm6HiB13c1_odBoxOk 23 ⟨141, 157, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od23_12 :
    lm6HiB13c1_odBoxOk 23 ⟨157, 160, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od23_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13c1_pPos lm6HiB13c1_pNeg
      lm6HiB13c1_pPosCol lm6HiB13c1_pNegCol 16524 16544 38325 38400 32000 23
      40 1 24 1 lm6HiB13c1_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od23_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od23_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13c1_od24_0 :
    lm6HiB13c1_odBoxOk 24 ⟨50, 51, 2, 15, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od24_1 :
    lm6HiB13c1_odBoxOk 24 ⟨51, 52, 2, 15, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od24_2 :
    lm6HiB13c1_odBoxOk 24 ⟨52, 53, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od24_3 :
    lm6HiB13c1_odBoxOk 24 ⟨53, 55, 2, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od24_4 :
    lm6HiB13c1_odBoxOk 24 ⟨55, 57, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od24_5 :
    lm6HiB13c1_odBoxOk 24 ⟨57, 59, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od24_6 :
    lm6HiB13c1_odBoxOk 24 ⟨59, 63, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od24_7 :
    lm6HiB13c1_odBoxOk 24 ⟨63, 67, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od24_8 :
    lm6HiB13c1_odBoxOk 24 ⟨67, 71, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od24_9 :
    lm6HiB13c1_odBoxOk 24 ⟨71, 79, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od24_10 :
    lm6HiB13c1_odBoxOk 24 ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od24_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13c1_pPos lm6HiB13c1_pNeg
      lm6HiB13c1_pPosCol lm6HiB13c1_pNegCol 16524 16544 38325 38400 32000 24
      40 1 25 1 lm6HiB13c1_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od24_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13c1_od25_0 :
    lm6HiB13c1_odBoxOk 25 ⟨52, 53, 2, 14, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od25_1 :
    lm6HiB13c1_odBoxOk 25 ⟨106, 107, 4, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od25_2 :
    lm6HiB13c1_odBoxOk 25 ⟨107, 109, 4, 14, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od25_3 :
    lm6HiB13c1_odBoxOk 25 ⟨109, 111, 4, 13, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od25_4 :
    lm6HiB13c1_odBoxOk 25 ⟨111, 113, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od25_5 :
    lm6HiB13c1_odBoxOk 25 ⟨113, 117, 4, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od25_6 :
    lm6HiB13c1_odBoxOk 25 ⟨117, 121, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od25_7 :
    lm6HiB13c1_odBoxOk 25 ⟨121, 125, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od25_8 :
    lm6HiB13c1_odBoxOk 25 ⟨125, 133, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od25_9 :
    lm6HiB13c1_odBoxOk 25 ⟨133, 141, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od25_10 :
    lm6HiB13c1_odBoxOk 25 ⟨141, 149, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od25_11 :
    lm6HiB13c1_odBoxOk 25 ⟨149, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od25_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13c1_pPos lm6HiB13c1_pNeg
      lm6HiB13c1_pPosCol lm6HiB13c1_pNegCol 16524 16544 38325 38400 32000 25
      40 1 26 1 lm6HiB13c1_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od25_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od25_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13c1_od26_0 :
    lm6HiB13c1_odBoxOk 26 ⟨54, 55, 2, 13, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od26_1 :
    lm6HiB13c1_odBoxOk 26 ⟨55, 56, 2, 13, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od26_2 :
    lm6HiB13c1_odBoxOk 26 ⟨56, 57, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od26_3 :
    lm6HiB13c1_odBoxOk 26 ⟨57, 59, 2, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od26_4 :
    lm6HiB13c1_odBoxOk 26 ⟨59, 61, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od26_5 :
    lm6HiB13c1_odBoxOk 26 ⟨61, 63, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od26_6 :
    lm6HiB13c1_odBoxOk 26 ⟨63, 67, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od26_7 :
    lm6HiB13c1_odBoxOk 26 ⟨67, 71, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od26_8 :
    lm6HiB13c1_odBoxOk 26 ⟨71, 75, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od26_9 :
    lm6HiB13c1_odBoxOk 26 ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od26_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13c1_pPos lm6HiB13c1_pNeg
      lm6HiB13c1_pPosCol lm6HiB13c1_pNegCol 16524 16544 38325 38400 32000 26
      40 1 27 1 lm6HiB13c1_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od26_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13c1_od27_0 :
    lm6HiB13c1_odBoxOk 27 ⟨56, 57, 2, 12, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od27_1 :
    lm6HiB13c1_odBoxOk 27 ⟨114, 115, 4, 12, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od27_2 :
    lm6HiB13c1_odBoxOk 27 ⟨115, 117, 4, 12, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od27_3 :
    lm6HiB13c1_odBoxOk 27 ⟨117, 119, 4, 11, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od27_4 :
    lm6HiB13c1_odBoxOk 27 ⟨119, 123, 4, 11, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od27_5 :
    lm6HiB13c1_odBoxOk 27 ⟨123, 127, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od27_6 :
    lm6HiB13c1_odBoxOk 27 ⟨127, 131, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od27_7 :
    lm6HiB13c1_odBoxOk 27 ⟨131, 139, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od27_8 :
    lm6HiB13c1_odBoxOk 27 ⟨139, 147, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od27_9 :
    lm6HiB13c1_odBoxOk 27 ⟨147, 160, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od27_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13c1_pPos lm6HiB13c1_pNeg
      lm6HiB13c1_pPosCol lm6HiB13c1_pNegCol 16524 16544 38325 38400 32000 27
      40 1 28 1 lm6HiB13c1_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od27_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od27_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13c1_od28_0 :
    lm6HiB13c1_odBoxOk 28 ⟨58, 59, 2, 11, 8, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od28_1 :
    lm6HiB13c1_odBoxOk 28 ⟨59, 60, 2, 11, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od28_2 :
    lm6HiB13c1_odBoxOk 28 ⟨60, 61, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od28_3 :
    lm6HiB13c1_odBoxOk 28 ⟨61, 63, 2, 10, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od28_4 :
    lm6HiB13c1_odBoxOk 28 ⟨63, 65, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od28_5 :
    lm6HiB13c1_odBoxOk 28 ⟨65, 67, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od28_6 :
    lm6HiB13c1_odBoxOk 28 ⟨67, 71, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od28_7 :
    lm6HiB13c1_odBoxOk 28 ⟨71, 75, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od28_8 :
    lm6HiB13c1_odBoxOk 28 ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od28_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13c1_pPos lm6HiB13c1_pNeg
      lm6HiB13c1_pPosCol lm6HiB13c1_pNegCol 16524 16544 38325 38400 32000 28
      40 1 29 1 lm6HiB13c1_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od28_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od28_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13c1_od29_0 :
    lm6HiB13c1_odBoxOk 29 ⟨60, 61, 2, 10, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od29_1 :
    lm6HiB13c1_odBoxOk 29 ⟨122, 123, 4, 10, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od29_2 :
    lm6HiB13c1_odBoxOk 29 ⟨123, 125, 4, 10, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od29_3 :
    lm6HiB13c1_odBoxOk 29 ⟨125, 127, 4, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od29_4 :
    lm6HiB13c1_odBoxOk 29 ⟨127, 131, 4, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od29_5 :
    lm6HiB13c1_odBoxOk 29 ⟨131, 135, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od29_6 :
    lm6HiB13c1_odBoxOk 29 ⟨135, 139, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od29_7 :
    lm6HiB13c1_odBoxOk 29 ⟨139, 147, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od29_8 :
    lm6HiB13c1_odBoxOk 29 ⟨294, 307, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od29_9 :
    lm6HiB13c1_odBoxOk 29 ⟨307, 320, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od29_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13c1_pPos lm6HiB13c1_pNeg
      lm6HiB13c1_pPosCol lm6HiB13c1_pNegCol 16524 16544 38325 38400 32000 29
      40 1 30 1 lm6HiB13c1_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od29_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od29_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od29_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od29_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13c1_od30_0 :
    lm6HiB13c1_odBoxOk 30 ⟨62, 63, 2, 9, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od30_1 :
    lm6HiB13c1_odBoxOk 30 ⟨63, 64, 2, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od30_2 :
    lm6HiB13c1_odBoxOk 30 ⟨64, 65, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od30_3 :
    lm6HiB13c1_odBoxOk 30 ⟨65, 67, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od30_4 :
    lm6HiB13c1_odBoxOk 30 ⟨67, 69, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od30_5 :
    lm6HiB13c1_odBoxOk 30 ⟨69, 71, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od30_6 :
    lm6HiB13c1_odBoxOk 30 ⟨71, 75, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od30_7 :
    lm6HiB13c1_odBoxOk 30 ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od30_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13c1_pPos lm6HiB13c1_pNeg
      lm6HiB13c1_pPosCol lm6HiB13c1_pNegCol 16524 16544 38325 38400 32000 30
      40 1 31 1 lm6HiB13c1_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od30_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od30_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13c1_od31_0 :
    lm6HiB13c1_odBoxOk 31 ⟨64, 65, 2, 8, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od31_1 :
    lm6HiB13c1_odBoxOk 31 ⟨130, 131, 4, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od31_2 :
    lm6HiB13c1_odBoxOk 31 ⟨131, 133, 4, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od31_3 :
    lm6HiB13c1_odBoxOk 31 ⟨133, 135, 4, 7, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od31_4 :
    lm6HiB13c1_odBoxOk 31 ⟨135, 139, 4, 7, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od31_5 :
    lm6HiB13c1_odBoxOk 31 ⟨139, 143, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od31_6 :
    lm6HiB13c1_odBoxOk 31 ⟨143, 147, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od31_7 :
    lm6HiB13c1_odBoxOk 31 ⟨147, 155, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od31_8 :
    lm6HiB13c1_odBoxOk 31 ⟨155, 160, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od31_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13c1_pPos lm6HiB13c1_pNeg
      lm6HiB13c1_pPosCol lm6HiB13c1_pNegCol 16524 16544 38325 38400 32000 31
      40 1 32 1 lm6HiB13c1_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od31_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od31_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od31_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od31_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13c1_od32_0 :
    lm6HiB13c1_odBoxOk 32 ⟨66, 67, 2, 7, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od32_1 :
    lm6HiB13c1_odBoxOk 32 ⟨67, 68, 2, 7, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od32_2 :
    lm6HiB13c1_odBoxOk 32 ⟨68, 69, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od32_3 :
    lm6HiB13c1_odBoxOk 32 ⟨69, 71, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od32_4 :
    lm6HiB13c1_odBoxOk 32 ⟨71, 73, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od32_5 :
    lm6HiB13c1_odBoxOk 32 ⟨73, 77, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od32_6 :
    lm6HiB13c1_odBoxOk 32 ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od32_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13c1_pPos lm6HiB13c1_pNeg
      lm6HiB13c1_pPosCol lm6HiB13c1_pNegCol 16524 16544 38325 38400 32000 32
      40 1 33 1 lm6HiB13c1_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od32_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od32_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13c1_od33_0 :
    lm6HiB13c1_odBoxOk 33 ⟨68, 69, 2, 6, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od33_1 :
    lm6HiB13c1_odBoxOk 33 ⟨138, 139, 4, 6, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od33_2 :
    lm6HiB13c1_odBoxOk 33 ⟨139, 141, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od33_3 :
    lm6HiB13c1_odBoxOk 33 ⟨141, 143, 4, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od33_4 :
    lm6HiB13c1_odBoxOk 33 ⟨143, 147, 4, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od33_5 :
    lm6HiB13c1_odBoxOk 33 ⟨147, 151, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od33_6 :
    lm6HiB13c1_odBoxOk 33 ⟨151, 155, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od33_7 :
    lm6HiB13c1_odBoxOk 33 ⟨155, 160, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od33_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13c1_pPos lm6HiB13c1_pNeg
      lm6HiB13c1_pPosCol lm6HiB13c1_pNegCol 16524 16544 38325 38400 32000 33
      40 1 34 1 lm6HiB13c1_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od33_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od33_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od33_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od33_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13c1_od34_0 :
    lm6HiB13c1_odBoxOk 34 ⟨70, 71, 2, 5, 5, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od34_1 :
    lm6HiB13c1_odBoxOk 34 ⟨71, 72, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od34_2 :
    lm6HiB13c1_odBoxOk 34 ⟨36, 37, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od34_3 :
    lm6HiB13c1_odBoxOk 34 ⟨37, 38, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od34_4 :
    lm6HiB13c1_odBoxOk 34 ⟨38, 39, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od34_5 :
    lm6HiB13c1_odBoxOk 34 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od34_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13c1_pPos lm6HiB13c1_pNeg
      lm6HiB13c1_pPosCol lm6HiB13c1_pNegCol 16524 16544 38325 38400 32000 34
      40 1 35 1 lm6HiB13c1_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od34_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od34_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13c1_od35_0 :
    lm6HiB13c1_odBoxOk 35 ⟨72, 73, 2, 4, 4, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od35_1 :
    lm6HiB13c1_odBoxOk 35 ⟨146, 147, 4, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od35_2 :
    lm6HiB13c1_odBoxOk 35 ⟨147, 149, 4, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od35_3 :
    lm6HiB13c1_odBoxOk 35 ⟨149, 151, 4, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od35_4 :
    lm6HiB13c1_odBoxOk 35 ⟨151, 155, 4, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od35_5 :
    lm6HiB13c1_odBoxOk 35 ⟨155, 160, 4, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od35_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13c1_pPos lm6HiB13c1_pNeg
      lm6HiB13c1_pPosCol lm6HiB13c1_pNegCol 16524 16544 38325 38400 32000 35
      40 1 36 1 lm6HiB13c1_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od35_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od35_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od35_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13c1_od36_0 :
    lm6HiB13c1_odBoxOk 36 ⟨74, 75, 2, 3, 3, 4, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od36_1 :
    lm6HiB13c1_odBoxOk 36 ⟨75, 76, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od36_2 :
    lm6HiB13c1_odBoxOk 36 ⟨38, 39, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od36_3 :
    lm6HiB13c1_odBoxOk 36 ⟨39, 40, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od36_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13c1_pPos lm6HiB13c1_pNeg
      lm6HiB13c1_pPosCol lm6HiB13c1_pNegCol 16524 16544 38325 38400 32000 36
      40 1 37 1 lm6HiB13c1_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od36_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13c1_od37_0 :
    lm6HiB13c1_odBoxOk 37 ⟨76, 77, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od37_1 :
    lm6HiB13c1_odBoxOk 37 ⟨77, 78, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od37_2 :
    lm6HiB13c1_odBoxOk 37 ⟨39, 40, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od37_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13c1_pPos lm6HiB13c1_pNeg
      lm6HiB13c1_pPosCol lm6HiB13c1_pNegCol 16524 16544 38325 38400 32000 37
      40 1 38 1 lm6HiB13c1_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od37_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13c1_od38_0 :
    lm6HiB13c1_odBoxOk 38 ⟨78, 79, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od38_1 :
    lm6HiB13c1_odBoxOk 38 ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13c1_od38_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13c1_pPos lm6HiB13c1_pNeg
      lm6HiB13c1_pPosCol lm6HiB13c1_pNegCol 16524 16544 38325 38400 32000 38
      40 1 39 1 lm6HiB13c1_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13c1_od38_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13c1_odd_ok :
    checkOddContinuumFast s20_scale 7 s20_sqrt2I
      lm6HiB13c1_pPos lm6HiB13c1_pNeg
      lm6HiB13c1_pPosCol lm6HiB13c1_pNegCol 16524 16544 38325 38400 32000
      40 1 lm6HiB13c1_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact lm6HiB13c1_od0_ok
  | 1 => exact lm6HiB13c1_od1_ok
  | 2 => exact lm6HiB13c1_od2_ok
  | 3 => exact lm6HiB13c1_od3_ok
  | 4 => exact lm6HiB13c1_od4_ok
  | 5 => exact lm6HiB13c1_od5_ok
  | 6 => exact lm6HiB13c1_od6_ok
  | 7 => exact lm6HiB13c1_od7_ok
  | 8 => exact lm6HiB13c1_od8_ok
  | 9 => exact lm6HiB13c1_od9_ok
  | 10 => exact lm6HiB13c1_od10_ok
  | 11 => exact lm6HiB13c1_od11_ok
  | 12 => exact lm6HiB13c1_od12_ok
  | 13 => exact lm6HiB13c1_od13_ok
  | 14 => exact lm6HiB13c1_od14_ok
  | 15 => exact lm6HiB13c1_od15_ok
  | 16 => exact lm6HiB13c1_od16_ok
  | 17 => exact lm6HiB13c1_od17_ok
  | 18 => exact lm6HiB13c1_od18_ok
  | 19 => exact lm6HiB13c1_od19_ok
  | 20 => exact lm6HiB13c1_od20_ok
  | 21 => exact lm6HiB13c1_od21_ok
  | 22 => exact lm6HiB13c1_od22_ok
  | 23 => exact lm6HiB13c1_od23_ok
  | 24 => exact lm6HiB13c1_od24_ok
  | 25 => exact lm6HiB13c1_od25_ok
  | 26 => exact lm6HiB13c1_od26_ok
  | 27 => exact lm6HiB13c1_od27_ok
  | 28 => exact lm6HiB13c1_od28_ok
  | 29 => exact lm6HiB13c1_od29_ok
  | 30 => exact lm6HiB13c1_od30_ok
  | 31 => exact lm6HiB13c1_od31_ok
  | 32 => exact lm6HiB13c1_od32_ok
  | 33 => exact lm6HiB13c1_od33_ok
  | 34 => exact lm6HiB13c1_od34_ok
  | 35 => exact lm6HiB13c1_od35_ok
  | 36 => exact lm6HiB13c1_od36_ok
  | 37 => exact lm6HiB13c1_od37_ok
  | 38 => exact lm6HiB13c1_od38_ok
  | _ + 39 => simp [lm6HiB13c1_oddSpins] at hℓ

theorem lm6HiB13c1_excluded.{u, v} {ds de : ℝ}
    (hs0 : (16524 : ℝ) / 32000 ≤ ds) (hs1 : ds ≤ (16544 : ℝ) / 32000)
    (he0 : (38325 : ℝ) / 32000 ≤ de) (he1 : de ≤ (38400 : ℝ) / 32000) :
    ¬ isingMixedODE.{u, v} 7 (by decide) ds de :=
  lm6HiB13c1_excluded_of_parts
    lm6HiB13c1_coneE_ok lm6HiB13c1_coneP_ok lm6HiB13c1_coneN_ok
    lm6HiB13c1_even_ok
    lm6HiB13c1_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
