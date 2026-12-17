/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbbCore

/-!
# Mixed Odd Continuum Chunk 1 for `[0.5170, 0.5184] x [1.120313, 1.125000]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..30]` for `botB2ba1bbb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2ba1bbb_od6_0 :
    botB2ba1bbb_odBoxOk 6 ⟨14, 15, 2, 33, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od6_1 :
    botB2ba1bbb_odBoxOk 6 ⟨30, 31, 4, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od6_2 :
    botB2ba1bbb_odBoxOk 6 ⟨31, 33, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od6_3 :
    botB2ba1bbb_odBoxOk 6 ⟨33, 35, 4, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od6_4 :
    botB2ba1bbb_odBoxOk 6 ⟨35, 37, 4, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od6_5 :
    botB2ba1bbb_odBoxOk 6 ⟨37, 41, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od6_6 :
    botB2ba1bbb_odBoxOk 6 ⟨41, 45, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od6_7 :
    botB2ba1bbb_odBoxOk 6 ⟨45, 49, 4, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od6_8 :
    botB2ba1bbb_odBoxOk 6 ⟨49, 53, 4, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od6_9 :
    botB2ba1bbb_odBoxOk 6 ⟨53, 57, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od6_10 :
    botB2ba1bbb_odBoxOk 6 ⟨57, 65, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od6_11 :
    botB2ba1bbb_odBoxOk 6 ⟨65, 73, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od6_12 :
    botB2ba1bbb_odBoxOk 6 ⟨73, 81, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od6_13 :
    botB2ba1bbb_odBoxOk 6 ⟨81, 89, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od6_14 :
    botB2ba1bbb_odBoxOk 6 ⟨89, 97, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od6_15 :
    botB2ba1bbb_odBoxOk 6 ⟨97, 113, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od6_16 :
    botB2ba1bbb_odBoxOk 6 ⟨113, 129, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od6_17 :
    botB2ba1bbb_odBoxOk 6 ⟨129, 145, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od6_18 :
    botB2ba1bbb_odBoxOk 6 ⟨145, 160, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bbb_od6_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_pPos botB2ba1bbb_pNeg
      botB2ba1bbb_pPosCol botB2ba1bbb_pNegCol 41360 41472 89625 90000 80000 6
      40 1 7 1 botB2ba1bbb_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od6_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_od7_0 :
    botB2ba1bbb_odBoxOk 7 ⟨32, 33, 4, 32, 5, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od7_1 :
    botB2ba1bbb_odBoxOk 7 ⟨33, 34, 4, 32, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od7_2 :
    botB2ba1bbb_odBoxOk 7 ⟨34, 35, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od7_3 :
    botB2ba1bbb_odBoxOk 7 ⟨35, 36, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od7_4 :
    botB2ba1bbb_odBoxOk 7 ⟨36, 37, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od7_5 :
    botB2ba1bbb_odBoxOk 7 ⟨37, 39, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od7_6 :
    botB2ba1bbb_odBoxOk 7 ⟨39, 41, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od7_7 :
    botB2ba1bbb_odBoxOk 7 ⟨41, 43, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od7_8 :
    botB2ba1bbb_odBoxOk 7 ⟨43, 47, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od7_9 :
    botB2ba1bbb_odBoxOk 7 ⟨47, 51, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od7_10 :
    botB2ba1bbb_odBoxOk 7 ⟨51, 55, 4, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od7_11 :
    botB2ba1bbb_odBoxOk 7 ⟨55, 59, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od7_12 :
    botB2ba1bbb_odBoxOk 7 ⟨59, 67, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od7_13 :
    botB2ba1bbb_odBoxOk 7 ⟨67, 75, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od7_14 :
    botB2ba1bbb_odBoxOk 7 ⟨75, 83, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od7_15 :
    botB2ba1bbb_odBoxOk 7 ⟨83, 91, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od7_16 :
    botB2ba1bbb_odBoxOk 7 ⟨91, 99, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od7_17 :
    botB2ba1bbb_odBoxOk 7 ⟨99, 115, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od7_18 :
    botB2ba1bbb_odBoxOk 7 ⟨115, 131, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od7_19 :
    botB2ba1bbb_odBoxOk 7 ⟨131, 147, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od7_20 :
    botB2ba1bbb_odBoxOk 7 ⟨147, 160, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bbb_od7_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_pPos botB2ba1bbb_pNeg
      botB2ba1bbb_pPosCol botB2ba1bbb_pNegCol 41360 41472 89625 90000 80000 7
      40 1 8 1 botB2ba1bbb_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od7_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_od8_0 :
    botB2ba1bbb_odBoxOk 8 ⟨18, 19, 2, 31, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od8_1 :
    botB2ba1bbb_odBoxOk 8 ⟨38, 39, 4, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od8_2 :
    botB2ba1bbb_odBoxOk 8 ⟨39, 41, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od8_3 :
    botB2ba1bbb_odBoxOk 8 ⟨41, 43, 4, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od8_4 :
    botB2ba1bbb_odBoxOk 8 ⟨43, 47, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od8_5 :
    botB2ba1bbb_odBoxOk 8 ⟨47, 51, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od8_6 :
    botB2ba1bbb_odBoxOk 8 ⟨51, 55, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od8_7 :
    botB2ba1bbb_odBoxOk 8 ⟨55, 59, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od8_8 :
    botB2ba1bbb_odBoxOk 8 ⟨59, 63, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od8_9 :
    botB2ba1bbb_odBoxOk 8 ⟨63, 71, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od8_10 :
    botB2ba1bbb_odBoxOk 8 ⟨71, 79, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od8_11 :
    botB2ba1bbb_odBoxOk 8 ⟨79, 87, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od8_12 :
    botB2ba1bbb_odBoxOk 8 ⟨87, 95, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od8_13 :
    botB2ba1bbb_odBoxOk 8 ⟨95, 103, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od8_14 :
    botB2ba1bbb_odBoxOk 8 ⟨103, 119, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od8_15 :
    botB2ba1bbb_odBoxOk 8 ⟨119, 135, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od8_16 :
    botB2ba1bbb_odBoxOk 8 ⟨135, 151, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od8_17 :
    botB2ba1bbb_odBoxOk 8 ⟨151, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bbb_od8_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_pPos botB2ba1bbb_pNeg
      botB2ba1bbb_pPosCol botB2ba1bbb_pNegCol 41360 41472 89625 90000 80000 8
      40 1 9 1 botB2ba1bbb_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od8_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_od9_0 :
    botB2ba1bbb_odBoxOk 9 ⟨40, 41, 4, 30, 5, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od9_1 :
    botB2ba1bbb_odBoxOk 9 ⟨41, 43, 4, 30, 8, 3, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od9_2 :
    botB2ba1bbb_odBoxOk 9 ⟨43, 44, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od9_3 :
    botB2ba1bbb_odBoxOk 9 ⟨22, 23, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od9_4 :
    botB2ba1bbb_odBoxOk 9 ⟨23, 24, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od9_5 :
    botB2ba1bbb_odBoxOk 9 ⟨24, 25, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od9_6 :
    botB2ba1bbb_odBoxOk 9 ⟨25, 27, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od9_7 :
    botB2ba1bbb_odBoxOk 9 ⟨27, 29, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od9_8 :
    botB2ba1bbb_odBoxOk 9 ⟨29, 31, 2, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od9_9 :
    botB2ba1bbb_odBoxOk 9 ⟨31, 35, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od9_10 :
    botB2ba1bbb_odBoxOk 9 ⟨35, 39, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od9_11 :
    botB2ba1bbb_odBoxOk 9 ⟨39, 43, 2, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od9_12 :
    botB2ba1bbb_odBoxOk 9 ⟨43, 47, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od9_13 :
    botB2ba1bbb_odBoxOk 9 ⟨47, 51, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od9_14 :
    botB2ba1bbb_odBoxOk 9 ⟨51, 59, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od9_15 :
    botB2ba1bbb_odBoxOk 9 ⟨59, 67, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od9_16 :
    botB2ba1bbb_odBoxOk 9 ⟨67, 75, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od9_17 :
    botB2ba1bbb_odBoxOk 9 ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bbb_od9_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_pPos botB2ba1bbb_pNeg
      botB2ba1bbb_pPosCol botB2ba1bbb_pNegCol 41360 41472 89625 90000 80000 9
      40 1 10 1 botB2ba1bbb_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od9_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_od10_0 :
    botB2ba1bbb_odBoxOk 10 ⟨22, 23, 2, 29, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od10_1 :
    botB2ba1bbb_odBoxOk 10 ⟨23, 24, 2, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od10_2 :
    botB2ba1bbb_odBoxOk 10 ⟨24, 25, 2, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od10_3 :
    botB2ba1bbb_odBoxOk 10 ⟨25, 27, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od10_4 :
    botB2ba1bbb_odBoxOk 10 ⟨27, 29, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od10_5 :
    botB2ba1bbb_odBoxOk 10 ⟨29, 31, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od10_6 :
    botB2ba1bbb_odBoxOk 10 ⟨31, 33, 2, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od10_7 :
    botB2ba1bbb_odBoxOk 10 ⟨33, 37, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od10_8 :
    botB2ba1bbb_odBoxOk 10 ⟨37, 41, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od10_9 :
    botB2ba1bbb_odBoxOk 10 ⟨41, 45, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od10_10 :
    botB2ba1bbb_odBoxOk 10 ⟨45, 49, 2, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od10_11 :
    botB2ba1bbb_odBoxOk 10 ⟨49, 53, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od10_12 :
    botB2ba1bbb_odBoxOk 10 ⟨53, 61, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od10_13 :
    botB2ba1bbb_odBoxOk 10 ⟨61, 69, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od10_14 :
    botB2ba1bbb_odBoxOk 10 ⟨69, 77, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od10_15 :
    botB2ba1bbb_odBoxOk 10 ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bbb_od10_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_pPos botB2ba1bbb_pNeg
      botB2ba1bbb_pPosCol botB2ba1bbb_pNegCol 41360 41472 89625 90000 80000 10
      40 1 11 1 botB2ba1bbb_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od10_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_od11_0 :
    botB2ba1bbb_odBoxOk 11 ⟨24, 25, 2, 28, 7, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od11_1 :
    botB2ba1bbb_odBoxOk 11 ⟨50, 51, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od11_2 :
    botB2ba1bbb_odBoxOk 11 ⟨51, 53, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od11_3 :
    botB2ba1bbb_odBoxOk 11 ⟨53, 55, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od11_4 :
    botB2ba1bbb_odBoxOk 11 ⟨55, 57, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od11_5 :
    botB2ba1bbb_odBoxOk 11 ⟨57, 61, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od11_6 :
    botB2ba1bbb_odBoxOk 11 ⟨61, 65, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od11_7 :
    botB2ba1bbb_odBoxOk 11 ⟨65, 69, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od11_8 :
    botB2ba1bbb_odBoxOk 11 ⟨69, 77, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od11_9 :
    botB2ba1bbb_odBoxOk 11 ⟨77, 85, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od11_10 :
    botB2ba1bbb_odBoxOk 11 ⟨85, 93, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od11_11 :
    botB2ba1bbb_odBoxOk 11 ⟨93, 101, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od11_12 :
    botB2ba1bbb_odBoxOk 11 ⟨101, 117, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od11_13 :
    botB2ba1bbb_odBoxOk 11 ⟨117, 133, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od11_14 :
    botB2ba1bbb_odBoxOk 11 ⟨133, 149, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od11_15 :
    botB2ba1bbb_odBoxOk 11 ⟨149, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bbb_od11_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_pPos botB2ba1bbb_pNeg
      botB2ba1bbb_pPosCol botB2ba1bbb_pNegCol 41360 41472 89625 90000 80000 11
      40 1 12 1 botB2ba1bbb_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od11_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_od12_0 :
    botB2ba1bbb_odBoxOk 12 ⟨26, 27, 2, 27, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od12_1 :
    botB2ba1bbb_odBoxOk 12 ⟨27, 28, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od12_2 :
    botB2ba1bbb_odBoxOk 12 ⟨28, 29, 2, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od12_3 :
    botB2ba1bbb_odBoxOk 12 ⟨29, 31, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od12_4 :
    botB2ba1bbb_odBoxOk 12 ⟨31, 33, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od12_5 :
    botB2ba1bbb_odBoxOk 12 ⟨33, 35, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od12_6 :
    botB2ba1bbb_odBoxOk 12 ⟨35, 37, 2, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od12_7 :
    botB2ba1bbb_odBoxOk 12 ⟨37, 41, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od12_8 :
    botB2ba1bbb_odBoxOk 12 ⟨41, 45, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od12_9 :
    botB2ba1bbb_odBoxOk 12 ⟨45, 49, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od12_10 :
    botB2ba1bbb_odBoxOk 12 ⟨49, 53, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od12_11 :
    botB2ba1bbb_odBoxOk 12 ⟨53, 57, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od12_12 :
    botB2ba1bbb_odBoxOk 12 ⟨57, 65, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od12_13 :
    botB2ba1bbb_odBoxOk 12 ⟨65, 73, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od12_14 :
    botB2ba1bbb_odBoxOk 12 ⟨73, 80, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bbb_od12_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_pPos botB2ba1bbb_pNeg
      botB2ba1bbb_pPosCol botB2ba1bbb_pNegCol 41360 41472 89625 90000 80000 12
      40 1 13 1 botB2ba1bbb_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od12_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_od13_0 :
    botB2ba1bbb_odBoxOk 13 ⟨28, 29, 2, 26, 7, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od13_1 :
    botB2ba1bbb_odBoxOk 13 ⟨58, 59, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od13_2 :
    botB2ba1bbb_odBoxOk 13 ⟨59, 61, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od13_3 :
    botB2ba1bbb_odBoxOk 13 ⟨61, 63, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od13_4 :
    botB2ba1bbb_odBoxOk 13 ⟨63, 65, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od13_5 :
    botB2ba1bbb_odBoxOk 13 ⟨65, 69, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od13_6 :
    botB2ba1bbb_odBoxOk 13 ⟨69, 73, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od13_7 :
    botB2ba1bbb_odBoxOk 13 ⟨73, 77, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od13_8 :
    botB2ba1bbb_odBoxOk 13 ⟨77, 85, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od13_9 :
    botB2ba1bbb_odBoxOk 13 ⟨85, 93, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od13_10 :
    botB2ba1bbb_odBoxOk 13 ⟨93, 101, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od13_11 :
    botB2ba1bbb_odBoxOk 13 ⟨101, 109, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od13_12 :
    botB2ba1bbb_odBoxOk 13 ⟨109, 125, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od13_13 :
    botB2ba1bbb_odBoxOk 13 ⟨125, 141, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od13_14 :
    botB2ba1bbb_odBoxOk 13 ⟨141, 157, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od13_15 :
    botB2ba1bbb_odBoxOk 13 ⟨157, 160, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bbb_od13_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_pPos botB2ba1bbb_pNeg
      botB2ba1bbb_pPosCol botB2ba1bbb_pNegCol 41360 41472 89625 90000 80000 13
      40 1 14 1 botB2ba1bbb_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od13_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_od14_0 :
    botB2ba1bbb_odBoxOk 14 ⟨30, 31, 2, 25, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od14_1 :
    botB2ba1bbb_odBoxOk 14 ⟨31, 32, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od14_2 :
    botB2ba1bbb_odBoxOk 14 ⟨32, 33, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od14_3 :
    botB2ba1bbb_odBoxOk 14 ⟨33, 35, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od14_4 :
    botB2ba1bbb_odBoxOk 14 ⟨35, 37, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od14_5 :
    botB2ba1bbb_odBoxOk 14 ⟨37, 39, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od14_6 :
    botB2ba1bbb_odBoxOk 14 ⟨39, 41, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od14_7 :
    botB2ba1bbb_odBoxOk 14 ⟨41, 45, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od14_8 :
    botB2ba1bbb_odBoxOk 14 ⟨45, 49, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od14_9 :
    botB2ba1bbb_odBoxOk 14 ⟨49, 53, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od14_10 :
    botB2ba1bbb_odBoxOk 14 ⟨53, 57, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od14_11 :
    botB2ba1bbb_odBoxOk 14 ⟨57, 65, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od14_12 :
    botB2ba1bbb_odBoxOk 14 ⟨65, 73, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od14_13 :
    botB2ba1bbb_odBoxOk 14 ⟨73, 80, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bbb_od14_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_pPos botB2ba1bbb_pNeg
      botB2ba1bbb_pPosCol botB2ba1bbb_pNegCol 41360 41472 89625 90000 80000 14
      40 1 15 1 botB2ba1bbb_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od14_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_od15_0 :
    botB2ba1bbb_odBoxOk 15 ⟨32, 33, 2, 24, 7, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od15_1 :
    botB2ba1bbb_odBoxOk 15 ⟨66, 67, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od15_2 :
    botB2ba1bbb_odBoxOk 15 ⟨67, 69, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od15_3 :
    botB2ba1bbb_odBoxOk 15 ⟨69, 71, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od15_4 :
    botB2ba1bbb_odBoxOk 15 ⟨71, 75, 4, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od15_5 :
    botB2ba1bbb_odBoxOk 15 ⟨75, 79, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od15_6 :
    botB2ba1bbb_odBoxOk 15 ⟨79, 83, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od15_7 :
    botB2ba1bbb_odBoxOk 15 ⟨83, 91, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od15_8 :
    botB2ba1bbb_odBoxOk 15 ⟨91, 99, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od15_9 :
    botB2ba1bbb_odBoxOk 15 ⟨99, 107, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od15_10 :
    botB2ba1bbb_odBoxOk 15 ⟨107, 115, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od15_11 :
    botB2ba1bbb_odBoxOk 15 ⟨115, 131, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od15_12 :
    botB2ba1bbb_odBoxOk 15 ⟨131, 147, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od15_13 :
    botB2ba1bbb_odBoxOk 15 ⟨147, 160, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bbb_od15_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_pPos botB2ba1bbb_pNeg
      botB2ba1bbb_pPosCol botB2ba1bbb_pNegCol 41360 41472 89625 90000 80000 15
      40 1 16 1 botB2ba1bbb_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od15_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_od16_0 :
    botB2ba1bbb_odBoxOk 16 ⟨34, 35, 2, 23, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od16_1 :
    botB2ba1bbb_odBoxOk 16 ⟨35, 36, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od16_2 :
    botB2ba1bbb_odBoxOk 16 ⟨36, 37, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od16_3 :
    botB2ba1bbb_odBoxOk 16 ⟨37, 39, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od16_4 :
    botB2ba1bbb_odBoxOk 16 ⟨39, 41, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od16_5 :
    botB2ba1bbb_odBoxOk 16 ⟨41, 43, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od16_6 :
    botB2ba1bbb_odBoxOk 16 ⟨43, 47, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od16_7 :
    botB2ba1bbb_odBoxOk 16 ⟨47, 51, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od16_8 :
    botB2ba1bbb_odBoxOk 16 ⟨51, 55, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od16_9 :
    botB2ba1bbb_odBoxOk 16 ⟨55, 59, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od16_10 :
    botB2ba1bbb_odBoxOk 16 ⟨59, 63, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od16_11 :
    botB2ba1bbb_odBoxOk 16 ⟨63, 71, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od16_12 :
    botB2ba1bbb_odBoxOk 16 ⟨71, 79, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od16_13 :
    botB2ba1bbb_odBoxOk 16 ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bbb_od16_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_pPos botB2ba1bbb_pNeg
      botB2ba1bbb_pPosCol botB2ba1bbb_pNegCol 41360 41472 89625 90000 80000 16
      40 1 17 1 botB2ba1bbb_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od16_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_od17_0 :
    botB2ba1bbb_odBoxOk 17 ⟨36, 37, 2, 22, 7, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od17_1 :
    botB2ba1bbb_odBoxOk 17 ⟨74, 75, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od17_2 :
    botB2ba1bbb_odBoxOk 17 ⟨75, 77, 4, 22, 11, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od17_3 :
    botB2ba1bbb_odBoxOk 17 ⟨77, 79, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od17_4 :
    botB2ba1bbb_odBoxOk 17 ⟨79, 83, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od17_5 :
    botB2ba1bbb_odBoxOk 17 ⟨83, 87, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od17_6 :
    botB2ba1bbb_odBoxOk 17 ⟨87, 91, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od17_7 :
    botB2ba1bbb_odBoxOk 17 ⟨91, 99, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od17_8 :
    botB2ba1bbb_odBoxOk 17 ⟨99, 107, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od17_9 :
    botB2ba1bbb_odBoxOk 17 ⟨107, 115, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od17_10 :
    botB2ba1bbb_odBoxOk 17 ⟨115, 123, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od17_11 :
    botB2ba1bbb_odBoxOk 17 ⟨123, 139, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od17_12 :
    botB2ba1bbb_odBoxOk 17 ⟨139, 155, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od17_13 :
    botB2ba1bbb_odBoxOk 17 ⟨155, 160, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bbb_od17_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_pPos botB2ba1bbb_pNeg
      botB2ba1bbb_pPosCol botB2ba1bbb_pNegCol 41360 41472 89625 90000 80000 17
      40 1 18 1 botB2ba1bbb_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od17_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_od18_0 :
    botB2ba1bbb_odBoxOk 18 ⟨38, 39, 2, 21, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od18_1 :
    botB2ba1bbb_odBoxOk 18 ⟨39, 40, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od18_2 :
    botB2ba1bbb_odBoxOk 18 ⟨20, 21, 1, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od18_3 :
    botB2ba1bbb_odBoxOk 18 ⟨21, 22, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od18_4 :
    botB2ba1bbb_odBoxOk 18 ⟨22, 23, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od18_5 :
    botB2ba1bbb_odBoxOk 18 ⟨23, 24, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od18_6 :
    botB2ba1bbb_odBoxOk 18 ⟨24, 26, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od18_7 :
    botB2ba1bbb_odBoxOk 18 ⟨26, 28, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od18_8 :
    botB2ba1bbb_odBoxOk 18 ⟨28, 30, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od18_9 :
    botB2ba1bbb_odBoxOk 18 ⟨30, 32, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od18_10 :
    botB2ba1bbb_odBoxOk 18 ⟨32, 36, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od18_11 :
    botB2ba1bbb_odBoxOk 18 ⟨36, 40, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bbb_od18_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_pPos botB2ba1bbb_pNeg
      botB2ba1bbb_pPosCol botB2ba1bbb_pNegCol 41360 41472 89625 90000 80000 18
      40 1 19 1 botB2ba1bbb_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od18_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_od19_0 :
    botB2ba1bbb_odBoxOk 19 ⟨40, 41, 2, 20, 7, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od19_1 :
    botB2ba1bbb_odBoxOk 19 ⟨82, 83, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od19_2 :
    botB2ba1bbb_odBoxOk 19 ⟨83, 85, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od19_3 :
    botB2ba1bbb_odBoxOk 19 ⟨85, 87, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od19_4 :
    botB2ba1bbb_odBoxOk 19 ⟨87, 91, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od19_5 :
    botB2ba1bbb_odBoxOk 19 ⟨91, 95, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od19_6 :
    botB2ba1bbb_odBoxOk 19 ⟨95, 99, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od19_7 :
    botB2ba1bbb_odBoxOk 19 ⟨99, 107, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od19_8 :
    botB2ba1bbb_odBoxOk 19 ⟨107, 115, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od19_9 :
    botB2ba1bbb_odBoxOk 19 ⟨115, 123, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od19_10 :
    botB2ba1bbb_odBoxOk 19 ⟨123, 131, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od19_11 :
    botB2ba1bbb_odBoxOk 19 ⟨131, 147, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od19_12 :
    botB2ba1bbb_odBoxOk 19 ⟨147, 160, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bbb_od19_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_pPos botB2ba1bbb_pNeg
      botB2ba1bbb_pPosCol botB2ba1bbb_pNegCol 41360 41472 89625 90000 80000 19
      40 1 20 1 botB2ba1bbb_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od19_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_od20_0 :
    botB2ba1bbb_odBoxOk 20 ⟨42, 43, 2, 19, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od20_1 :
    botB2ba1bbb_odBoxOk 20 ⟨43, 44, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od20_2 :
    botB2ba1bbb_odBoxOk 20 ⟨22, 23, 1, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od20_3 :
    botB2ba1bbb_odBoxOk 20 ⟨23, 24, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od20_4 :
    botB2ba1bbb_odBoxOk 20 ⟨24, 25, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od20_5 :
    botB2ba1bbb_odBoxOk 20 ⟨25, 27, 1, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od20_6 :
    botB2ba1bbb_odBoxOk 20 ⟨27, 29, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od20_7 :
    botB2ba1bbb_odBoxOk 20 ⟨29, 31, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od20_8 :
    botB2ba1bbb_odBoxOk 20 ⟨31, 33, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od20_9 :
    botB2ba1bbb_odBoxOk 20 ⟨33, 37, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od20_10 :
    botB2ba1bbb_odBoxOk 20 ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bbb_od20_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_pPos botB2ba1bbb_pNeg
      botB2ba1bbb_pPosCol botB2ba1bbb_pNegCol 41360 41472 89625 90000 80000 20
      40 1 21 1 botB2ba1bbb_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od20_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_od21_0 :
    botB2ba1bbb_odBoxOk 21 ⟨44, 45, 2, 18, 7, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od21_1 :
    botB2ba1bbb_odBoxOk 21 ⟨90, 91, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od21_2 :
    botB2ba1bbb_odBoxOk 21 ⟨91, 93, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od21_3 :
    botB2ba1bbb_odBoxOk 21 ⟨93, 95, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od21_4 :
    botB2ba1bbb_odBoxOk 21 ⟨95, 99, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od21_5 :
    botB2ba1bbb_odBoxOk 21 ⟨99, 103, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od21_6 :
    botB2ba1bbb_odBoxOk 21 ⟨103, 107, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od21_7 :
    botB2ba1bbb_odBoxOk 21 ⟨107, 115, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od21_8 :
    botB2ba1bbb_odBoxOk 21 ⟨115, 123, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od21_9 :
    botB2ba1bbb_odBoxOk 21 ⟨123, 131, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od21_10 :
    botB2ba1bbb_odBoxOk 21 ⟨131, 147, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od21_11 :
    botB2ba1bbb_odBoxOk 21 ⟨147, 160, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bbb_od21_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_pPos botB2ba1bbb_pNeg
      botB2ba1bbb_pPosCol botB2ba1bbb_pNegCol 41360 41472 89625 90000 80000 21
      40 1 22 1 botB2ba1bbb_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od21_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_od22_0 :
    botB2ba1bbb_odBoxOk 22 ⟨46, 47, 2, 17, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od22_1 :
    botB2ba1bbb_odBoxOk 22 ⟨47, 48, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od22_2 :
    botB2ba1bbb_odBoxOk 22 ⟨24, 25, 1, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od22_3 :
    botB2ba1bbb_odBoxOk 22 ⟨25, 26, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od22_4 :
    botB2ba1bbb_odBoxOk 22 ⟨26, 27, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od22_5 :
    botB2ba1bbb_odBoxOk 22 ⟨27, 29, 1, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od22_6 :
    botB2ba1bbb_odBoxOk 22 ⟨29, 31, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od22_7 :
    botB2ba1bbb_odBoxOk 22 ⟨31, 33, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od22_8 :
    botB2ba1bbb_odBoxOk 22 ⟨33, 35, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od22_9 :
    botB2ba1bbb_odBoxOk 22 ⟨35, 39, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od22_10 :
    botB2ba1bbb_odBoxOk 22 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bbb_od22_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_pPos botB2ba1bbb_pNeg
      botB2ba1bbb_pPosCol botB2ba1bbb_pNegCol 41360 41472 89625 90000 80000 22
      40 1 23 1 botB2ba1bbb_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od22_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_od23_0 :
    botB2ba1bbb_odBoxOk 23 ⟨48, 49, 2, 16, 7, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od23_1 :
    botB2ba1bbb_odBoxOk 23 ⟨49, 50, 2, 16, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od23_2 :
    botB2ba1bbb_odBoxOk 23 ⟨50, 51, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od23_3 :
    botB2ba1bbb_odBoxOk 23 ⟨51, 53, 2, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od23_4 :
    botB2ba1bbb_odBoxOk 23 ⟨53, 55, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od23_5 :
    botB2ba1bbb_odBoxOk 23 ⟨55, 57, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od23_6 :
    botB2ba1bbb_odBoxOk 23 ⟨57, 61, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od23_7 :
    botB2ba1bbb_odBoxOk 23 ⟨61, 65, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od23_8 :
    botB2ba1bbb_odBoxOk 23 ⟨65, 69, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od23_9 :
    botB2ba1bbb_odBoxOk 23 ⟨69, 77, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od23_10 :
    botB2ba1bbb_odBoxOk 23 ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bbb_od23_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_pPos botB2ba1bbb_pNeg
      botB2ba1bbb_pPosCol botB2ba1bbb_pNegCol 41360 41472 89625 90000 80000 23
      40 1 24 1 botB2ba1bbb_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od23_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_od24_0 :
    botB2ba1bbb_odBoxOk 24 ⟨50, 51, 2, 15, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od24_1 :
    botB2ba1bbb_odBoxOk 24 ⟨51, 52, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od24_2 :
    botB2ba1bbb_odBoxOk 24 ⟨26, 27, 1, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od24_3 :
    botB2ba1bbb_odBoxOk 24 ⟨27, 28, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od24_4 :
    botB2ba1bbb_odBoxOk 24 ⟨28, 29, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od24_5 :
    botB2ba1bbb_odBoxOk 24 ⟨29, 31, 1, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od24_6 :
    botB2ba1bbb_odBoxOk 24 ⟨31, 33, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od24_7 :
    botB2ba1bbb_odBoxOk 24 ⟨33, 35, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od24_8 :
    botB2ba1bbb_odBoxOk 24 ⟨35, 37, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od24_9 :
    botB2ba1bbb_odBoxOk 24 ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bbb_od24_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_pPos botB2ba1bbb_pNeg
      botB2ba1bbb_pPosCol botB2ba1bbb_pNegCol 41360 41472 89625 90000 80000 24
      40 1 25 1 botB2ba1bbb_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od24_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_od25_0 :
    botB2ba1bbb_odBoxOk 25 ⟨52, 53, 2, 14, 7, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od25_1 :
    botB2ba1bbb_odBoxOk 25 ⟨53, 54, 2, 14, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od25_2 :
    botB2ba1bbb_odBoxOk 25 ⟨54, 55, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od25_3 :
    botB2ba1bbb_odBoxOk 25 ⟨55, 57, 2, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od25_4 :
    botB2ba1bbb_odBoxOk 25 ⟨57, 59, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od25_5 :
    botB2ba1bbb_odBoxOk 25 ⟨59, 61, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od25_6 :
    botB2ba1bbb_odBoxOk 25 ⟨61, 65, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od25_7 :
    botB2ba1bbb_odBoxOk 25 ⟨65, 69, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od25_8 :
    botB2ba1bbb_odBoxOk 25 ⟨69, 73, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od25_9 :
    botB2ba1bbb_odBoxOk 25 ⟨73, 80, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bbb_od25_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_pPos botB2ba1bbb_pNeg
      botB2ba1bbb_pPosCol botB2ba1bbb_pNegCol 41360 41472 89625 90000 80000 25
      40 1 26 1 botB2ba1bbb_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od25_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_od26_0 :
    botB2ba1bbb_odBoxOk 26 ⟨54, 55, 2, 13, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od26_1 :
    botB2ba1bbb_odBoxOk 26 ⟨55, 56, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od26_2 :
    botB2ba1bbb_odBoxOk 26 ⟨28, 29, 1, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od26_3 :
    botB2ba1bbb_odBoxOk 26 ⟨29, 30, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od26_4 :
    botB2ba1bbb_odBoxOk 26 ⟨30, 31, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od26_5 :
    botB2ba1bbb_odBoxOk 26 ⟨31, 33, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od26_6 :
    botB2ba1bbb_odBoxOk 26 ⟨33, 35, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od26_7 :
    botB2ba1bbb_odBoxOk 26 ⟨35, 37, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od26_8 :
    botB2ba1bbb_odBoxOk 26 ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bbb_od26_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_pPos botB2ba1bbb_pNeg
      botB2ba1bbb_pPosCol botB2ba1bbb_pNegCol 41360 41472 89625 90000 80000 26
      40 1 27 1 botB2ba1bbb_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od26_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_od27_0 :
    botB2ba1bbb_odBoxOk 27 ⟨56, 57, 2, 12, 7, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od27_1 :
    botB2ba1bbb_odBoxOk 27 ⟨57, 58, 2, 12, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od27_2 :
    botB2ba1bbb_odBoxOk 27 ⟨58, 59, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od27_3 :
    botB2ba1bbb_odBoxOk 27 ⟨59, 61, 2, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od27_4 :
    botB2ba1bbb_odBoxOk 27 ⟨61, 63, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od27_5 :
    botB2ba1bbb_odBoxOk 27 ⟨63, 65, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od27_6 :
    botB2ba1bbb_odBoxOk 27 ⟨65, 69, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od27_7 :
    botB2ba1bbb_odBoxOk 27 ⟨69, 73, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od27_8 :
    botB2ba1bbb_odBoxOk 27 ⟨73, 80, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bbb_od27_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_pPos botB2ba1bbb_pNeg
      botB2ba1bbb_pPosCol botB2ba1bbb_pNegCol 41360 41472 89625 90000 80000 27
      40 1 28 1 botB2ba1bbb_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od27_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_od28_0 :
    botB2ba1bbb_odBoxOk 28 ⟨58, 59, 2, 11, 10, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od28_1 :
    botB2ba1bbb_odBoxOk 28 ⟨59, 60, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od28_2 :
    botB2ba1bbb_odBoxOk 28 ⟨30, 31, 1, 10, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od28_3 :
    botB2ba1bbb_odBoxOk 28 ⟨31, 32, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od28_4 :
    botB2ba1bbb_odBoxOk 28 ⟨32, 33, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od28_5 :
    botB2ba1bbb_odBoxOk 28 ⟨33, 35, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od28_6 :
    botB2ba1bbb_odBoxOk 28 ⟨35, 37, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od28_7 :
    botB2ba1bbb_odBoxOk 28 ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bbb_od28_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_pPos botB2ba1bbb_pNeg
      botB2ba1bbb_pPosCol botB2ba1bbb_pNegCol 41360 41472 89625 90000 80000 28
      40 1 29 1 botB2ba1bbb_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od28_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_od29_0 :
    botB2ba1bbb_odBoxOk 29 ⟨60, 61, 2, 10, 7, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od29_1 :
    botB2ba1bbb_odBoxOk 29 ⟨61, 62, 2, 10, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od29_2 :
    botB2ba1bbb_odBoxOk 29 ⟨62, 63, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od29_3 :
    botB2ba1bbb_odBoxOk 29 ⟨63, 65, 2, 9, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od29_4 :
    botB2ba1bbb_odBoxOk 29 ⟨65, 67, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od29_5 :
    botB2ba1bbb_odBoxOk 29 ⟨67, 71, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od29_6 :
    botB2ba1bbb_odBoxOk 29 ⟨71, 75, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od29_7 :
    botB2ba1bbb_odBoxOk 29 ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bbb_od29_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_pPos botB2ba1bbb_pNeg
      botB2ba1bbb_pPosCol botB2ba1bbb_pNegCol 41360 41472 89625 90000 80000 29
      40 1 30 1 botB2ba1bbb_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od29_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od29_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_od30_0 :
    botB2ba1bbb_odBoxOk 30 ⟨62, 63, 2, 9, 9, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od30_1 :
    botB2ba1bbb_odBoxOk 30 ⟨63, 64, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od30_2 :
    botB2ba1bbb_odBoxOk 30 ⟨32, 33, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od30_3 :
    botB2ba1bbb_odBoxOk 30 ⟨33, 34, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od30_4 :
    botB2ba1bbb_odBoxOk 30 ⟨34, 35, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od30_5 :
    botB2ba1bbb_odBoxOk 30 ⟨35, 37, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od30_6 :
    botB2ba1bbb_odBoxOk 30 ⟨74, 77, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od30_7 :
    botB2ba1bbb_odBoxOk 30 ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bbb_od30_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_pPos botB2ba1bbb_pNeg
      botB2ba1bbb_pPosCol botB2ba1bbb_pNegCol 41360 41472 89625 90000 80000 30
      40 1 31 1 botB2ba1bbb_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od30_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od30_7 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
