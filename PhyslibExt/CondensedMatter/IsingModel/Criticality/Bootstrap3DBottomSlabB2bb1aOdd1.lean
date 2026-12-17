/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1aCore

/-!
# Mixed Odd Continuum Chunk 1 for `[0.5170, 0.5184] x [1.162500, 1.181250]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..18]` for `botB2bb1a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2bb1a_od7_0 :
    botB2bb1a_odBoxOk 7 ⟨32, 33, 4, 28, 5, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od7_1 :
    botB2bb1a_odBoxOk 7 ⟨33, 34, 4, 28, 5, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od7_2 :
    botB2bb1a_odBoxOk 7 ⟨68, 69, 8, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od7_3 :
    botB2bb1a_odBoxOk 7 ⟨69, 70, 8, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od7_4 :
    botB2bb1a_odBoxOk 7 ⟨35, 36, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od7_5 :
    botB2bb1a_odBoxOk 7 ⟨36, 37, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od7_6 :
    botB2bb1a_odBoxOk 7 ⟨37, 38, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od7_7 :
    botB2bb1a_odBoxOk 7 ⟨19, 20, 2, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od7_8 :
    botB2bb1a_odBoxOk 7 ⟨20, 21, 2, 26, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od7_9 :
    botB2bb1a_odBoxOk 7 ⟨21, 23, 2, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od7_10 :
    botB2bb1a_odBoxOk 7 ⟨23, 25, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od7_11 :
    botB2bb1a_odBoxOk 7 ⟨25, 27, 2, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od7_12 :
    botB2bb1a_odBoxOk 7 ⟨27, 31, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od7_13 :
    botB2bb1a_odBoxOk 7 ⟨31, 35, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od7_14 :
    botB2bb1a_odBoxOk 7 ⟨35, 39, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od7_15 :
    botB2bb1a_odBoxOk 7 ⟨39, 43, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od7_16 :
    botB2bb1a_odBoxOk 7 ⟨43, 47, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od7_17 :
    botB2bb1a_odBoxOk 7 ⟨47, 55, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od7_18 :
    botB2bb1a_odBoxOk 7 ⟨55, 63, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od7_19 :
    botB2bb1a_odBoxOk 7 ⟨63, 71, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od7_20 :
    botB2bb1a_odBoxOk 7 ⟨71, 72, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb1a_od7_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1a_pPos botB2bb1a_pNeg
      botB2bb1a_pPosCol botB2bb1a_pNegCol 10340 10368 23250 23625 20000 7
      36 1 8 1 botB2bb1a_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od7_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1a_od8_0 :
    botB2bb1a_odBoxOk 8 ⟨18, 19, 2, 27, 7, 4, true⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od8_1 :
    botB2bb1a_odBoxOk 8 ⟨38, 39, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od8_2 :
    botB2bb1a_odBoxOk 8 ⟨39, 41, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od8_3 :
    botB2bb1a_odBoxOk 8 ⟨41, 43, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od8_4 :
    botB2bb1a_odBoxOk 8 ⟨43, 47, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od8_5 :
    botB2bb1a_odBoxOk 8 ⟨47, 51, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od8_6 :
    botB2bb1a_odBoxOk 8 ⟨51, 55, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od8_7 :
    botB2bb1a_odBoxOk 8 ⟨55, 59, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od8_8 :
    botB2bb1a_odBoxOk 8 ⟨59, 67, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od8_9 :
    botB2bb1a_odBoxOk 8 ⟨67, 75, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od8_10 :
    botB2bb1a_odBoxOk 8 ⟨75, 83, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od8_11 :
    botB2bb1a_odBoxOk 8 ⟨83, 91, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od8_12 :
    botB2bb1a_odBoxOk 8 ⟨91, 99, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od8_13 :
    botB2bb1a_odBoxOk 8 ⟨99, 115, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od8_14 :
    botB2bb1a_odBoxOk 8 ⟨115, 131, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od8_15 :
    botB2bb1a_odBoxOk 8 ⟨131, 144, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb1a_od8_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1a_pPos botB2bb1a_pNeg
      botB2bb1a_pPosCol botB2bb1a_pNegCol 10340 10368 23250 23625 20000 8
      36 1 9 1 botB2bb1a_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od8_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1a_od9_0 :
    botB2bb1a_odBoxOk 9 ⟨40, 41, 4, 26, 5, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od9_1 :
    botB2bb1a_odBoxOk 9 ⟨41, 42, 4, 26, 5, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od9_2 :
    botB2bb1a_odBoxOk 9 ⟨42, 43, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od9_3 :
    botB2bb1a_odBoxOk 9 ⟨43, 44, 4, 26, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od9_4 :
    botB2bb1a_odBoxOk 9 ⟨44, 45, 4, 25, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od9_5 :
    botB2bb1a_odBoxOk 9 ⟨45, 47, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od9_6 :
    botB2bb1a_odBoxOk 9 ⟨47, 49, 4, 25, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od9_7 :
    botB2bb1a_odBoxOk 9 ⟨49, 53, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od9_8 :
    botB2bb1a_odBoxOk 9 ⟨53, 57, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od9_9 :
    botB2bb1a_odBoxOk 9 ⟨57, 61, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od9_10 :
    botB2bb1a_odBoxOk 9 ⟨61, 69, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od9_11 :
    botB2bb1a_odBoxOk 9 ⟨69, 77, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od9_12 :
    botB2bb1a_odBoxOk 9 ⟨77, 85, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od9_13 :
    botB2bb1a_odBoxOk 9 ⟨85, 93, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od9_14 :
    botB2bb1a_odBoxOk 9 ⟨93, 101, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od9_15 :
    botB2bb1a_odBoxOk 9 ⟨101, 117, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od9_16 :
    botB2bb1a_odBoxOk 9 ⟨117, 133, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od9_17 :
    botB2bb1a_odBoxOk 9 ⟨133, 144, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb1a_od9_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1a_pPos botB2bb1a_pNeg
      botB2bb1a_pPosCol botB2bb1a_pNegCol 10340 10368 23250 23625 20000 9
      36 1 10 1 botB2bb1a_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od9_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1a_od10_0 :
    botB2bb1a_odBoxOk 10 ⟨22, 23, 2, 25, 6, 4, true⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od10_1 :
    botB2bb1a_odBoxOk 10 ⟨46, 47, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od10_2 :
    botB2bb1a_odBoxOk 10 ⟨47, 49, 4, 25, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od10_3 :
    botB2bb1a_odBoxOk 10 ⟨49, 51, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od10_4 :
    botB2bb1a_odBoxOk 10 ⟨51, 55, 4, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od10_5 :
    botB2bb1a_odBoxOk 10 ⟨55, 59, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od10_6 :
    botB2bb1a_odBoxOk 10 ⟨59, 63, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od10_7 :
    botB2bb1a_odBoxOk 10 ⟨63, 71, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od10_8 :
    botB2bb1a_odBoxOk 10 ⟨71, 79, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od10_9 :
    botB2bb1a_odBoxOk 10 ⟨79, 87, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od10_10 :
    botB2bb1a_odBoxOk 10 ⟨87, 95, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od10_11 :
    botB2bb1a_odBoxOk 10 ⟨95, 103, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od10_12 :
    botB2bb1a_odBoxOk 10 ⟨103, 119, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od10_13 :
    botB2bb1a_odBoxOk 10 ⟨119, 135, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od10_14 :
    botB2bb1a_odBoxOk 10 ⟨135, 144, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb1a_od10_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1a_pPos botB2bb1a_pNeg
      botB2bb1a_pPosCol botB2bb1a_pNegCol 10340 10368 23250 23625 20000 10
      36 1 11 1 botB2bb1a_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od10_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1a_od11_0 :
    botB2bb1a_odBoxOk 11 ⟨24, 25, 2, 24, 8, 4, true⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od11_1 :
    botB2bb1a_odBoxOk 11 ⟨50, 51, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od11_2 :
    botB2bb1a_odBoxOk 11 ⟨51, 52, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od11_3 :
    botB2bb1a_odBoxOk 11 ⟨26, 27, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od11_4 :
    botB2bb1a_odBoxOk 11 ⟨27, 28, 2, 23, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od11_5 :
    botB2bb1a_odBoxOk 11 ⟨28, 29, 2, 22, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od11_6 :
    botB2bb1a_odBoxOk 11 ⟨29, 31, 2, 22, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od11_7 :
    botB2bb1a_odBoxOk 11 ⟨31, 33, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od11_8 :
    botB2bb1a_odBoxOk 11 ⟨33, 35, 2, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od11_9 :
    botB2bb1a_odBoxOk 11 ⟨35, 39, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od11_10 :
    botB2bb1a_odBoxOk 11 ⟨39, 43, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od11_11 :
    botB2bb1a_odBoxOk 11 ⟨43, 47, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od11_12 :
    botB2bb1a_odBoxOk 11 ⟨47, 51, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od11_13 :
    botB2bb1a_odBoxOk 11 ⟨51, 59, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od11_14 :
    botB2bb1a_odBoxOk 11 ⟨59, 67, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od11_15 :
    botB2bb1a_odBoxOk 11 ⟨67, 72, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb1a_od11_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1a_pPos botB2bb1a_pNeg
      botB2bb1a_pPosCol botB2bb1a_pNegCol 10340 10368 23250 23625 20000 11
      36 1 12 1 botB2bb1a_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od11_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1a_od12_0 :
    botB2bb1a_odBoxOk 12 ⟨26, 27, 2, 23, 6, 4, true⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od12_1 :
    botB2bb1a_odBoxOk 12 ⟨27, 28, 2, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od12_2 :
    botB2bb1a_odBoxOk 12 ⟨28, 29, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od12_3 :
    botB2bb1a_odBoxOk 12 ⟨29, 31, 2, 22, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od12_4 :
    botB2bb1a_odBoxOk 12 ⟨31, 33, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od12_5 :
    botB2bb1a_odBoxOk 12 ⟨33, 35, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od12_6 :
    botB2bb1a_odBoxOk 12 ⟨35, 39, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od12_7 :
    botB2bb1a_odBoxOk 12 ⟨39, 43, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od12_8 :
    botB2bb1a_odBoxOk 12 ⟨43, 47, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od12_9 :
    botB2bb1a_odBoxOk 12 ⟨47, 51, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od12_10 :
    botB2bb1a_odBoxOk 12 ⟨51, 55, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od12_11 :
    botB2bb1a_odBoxOk 12 ⟨55, 63, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od12_12 :
    botB2bb1a_odBoxOk 12 ⟨63, 71, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od12_13 :
    botB2bb1a_odBoxOk 12 ⟨71, 72, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb1a_od12_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1a_pPos botB2bb1a_pNeg
      botB2bb1a_pPosCol botB2bb1a_pNegCol 10340 10368 23250 23625 20000 12
      36 1 13 1 botB2bb1a_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od12_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1a_od13_0 :
    botB2bb1a_odBoxOk 13 ⟨28, 29, 2, 22, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od13_1 :
    botB2bb1a_odBoxOk 13 ⟨58, 59, 4, 22, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od13_2 :
    botB2bb1a_odBoxOk 13 ⟨59, 60, 4, 22, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od13_3 :
    botB2bb1a_odBoxOk 13 ⟨30, 31, 2, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od13_4 :
    botB2bb1a_odBoxOk 13 ⟨31, 32, 2, 21, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od13_5 :
    botB2bb1a_odBoxOk 13 ⟨16, 17, 1, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od13_6 :
    botB2bb1a_odBoxOk 13 ⟨17, 18, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od13_7 :
    botB2bb1a_odBoxOk 13 ⟨18, 19, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od13_8 :
    botB2bb1a_odBoxOk 13 ⟨19, 21, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od13_9 :
    botB2bb1a_odBoxOk 13 ⟨21, 23, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od13_10 :
    botB2bb1a_odBoxOk 13 ⟨23, 25, 1, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od13_11 :
    botB2bb1a_odBoxOk 13 ⟨25, 27, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od13_12 :
    botB2bb1a_odBoxOk 13 ⟨27, 31, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od13_13 :
    botB2bb1a_odBoxOk 13 ⟨31, 35, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od13_14 :
    botB2bb1a_odBoxOk 13 ⟨35, 36, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb1a_od13_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1a_pPos botB2bb1a_pNeg
      botB2bb1a_pPosCol botB2bb1a_pNegCol 10340 10368 23250 23625 20000 13
      36 1 14 1 botB2bb1a_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od13_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1a_od14_0 :
    botB2bb1a_odBoxOk 14 ⟨30, 31, 2, 21, 6, 4, true⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od14_1 :
    botB2bb1a_odBoxOk 14 ⟨31, 32, 2, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od14_2 :
    botB2bb1a_odBoxOk 14 ⟨32, 33, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od14_3 :
    botB2bb1a_odBoxOk 14 ⟨33, 35, 2, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od14_4 :
    botB2bb1a_odBoxOk 14 ⟨35, 37, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od14_5 :
    botB2bb1a_odBoxOk 14 ⟨37, 39, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od14_6 :
    botB2bb1a_odBoxOk 14 ⟨39, 43, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od14_7 :
    botB2bb1a_odBoxOk 14 ⟨43, 47, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od14_8 :
    botB2bb1a_odBoxOk 14 ⟨47, 51, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od14_9 :
    botB2bb1a_odBoxOk 14 ⟨51, 55, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od14_10 :
    botB2bb1a_odBoxOk 14 ⟨55, 63, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od14_11 :
    botB2bb1a_odBoxOk 14 ⟨63, 71, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od14_12 :
    botB2bb1a_odBoxOk 14 ⟨71, 72, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb1a_od14_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1a_pPos botB2bb1a_pNeg
      botB2bb1a_pPosCol botB2bb1a_pNegCol 10340 10368 23250 23625 20000 14
      36 1 15 1 botB2bb1a_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od14_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1a_od15_0 :
    botB2bb1a_odBoxOk 15 ⟨32, 33, 2, 20, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od15_1 :
    botB2bb1a_odBoxOk 15 ⟨66, 67, 4, 20, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od15_2 :
    botB2bb1a_odBoxOk 15 ⟨67, 69, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od15_3 :
    botB2bb1a_odBoxOk 15 ⟨69, 71, 4, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od15_4 :
    botB2bb1a_odBoxOk 15 ⟨71, 73, 4, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od15_5 :
    botB2bb1a_odBoxOk 15 ⟨73, 77, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od15_6 :
    botB2bb1a_odBoxOk 15 ⟨77, 81, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od15_7 :
    botB2bb1a_odBoxOk 15 ⟨81, 89, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od15_8 :
    botB2bb1a_odBoxOk 15 ⟨89, 97, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od15_9 :
    botB2bb1a_odBoxOk 15 ⟨97, 105, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od15_10 :
    botB2bb1a_odBoxOk 15 ⟨105, 113, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od15_11 :
    botB2bb1a_odBoxOk 15 ⟨113, 129, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od15_12 :
    botB2bb1a_odBoxOk 15 ⟨129, 144, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb1a_od15_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1a_pPos botB2bb1a_pNeg
      botB2bb1a_pPosCol botB2bb1a_pNegCol 10340 10368 23250 23625 20000 15
      36 1 16 1 botB2bb1a_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od15_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1a_od16_0 :
    botB2bb1a_odBoxOk 16 ⟨34, 35, 2, 19, 6, 4, true⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od16_1 :
    botB2bb1a_odBoxOk 16 ⟨35, 36, 2, 19, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od16_2 :
    botB2bb1a_odBoxOk 16 ⟨36, 37, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od16_3 :
    botB2bb1a_odBoxOk 16 ⟨37, 39, 2, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od16_4 :
    botB2bb1a_odBoxOk 16 ⟨39, 41, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od16_5 :
    botB2bb1a_odBoxOk 16 ⟨41, 43, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od16_6 :
    botB2bb1a_odBoxOk 16 ⟨43, 47, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od16_7 :
    botB2bb1a_odBoxOk 16 ⟨47, 51, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od16_8 :
    botB2bb1a_odBoxOk 16 ⟨51, 55, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od16_9 :
    botB2bb1a_odBoxOk 16 ⟨55, 59, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od16_10 :
    botB2bb1a_odBoxOk 16 ⟨59, 67, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od16_11 :
    botB2bb1a_odBoxOk 16 ⟨67, 72, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb1a_od16_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1a_pPos botB2bb1a_pNeg
      botB2bb1a_pPosCol botB2bb1a_pNegCol 10340 10368 23250 23625 20000 16
      36 1 17 1 botB2bb1a_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od16_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1a_od17_0 :
    botB2bb1a_odBoxOk 17 ⟨36, 37, 2, 18, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od17_1 :
    botB2bb1a_odBoxOk 17 ⟨74, 75, 4, 18, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od17_2 :
    botB2bb1a_odBoxOk 17 ⟨75, 77, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od17_3 :
    botB2bb1a_odBoxOk 17 ⟨77, 79, 4, 17, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od17_4 :
    botB2bb1a_odBoxOk 17 ⟨79, 83, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od17_5 :
    botB2bb1a_odBoxOk 17 ⟨83, 87, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od17_6 :
    botB2bb1a_odBoxOk 17 ⟨87, 91, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od17_7 :
    botB2bb1a_odBoxOk 17 ⟨91, 99, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od17_8 :
    botB2bb1a_odBoxOk 17 ⟨99, 107, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od17_9 :
    botB2bb1a_odBoxOk 17 ⟨107, 115, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od17_10 :
    botB2bb1a_odBoxOk 17 ⟨115, 131, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od17_11 :
    botB2bb1a_odBoxOk 17 ⟨131, 144, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb1a_od17_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1a_pPos botB2bb1a_pNeg
      botB2bb1a_pPosCol botB2bb1a_pNegCol 10340 10368 23250 23625 20000 17
      36 1 18 1 botB2bb1a_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od17_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1a_od18_0 :
    botB2bb1a_odBoxOk 18 ⟨38, 39, 2, 17, 6, 4, true⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od18_1 :
    botB2bb1a_odBoxOk 18 ⟨39, 40, 2, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od18_2 :
    botB2bb1a_odBoxOk 18 ⟨40, 41, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od18_3 :
    botB2bb1a_odBoxOk 18 ⟨41, 43, 2, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od18_4 :
    botB2bb1a_odBoxOk 18 ⟨43, 45, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od18_5 :
    botB2bb1a_odBoxOk 18 ⟨45, 47, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od18_6 :
    botB2bb1a_odBoxOk 18 ⟨47, 51, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od18_7 :
    botB2bb1a_odBoxOk 18 ⟨51, 55, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od18_8 :
    botB2bb1a_odBoxOk 18 ⟨55, 59, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od18_9 :
    botB2bb1a_odBoxOk 18 ⟨59, 63, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od18_10 :
    botB2bb1a_odBoxOk 18 ⟨63, 71, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od18_11 :
    botB2bb1a_odBoxOk 18 ⟨71, 72, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb1a_od18_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1a_pPos botB2bb1a_pNeg
      botB2bb1a_pPosCol botB2bb1a_pNegCol 10340 10368 23250 23625 20000 18
      36 1 19 1 botB2bb1a_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od18_11 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
