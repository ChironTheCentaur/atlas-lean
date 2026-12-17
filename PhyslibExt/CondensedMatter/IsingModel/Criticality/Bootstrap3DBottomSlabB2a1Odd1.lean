/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2a1Core

/-!
# Mixed Odd Continuum Chunk 1 for `[0.5170, 0.5184] x [0.9500, 1.0000]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..19]` for `botB2a1` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2a1_od8_0 :
    botB2a1_odBoxOk 8 ⟨18, 19, 2, 29, 5, 4, true⟩ = true := by
  decide +kernel
private theorem botB2a1_od8_1 :
    botB2a1_odBoxOk 8 ⟨19, 20, 2, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od8_2 :
    botB2a1_odBoxOk 8 ⟨20, 21, 2, 28, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od8_3 :
    botB2a1_odBoxOk 8 ⟨21, 23, 2, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od8_4 :
    botB2a1_odBoxOk 8 ⟨23, 25, 2, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od8_5 :
    botB2a1_odBoxOk 8 ⟨25, 27, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od8_6 :
    botB2a1_odBoxOk 8 ⟨27, 29, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od8_7 :
    botB2a1_odBoxOk 8 ⟨29, 31, 2, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od8_8 :
    botB2a1_odBoxOk 8 ⟨31, 35, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od8_9 :
    botB2a1_odBoxOk 8 ⟨35, 39, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od8_10 :
    botB2a1_odBoxOk 8 ⟨39, 43, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od8_11 :
    botB2a1_odBoxOk 8 ⟨43, 47, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od8_12 :
    botB2a1_odBoxOk 8 ⟨47, 51, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od8_13 :
    botB2a1_odBoxOk 8 ⟨51, 59, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od8_14 :
    botB2a1_odBoxOk 8 ⟨59, 67, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od8_15 :
    botB2a1_odBoxOk 8 ⟨67, 75, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od8_16 :
    botB2a1_odBoxOk 8 ⟨75, 76, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2a1_od8_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a1_pPos botB2a1_pNeg
      botB2a1_pPosCol botB2a1_pNegCol 2585 2592 4750 5000 5000 8
      38 1 9 1 botB2a1_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od8_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a1_od9_0 :
    botB2a1_odBoxOk 9 ⟨20, 21, 2, 28, 6, 4, true⟩ = true := by
  decide +kernel
private theorem botB2a1_od9_1 :
    botB2a1_odBoxOk 9 ⟨42, 43, 4, 28, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od9_2 :
    botB2a1_odBoxOk 9 ⟨43, 45, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od9_3 :
    botB2a1_odBoxOk 9 ⟨45, 47, 4, 27, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od9_4 :
    botB2a1_odBoxOk 9 ⟨47, 51, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od9_5 :
    botB2a1_odBoxOk 9 ⟨51, 55, 4, 26, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od9_6 :
    botB2a1_odBoxOk 9 ⟨55, 59, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od9_7 :
    botB2a1_odBoxOk 9 ⟨59, 63, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od9_8 :
    botB2a1_odBoxOk 9 ⟨63, 71, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od9_9 :
    botB2a1_odBoxOk 9 ⟨71, 79, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od9_10 :
    botB2a1_odBoxOk 9 ⟨79, 87, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od9_11 :
    botB2a1_odBoxOk 9 ⟨87, 95, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od9_12 :
    botB2a1_odBoxOk 9 ⟨95, 103, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od9_13 :
    botB2a1_odBoxOk 9 ⟨103, 119, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od9_14 :
    botB2a1_odBoxOk 9 ⟨119, 135, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od9_15 :
    botB2a1_odBoxOk 9 ⟨135, 151, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od9_16 :
    botB2a1_odBoxOk 9 ⟨151, 152, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2a1_od9_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a1_pPos botB2a1_pNeg
      botB2a1_pPosCol botB2a1_pNegCol 2585 2592 4750 5000 5000 9
      38 1 10 1 botB2a1_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od9_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a1_od10_0 :
    botB2a1_odBoxOk 10 ⟨22, 23, 2, 27, 5, 4, true⟩ = true := by
  decide +kernel
private theorem botB2a1_od10_1 :
    botB2a1_odBoxOk 10 ⟨23, 24, 2, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od10_2 :
    botB2a1_odBoxOk 10 ⟨24, 25, 2, 26, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od10_3 :
    botB2a1_odBoxOk 10 ⟨25, 27, 2, 26, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od10_4 :
    botB2a1_odBoxOk 10 ⟨27, 29, 2, 25, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od10_5 :
    botB2a1_odBoxOk 10 ⟨29, 31, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od10_6 :
    botB2a1_odBoxOk 10 ⟨31, 33, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od10_7 :
    botB2a1_odBoxOk 10 ⟨33, 37, 2, 22, 9, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od10_8 :
    botB2a1_odBoxOk 10 ⟨37, 41, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od10_9 :
    botB2a1_odBoxOk 10 ⟨41, 45, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od10_10 :
    botB2a1_odBoxOk 10 ⟨45, 49, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od10_11 :
    botB2a1_odBoxOk 10 ⟨49, 53, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od10_12 :
    botB2a1_odBoxOk 10 ⟨53, 61, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od10_13 :
    botB2a1_odBoxOk 10 ⟨61, 69, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od10_14 :
    botB2a1_odBoxOk 10 ⟨69, 76, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2a1_od10_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a1_pPos botB2a1_pNeg
      botB2a1_pPosCol botB2a1_pNegCol 2585 2592 4750 5000 5000 10
      38 1 11 1 botB2a1_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od10_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a1_od11_0 :
    botB2a1_odBoxOk 11 ⟨24, 25, 2, 26, 5, 4, true⟩ = true := by
  decide +kernel
private theorem botB2a1_od11_1 :
    botB2a1_odBoxOk 11 ⟨25, 26, 2, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od11_2 :
    botB2a1_odBoxOk 11 ⟨26, 27, 2, 25, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od11_3 :
    botB2a1_odBoxOk 11 ⟨27, 29, 2, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od11_4 :
    botB2a1_odBoxOk 11 ⟨29, 31, 2, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od11_5 :
    botB2a1_odBoxOk 11 ⟨31, 33, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od11_6 :
    botB2a1_odBoxOk 11 ⟨33, 35, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od11_7 :
    botB2a1_odBoxOk 11 ⟨35, 39, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od11_8 :
    botB2a1_odBoxOk 11 ⟨39, 43, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od11_9 :
    botB2a1_odBoxOk 11 ⟨43, 47, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od11_10 :
    botB2a1_odBoxOk 11 ⟨47, 51, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od11_11 :
    botB2a1_odBoxOk 11 ⟨51, 59, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od11_12 :
    botB2a1_odBoxOk 11 ⟨59, 67, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od11_13 :
    botB2a1_odBoxOk 11 ⟨67, 75, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od11_14 :
    botB2a1_odBoxOk 11 ⟨75, 76, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2a1_od11_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a1_pPos botB2a1_pNeg
      botB2a1_pPosCol botB2a1_pNegCol 2585 2592 4750 5000 5000 11
      38 1 12 1 botB2a1_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od11_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a1_od12_0 :
    botB2a1_odBoxOk 12 ⟨26, 27, 2, 25, 5, 4, true⟩ = true := by
  decide +kernel
private theorem botB2a1_od12_1 :
    botB2a1_odBoxOk 12 ⟨27, 28, 2, 25, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od12_2 :
    botB2a1_odBoxOk 12 ⟨14, 15, 1, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od12_3 :
    botB2a1_odBoxOk 12 ⟨15, 16, 1, 23, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od12_4 :
    botB2a1_odBoxOk 12 ⟨16, 17, 1, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od12_5 :
    botB2a1_odBoxOk 12 ⟨17, 18, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od12_6 :
    botB2a1_odBoxOk 12 ⟨18, 20, 1, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od12_7 :
    botB2a1_odBoxOk 12 ⟨20, 22, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od12_8 :
    botB2a1_odBoxOk 12 ⟨22, 24, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od12_9 :
    botB2a1_odBoxOk 12 ⟨24, 26, 1, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od12_10 :
    botB2a1_odBoxOk 12 ⟨26, 28, 1, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od12_11 :
    botB2a1_odBoxOk 12 ⟨28, 32, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od12_12 :
    botB2a1_odBoxOk 12 ⟨32, 36, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od12_13 :
    botB2a1_odBoxOk 12 ⟨36, 38, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB2a1_od12_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a1_pPos botB2a1_pNeg
      botB2a1_pPosCol botB2a1_pNegCol 2585 2592 4750 5000 5000 12
      38 1 13 1 botB2a1_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od12_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a1_od13_0 :
    botB2a1_odBoxOk 13 ⟨28, 29, 2, 24, 5, 4, true⟩ = true := by
  decide +kernel
private theorem botB2a1_od13_1 :
    botB2a1_odBoxOk 13 ⟨29, 30, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od13_2 :
    botB2a1_odBoxOk 13 ⟨30, 31, 2, 23, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od13_3 :
    botB2a1_odBoxOk 13 ⟨31, 33, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od13_4 :
    botB2a1_odBoxOk 13 ⟨33, 35, 2, 22, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od13_5 :
    botB2a1_odBoxOk 13 ⟨35, 37, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od13_6 :
    botB2a1_odBoxOk 13 ⟨37, 41, 2, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od13_7 :
    botB2a1_odBoxOk 13 ⟨41, 45, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od13_8 :
    botB2a1_odBoxOk 13 ⟨45, 49, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od13_9 :
    botB2a1_odBoxOk 13 ⟨49, 53, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od13_10 :
    botB2a1_odBoxOk 13 ⟨53, 61, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od13_11 :
    botB2a1_odBoxOk 13 ⟨61, 69, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od13_12 :
    botB2a1_odBoxOk 13 ⟨69, 76, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem botB2a1_od13_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a1_pPos botB2a1_pNeg
      botB2a1_pPosCol botB2a1_pNegCol 2585 2592 4750 5000 5000 13
      38 1 14 1 botB2a1_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od13_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a1_od14_0 :
    botB2a1_odBoxOk 14 ⟨30, 31, 2, 23, 5, 4, true⟩ = true := by
  decide +kernel
private theorem botB2a1_od14_1 :
    botB2a1_odBoxOk 14 ⟨31, 32, 2, 23, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od14_2 :
    botB2a1_odBoxOk 14 ⟨16, 17, 1, 22, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od14_3 :
    botB2a1_odBoxOk 14 ⟨17, 18, 1, 21, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od14_4 :
    botB2a1_odBoxOk 14 ⟨18, 19, 1, 20, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od14_5 :
    botB2a1_odBoxOk 14 ⟨19, 20, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od14_6 :
    botB2a1_odBoxOk 14 ⟨20, 22, 1, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od14_7 :
    botB2a1_odBoxOk 14 ⟨22, 24, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od14_8 :
    botB2a1_odBoxOk 14 ⟨24, 26, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od14_9 :
    botB2a1_odBoxOk 14 ⟨26, 28, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od14_10 :
    botB2a1_odBoxOk 14 ⟨28, 30, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od14_11 :
    botB2a1_odBoxOk 14 ⟨30, 34, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od14_12 :
    botB2a1_odBoxOk 14 ⟨34, 38, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem botB2a1_od14_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a1_pPos botB2a1_pNeg
      botB2a1_pPosCol botB2a1_pNegCol 2585 2592 4750 5000 5000 14
      38 1 15 1 botB2a1_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od14_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a1_od15_0 :
    botB2a1_odBoxOk 15 ⟨32, 33, 2, 22, 5, 4, true⟩ = true := by
  decide +kernel
private theorem botB2a1_od15_1 :
    botB2a1_odBoxOk 15 ⟨33, 34, 2, 22, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od15_2 :
    botB2a1_odBoxOk 15 ⟨34, 35, 2, 21, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od15_3 :
    botB2a1_odBoxOk 15 ⟨35, 37, 2, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od15_4 :
    botB2a1_odBoxOk 15 ⟨37, 39, 2, 20, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od15_5 :
    botB2a1_odBoxOk 15 ⟨39, 41, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od15_6 :
    botB2a1_odBoxOk 15 ⟨41, 45, 2, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od15_7 :
    botB2a1_odBoxOk 15 ⟨45, 49, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od15_8 :
    botB2a1_odBoxOk 15 ⟨49, 53, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od15_9 :
    botB2a1_odBoxOk 15 ⟨53, 57, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od15_10 :
    botB2a1_odBoxOk 15 ⟨57, 65, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od15_11 :
    botB2a1_odBoxOk 15 ⟨65, 73, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od15_12 :
    botB2a1_odBoxOk 15 ⟨73, 76, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB2a1_od15_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a1_pPos botB2a1_pNeg
      botB2a1_pPosCol botB2a1_pNegCol 2585 2592 4750 5000 5000 15
      38 1 16 1 botB2a1_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od15_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a1_od16_0 :
    botB2a1_odBoxOk 16 ⟨34, 35, 2, 21, 5, 4, true⟩ = true := by
  decide +kernel
private theorem botB2a1_od16_1 :
    botB2a1_odBoxOk 16 ⟨35, 36, 2, 21, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od16_2 :
    botB2a1_odBoxOk 16 ⟨18, 19, 1, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od16_3 :
    botB2a1_odBoxOk 16 ⟨19, 20, 1, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od16_4 :
    botB2a1_odBoxOk 16 ⟨20, 21, 1, 18, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od16_5 :
    botB2a1_odBoxOk 16 ⟨21, 23, 1, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od16_6 :
    botB2a1_odBoxOk 16 ⟨23, 25, 1, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od16_7 :
    botB2a1_odBoxOk 16 ⟨25, 27, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od16_8 :
    botB2a1_odBoxOk 16 ⟨27, 29, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od16_9 :
    botB2a1_odBoxOk 16 ⟨29, 31, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od16_10 :
    botB2a1_odBoxOk 16 ⟨31, 35, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od16_11 :
    botB2a1_odBoxOk 16 ⟨35, 38, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2a1_od16_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a1_pPos botB2a1_pNeg
      botB2a1_pPosCol botB2a1_pNegCol 2585 2592 4750 5000 5000 16
      38 1 17 1 botB2a1_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od16_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a1_od17_0 :
    botB2a1_odBoxOk 17 ⟨36, 37, 2, 20, 5, 4, true⟩ = true := by
  decide +kernel
private theorem botB2a1_od17_1 :
    botB2a1_odBoxOk 17 ⟨37, 38, 2, 20, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od17_2 :
    botB2a1_odBoxOk 17 ⟨38, 39, 2, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od17_3 :
    botB2a1_odBoxOk 17 ⟨39, 41, 2, 19, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od17_4 :
    botB2a1_odBoxOk 17 ⟨41, 43, 2, 18, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od17_5 :
    botB2a1_odBoxOk 17 ⟨43, 45, 2, 17, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od17_6 :
    botB2a1_odBoxOk 17 ⟨45, 49, 2, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od17_7 :
    botB2a1_odBoxOk 17 ⟨49, 53, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od17_8 :
    botB2a1_odBoxOk 17 ⟨53, 57, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od17_9 :
    botB2a1_odBoxOk 17 ⟨57, 61, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od17_10 :
    botB2a1_odBoxOk 17 ⟨61, 69, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od17_11 :
    botB2a1_odBoxOk 17 ⟨69, 76, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem botB2a1_od17_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a1_pPos botB2a1_pNeg
      botB2a1_pPosCol botB2a1_pNegCol 2585 2592 4750 5000 5000 17
      38 1 18 1 botB2a1_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od17_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a1_od18_0 :
    botB2a1_odBoxOk 18 ⟨38, 39, 2, 19, 5, 4, true⟩ = true := by
  decide +kernel
private theorem botB2a1_od18_1 :
    botB2a1_odBoxOk 18 ⟨39, 40, 2, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od18_2 :
    botB2a1_odBoxOk 18 ⟨20, 21, 1, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od18_3 :
    botB2a1_odBoxOk 18 ⟨21, 22, 1, 17, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od18_4 :
    botB2a1_odBoxOk 18 ⟨22, 23, 1, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od18_5 :
    botB2a1_odBoxOk 18 ⟨23, 25, 1, 15, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od18_6 :
    botB2a1_odBoxOk 18 ⟨25, 27, 1, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od18_7 :
    botB2a1_odBoxOk 18 ⟨27, 29, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od18_8 :
    botB2a1_odBoxOk 18 ⟨29, 31, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od18_9 :
    botB2a1_odBoxOk 18 ⟨31, 35, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od18_10 :
    botB2a1_odBoxOk 18 ⟨35, 38, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2a1_od18_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a1_pPos botB2a1_pNeg
      botB2a1_pPosCol botB2a1_pNegCol 2585 2592 4750 5000 5000 18
      38 1 19 1 botB2a1_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od18_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a1_od19_0 :
    botB2a1_odBoxOk 19 ⟨40, 41, 2, 18, 9, 1, true⟩ = true := by
  decide +kernel
private theorem botB2a1_od19_1 :
    botB2a1_odBoxOk 19 ⟨41, 42, 2, 18, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od19_2 :
    botB2a1_odBoxOk 19 ⟨21, 22, 1, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od19_3 :
    botB2a1_odBoxOk 19 ⟨22, 23, 1, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od19_4 :
    botB2a1_odBoxOk 19 ⟨23, 24, 1, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od19_5 :
    botB2a1_odBoxOk 19 ⟨24, 26, 1, 14, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od19_6 :
    botB2a1_odBoxOk 19 ⟨26, 28, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od19_7 :
    botB2a1_odBoxOk 19 ⟨28, 30, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od19_8 :
    botB2a1_odBoxOk 19 ⟨30, 32, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od19_9 :
    botB2a1_odBoxOk 19 ⟨32, 36, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od19_10 :
    botB2a1_odBoxOk 19 ⟨36, 38, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB2a1_od19_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a1_pPos botB2a1_pNeg
      botB2a1_pPosCol botB2a1_pNegCol 2585 2592 4750 5000 5000 19
      38 1 20 1 botB2a1_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od19_10 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
