/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba0Core

/-!
# Mixed Even Continuum Chunk 3 for `[0.5170, 0.5184] x [1.0500, 1.0875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..26]` for `botB2ba0` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2ba0_ev8_0 :
    botB2ba0_evBoxOk 8 ⟨18, 19, 2, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev8_1 :
    botB2ba0_evBoxOk 8 ⟨19, 20, 2, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev8_2 :
    botB2ba0_evBoxOk 8 ⟨20, 21, 2, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev8_3 :
    botB2ba0_evBoxOk 8 ⟨21, 22, 2, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev8_4 :
    botB2ba0_evBoxOk 8 ⟨22, 23, 2, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev8_5 :
    botB2ba0_evBoxOk 8 ⟨23, 25, 2, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev8_6 :
    botB2ba0_evBoxOk 8 ⟨25, 27, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev8_7 :
    botB2ba0_evBoxOk 8 ⟨27, 29, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev8_8 :
    botB2ba0_evBoxOk 8 ⟨29, 31, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev8_9 :
    botB2ba0_evBoxOk 8 ⟨31, 33, 2, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev8_10 :
    botB2ba0_evBoxOk 8 ⟨33, 35, 2, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev8_11 :
    botB2ba0_evBoxOk 8 ⟨35, 37, 2, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev8_12 :
    botB2ba0_evBoxOk 8 ⟨37, 39, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev8_13 :
    botB2ba0_evBoxOk 8 ⟨39, 43, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev8_14 :
    botB2ba0_evBoxOk 8 ⟨43, 47, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev8_15 :
    botB2ba0_evBoxOk 8 ⟨47, 51, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev8_16 :
    botB2ba0_evBoxOk 8 ⟨51, 55, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev8_17 :
    botB2ba0_evBoxOk 8 ⟨55, 59, 2, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev8_18 :
    botB2ba0_evBoxOk 8 ⟨59, 63, 2, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev8_19 :
    botB2ba0_evBoxOk 8 ⟨63, 67, 2, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev8_20 :
    botB2ba0_evBoxOk 8 ⟨67, 75, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev8_21 :
    botB2ba0_evBoxOk 8 ⟨75, 80, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem botB2ba0_ev8_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba0_m11 botB2ba0_m12 botB2ba0_m22
      botB2ba0_m11Col botB2ba0_m12Col botB2ba0_m22Col
      botB2ba0_hsI botB2ba0_hσI botB2ba0_heI
      8 40 1 9 1 botB2ba0_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev8_21 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2ba0_ev10_0 :
    botB2ba0_evBoxOk 10 ⟨22, 23, 2, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev10_1 :
    botB2ba0_evBoxOk 10 ⟨23, 24, 2, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev10_2 :
    botB2ba0_evBoxOk 10 ⟨12, 13, 1, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev10_3 :
    botB2ba0_evBoxOk 10 ⟨13, 14, 1, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev10_4 :
    botB2ba0_evBoxOk 10 ⟨14, 15, 1, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev10_5 :
    botB2ba0_evBoxOk 10 ⟨15, 16, 1, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev10_6 :
    botB2ba0_evBoxOk 10 ⟨16, 17, 1, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev10_7 :
    botB2ba0_evBoxOk 10 ⟨17, 18, 1, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev10_8 :
    botB2ba0_evBoxOk 10 ⟨18, 19, 1, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev10_9 :
    botB2ba0_evBoxOk 10 ⟨19, 20, 1, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev10_10 :
    botB2ba0_evBoxOk 10 ⟨20, 22, 1, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev10_11 :
    botB2ba0_evBoxOk 10 ⟨22, 24, 1, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev10_12 :
    botB2ba0_evBoxOk 10 ⟨24, 26, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev10_13 :
    botB2ba0_evBoxOk 10 ⟨26, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev10_14 :
    botB2ba0_evBoxOk 10 ⟨28, 30, 1, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev10_15 :
    botB2ba0_evBoxOk 10 ⟨30, 32, 1, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev10_16 :
    botB2ba0_evBoxOk 10 ⟨32, 34, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev10_17 :
    botB2ba0_evBoxOk 10 ⟨34, 38, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev10_18 :
    botB2ba0_evBoxOk 10 ⟨38, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem botB2ba0_ev10_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba0_m11 botB2ba0_m12 botB2ba0_m22
      botB2ba0_m11Col botB2ba0_m12Col botB2ba0_m22Col
      botB2ba0_hsI botB2ba0_hσI botB2ba0_heI
      10 40 1 11 1 botB2ba0_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev10_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev10_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev10_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev10_18 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2ba0_ev12_0 :
    botB2ba0_evBoxOk 12 ⟨26, 27, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev12_1 :
    botB2ba0_evBoxOk 12 ⟨27, 29, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev12_2 :
    botB2ba0_evBoxOk 12 ⟨29, 31, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev12_3 :
    botB2ba0_evBoxOk 12 ⟨31, 33, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev12_4 :
    botB2ba0_evBoxOk 12 ⟨33, 35, 2, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev12_5 :
    botB2ba0_evBoxOk 12 ⟨35, 37, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev12_6 :
    botB2ba0_evBoxOk 12 ⟨37, 39, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev12_7 :
    botB2ba0_evBoxOk 12 ⟨39, 43, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev12_8 :
    botB2ba0_evBoxOk 12 ⟨43, 47, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev12_9 :
    botB2ba0_evBoxOk 12 ⟨47, 51, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev12_10 :
    botB2ba0_evBoxOk 12 ⟨51, 55, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev12_11 :
    botB2ba0_evBoxOk 12 ⟨55, 59, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev12_12 :
    botB2ba0_evBoxOk 12 ⟨59, 63, 2, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev12_13 :
    botB2ba0_evBoxOk 12 ⟨63, 67, 2, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev12_14 :
    botB2ba0_evBoxOk 12 ⟨67, 75, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev12_15 :
    botB2ba0_evBoxOk 12 ⟨75, 80, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem botB2ba0_ev12_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba0_m11 botB2ba0_m12 botB2ba0_m22
      botB2ba0_m11Col botB2ba0_m12Col botB2ba0_m22Col
      botB2ba0_hsI botB2ba0_hσI botB2ba0_heI
      12 40 1 13 1 botB2ba0_ev12_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev12_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev12_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev12_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev12_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev12_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev12_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev12_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev12_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev12_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev12_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev12_15 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2ba0_ev14_0 :
    botB2ba0_evBoxOk 14 ⟨15, 16, 1, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev14_1 :
    botB2ba0_evBoxOk 14 ⟨16, 17, 1, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev14_2 :
    botB2ba0_evBoxOk 14 ⟨17, 18, 1, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev14_3 :
    botB2ba0_evBoxOk 14 ⟨18, 19, 1, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev14_4 :
    botB2ba0_evBoxOk 14 ⟨19, 21, 1, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev14_5 :
    botB2ba0_evBoxOk 14 ⟨21, 23, 1, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev14_6 :
    botB2ba0_evBoxOk 14 ⟨23, 25, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev14_7 :
    botB2ba0_evBoxOk 14 ⟨25, 27, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev14_8 :
    botB2ba0_evBoxOk 14 ⟨27, 29, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev14_9 :
    botB2ba0_evBoxOk 14 ⟨29, 31, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev14_10 :
    botB2ba0_evBoxOk 14 ⟨31, 33, 1, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev14_11 :
    botB2ba0_evBoxOk 14 ⟨33, 35, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev14_12 :
    botB2ba0_evBoxOk 14 ⟨35, 39, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev14_13 :
    botB2ba0_evBoxOk 14 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem botB2ba0_ev14_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba0_m11 botB2ba0_m12 botB2ba0_m22
      botB2ba0_m11Col botB2ba0_m12Col botB2ba0_m22Col
      botB2ba0_hsI botB2ba0_hσI botB2ba0_heI
      14 40 1 15 1 botB2ba0_ev14_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev14_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev14_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev14_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev14_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev14_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev14_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev14_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev14_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev14_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev14_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev14_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev14_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev14_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev14_13 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2ba0_ev16_0 :
    botB2ba0_evBoxOk 16 ⟨17, 18, 1, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev16_1 :
    botB2ba0_evBoxOk 16 ⟨18, 19, 1, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev16_2 :
    botB2ba0_evBoxOk 16 ⟨19, 21, 1, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev16_3 :
    botB2ba0_evBoxOk 16 ⟨21, 23, 1, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev16_4 :
    botB2ba0_evBoxOk 16 ⟨23, 25, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev16_5 :
    botB2ba0_evBoxOk 16 ⟨25, 27, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev16_6 :
    botB2ba0_evBoxOk 16 ⟨27, 29, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev16_7 :
    botB2ba0_evBoxOk 16 ⟨29, 31, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev16_8 :
    botB2ba0_evBoxOk 16 ⟨31, 33, 1, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev16_9 :
    botB2ba0_evBoxOk 16 ⟨33, 35, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev16_10 :
    botB2ba0_evBoxOk 16 ⟨35, 39, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev16_11 :
    botB2ba0_evBoxOk 16 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem botB2ba0_ev16_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba0_m11 botB2ba0_m12 botB2ba0_m22
      botB2ba0_m11Col botB2ba0_m12Col botB2ba0_m22Col
      botB2ba0_hsI botB2ba0_hσI botB2ba0_heI
      16 40 1 17 1 botB2ba0_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev16_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev16_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev16_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev16_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev16_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev16_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev16_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev16_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev16_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev16_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev16_11 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2ba0_ev18_0 :
    botB2ba0_evBoxOk 18 ⟨19, 20, 1, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev18_1 :
    botB2ba0_evBoxOk 18 ⟨20, 21, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev18_2 :
    botB2ba0_evBoxOk 18 ⟨21, 23, 1, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev18_3 :
    botB2ba0_evBoxOk 18 ⟨23, 25, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev18_4 :
    botB2ba0_evBoxOk 18 ⟨25, 27, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev18_5 :
    botB2ba0_evBoxOk 18 ⟨27, 29, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev18_6 :
    botB2ba0_evBoxOk 18 ⟨29, 31, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev18_7 :
    botB2ba0_evBoxOk 18 ⟨31, 33, 1, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev18_8 :
    botB2ba0_evBoxOk 18 ⟨33, 35, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev18_9 :
    botB2ba0_evBoxOk 18 ⟨35, 39, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev18_10 :
    botB2ba0_evBoxOk 18 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem botB2ba0_ev18_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba0_m11 botB2ba0_m12 botB2ba0_m22
      botB2ba0_m11Col botB2ba0_m12Col botB2ba0_m22Col
      botB2ba0_hsI botB2ba0_hσI botB2ba0_heI
      18 40 1 19 1 botB2ba0_ev18_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev18_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev18_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev18_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev18_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev18_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev18_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev18_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev18_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev18_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev18_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev18_10 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2ba0_ev20_0 :
    botB2ba0_evBoxOk 20 ⟨21, 22, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev20_1 :
    botB2ba0_evBoxOk 20 ⟨22, 24, 1, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev20_2 :
    botB2ba0_evBoxOk 20 ⟨24, 26, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev20_3 :
    botB2ba0_evBoxOk 20 ⟨26, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev20_4 :
    botB2ba0_evBoxOk 20 ⟨28, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev20_5 :
    botB2ba0_evBoxOk 20 ⟨30, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev20_6 :
    botB2ba0_evBoxOk 20 ⟨32, 34, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev20_7 :
    botB2ba0_evBoxOk 20 ⟨34, 38, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev20_8 :
    botB2ba0_evBoxOk 20 ⟨38, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem botB2ba0_ev20_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba0_m11 botB2ba0_m12 botB2ba0_m22
      botB2ba0_m11Col botB2ba0_m12Col botB2ba0_m22Col
      botB2ba0_hsI botB2ba0_hσI botB2ba0_heI
      20 40 1 21 1 botB2ba0_ev20_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev20_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev20_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev20_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev20_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev20_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev20_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev20_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev20_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev20_8 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2ba0_ev22_0 :
    botB2ba0_evBoxOk 22 ⟨23, 24, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev22_1 :
    botB2ba0_evBoxOk 22 ⟨24, 26, 1, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev22_2 :
    botB2ba0_evBoxOk 22 ⟨26, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev22_3 :
    botB2ba0_evBoxOk 22 ⟨28, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev22_4 :
    botB2ba0_evBoxOk 22 ⟨30, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev22_5 :
    botB2ba0_evBoxOk 22 ⟨32, 34, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev22_6 :
    botB2ba0_evBoxOk 22 ⟨34, 38, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev22_7 :
    botB2ba0_evBoxOk 22 ⟨38, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem botB2ba0_ev22_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba0_m11 botB2ba0_m12 botB2ba0_m22
      botB2ba0_m11Col botB2ba0_m12Col botB2ba0_m22Col
      botB2ba0_hsI botB2ba0_hσI botB2ba0_heI
      22 40 1 23 1 botB2ba0_ev22_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev22_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev22_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev22_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev22_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev22_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev22_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev22_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev22_7 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2ba0_ev24_0 :
    botB2ba0_evBoxOk 24 ⟨25, 26, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev24_1 :
    botB2ba0_evBoxOk 24 ⟨26, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev24_2 :
    botB2ba0_evBoxOk 24 ⟨28, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev24_3 :
    botB2ba0_evBoxOk 24 ⟨30, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev24_4 :
    botB2ba0_evBoxOk 24 ⟨32, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev24_5 :
    botB2ba0_evBoxOk 24 ⟨34, 38, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev24_6 :
    botB2ba0_evBoxOk 24 ⟨38, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem botB2ba0_ev24_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba0_m11 botB2ba0_m12 botB2ba0_m22
      botB2ba0_m11Col botB2ba0_m12Col botB2ba0_m22Col
      botB2ba0_hsI botB2ba0_hσI botB2ba0_heI
      24 40 1 25 1 botB2ba0_ev24_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev24_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev24_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev24_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev24_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev24_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev24_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev24_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2ba0_ev26_0 :
    botB2ba0_evBoxOk 26 ⟨27, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev26_1 :
    botB2ba0_evBoxOk 26 ⟨28, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev26_2 :
    botB2ba0_evBoxOk 26 ⟨30, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev26_3 :
    botB2ba0_evBoxOk 26 ⟨32, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev26_4 :
    botB2ba0_evBoxOk 26 ⟨34, 38, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba0_ev26_5 :
    botB2ba0_evBoxOk 26 ⟨38, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem botB2ba0_ev26_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba0_m11 botB2ba0_m12 botB2ba0_m22
      botB2ba0_m11Col botB2ba0_m12Col botB2ba0_m22Col
      botB2ba0_hsI botB2ba0_hσI botB2ba0_heI
      26 40 1 27 1 botB2ba0_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev26_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba0_ev26_5 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
