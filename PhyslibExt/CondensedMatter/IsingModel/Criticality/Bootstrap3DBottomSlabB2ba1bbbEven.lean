/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbbCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbbEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbbEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbbEven2

/-!
# Mixed Even Continuum (Final) for `[0.5170, 0.5184] x [1.120313, 1.125000]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..38]` for `botB2ba1bbb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2ba1bbb_ev8_0 :
    botB2ba1bbb_evBoxOk 8 ⟨36, 37, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev8_1 :
    botB2ba1bbb_evBoxOk 8 ⟨37, 39, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev8_2 :
    botB2ba1bbb_evBoxOk 8 ⟨39, 41, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev8_3 :
    botB2ba1bbb_evBoxOk 8 ⟨41, 43, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev8_4 :
    botB2ba1bbb_evBoxOk 8 ⟨43, 45, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev8_5 :
    botB2ba1bbb_evBoxOk 8 ⟨45, 47, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev8_6 :
    botB2ba1bbb_evBoxOk 8 ⟨47, 51, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev8_7 :
    botB2ba1bbb_evBoxOk 8 ⟨51, 55, 4, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev8_8 :
    botB2ba1bbb_evBoxOk 8 ⟨55, 59, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev8_9 :
    botB2ba1bbb_evBoxOk 8 ⟨59, 63, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev8_10 :
    botB2ba1bbb_evBoxOk 8 ⟨63, 67, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev8_11 :
    botB2ba1bbb_evBoxOk 8 ⟨67, 71, 4, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev8_12 :
    botB2ba1bbb_evBoxOk 8 ⟨71, 75, 4, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev8_13 :
    botB2ba1bbb_evBoxOk 8 ⟨75, 79, 4, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev8_14 :
    botB2ba1bbb_evBoxOk 8 ⟨79, 87, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev8_15 :
    botB2ba1bbb_evBoxOk 8 ⟨87, 95, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev8_16 :
    botB2ba1bbb_evBoxOk 8 ⟨95, 103, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev8_17 :
    botB2ba1bbb_evBoxOk 8 ⟨103, 111, 4, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev8_18 :
    botB2ba1bbb_evBoxOk 8 ⟨111, 119, 4, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev8_19 :
    botB2ba1bbb_evBoxOk 8 ⟨119, 127, 4, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev8_20 :
    botB2ba1bbb_evBoxOk 8 ⟨127, 135, 4, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev8_21 :
    botB2ba1bbb_evBoxOk 8 ⟨135, 151, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev8_22 :
    botB2ba1bbb_evBoxOk 8 ⟨151, 160, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev8_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_m11 botB2ba1bbb_m12 botB2ba1bbb_m22
      botB2ba1bbb_m11Col botB2ba1bbb_m12Col botB2ba1bbb_m22Col
      botB2ba1bbb_hsI botB2ba1bbb_hσI botB2ba1bbb_heI
      8 40 1 9 1 botB2ba1bbb_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev8_22 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_ev10_0 :
    botB2ba1bbb_evBoxOk 10 ⟨22, 23, 2, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev10_1 :
    botB2ba1bbb_evBoxOk 10 ⟨23, 24, 2, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev10_2 :
    botB2ba1bbb_evBoxOk 10 ⟨12, 13, 1, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev10_3 :
    botB2ba1bbb_evBoxOk 10 ⟨13, 14, 1, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev10_4 :
    botB2ba1bbb_evBoxOk 10 ⟨14, 15, 1, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev10_5 :
    botB2ba1bbb_evBoxOk 10 ⟨15, 16, 1, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev10_6 :
    botB2ba1bbb_evBoxOk 10 ⟨16, 17, 1, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev10_7 :
    botB2ba1bbb_evBoxOk 10 ⟨17, 18, 1, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev10_8 :
    botB2ba1bbb_evBoxOk 10 ⟨18, 19, 1, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev10_9 :
    botB2ba1bbb_evBoxOk 10 ⟨19, 20, 1, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev10_10 :
    botB2ba1bbb_evBoxOk 10 ⟨20, 22, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev10_11 :
    botB2ba1bbb_evBoxOk 10 ⟨22, 24, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev10_12 :
    botB2ba1bbb_evBoxOk 10 ⟨24, 26, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev10_13 :
    botB2ba1bbb_evBoxOk 10 ⟨26, 28, 1, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev10_14 :
    botB2ba1bbb_evBoxOk 10 ⟨28, 30, 1, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev10_15 :
    botB2ba1bbb_evBoxOk 10 ⟨30, 32, 1, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev10_16 :
    botB2ba1bbb_evBoxOk 10 ⟨32, 34, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev10_17 :
    botB2ba1bbb_evBoxOk 10 ⟨34, 38, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev10_18 :
    botB2ba1bbb_evBoxOk 10 ⟨38, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev10_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_m11 botB2ba1bbb_m12 botB2ba1bbb_m22
      botB2ba1bbb_m11Col botB2ba1bbb_m12Col botB2ba1bbb_m22Col
      botB2ba1bbb_hsI botB2ba1bbb_hσI botB2ba1bbb_heI
      10 40 1 11 1 botB2ba1bbb_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev10_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev10_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev10_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev10_18 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_ev12_0 :
    botB2ba1bbb_evBoxOk 12 ⟨26, 27, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev12_1 :
    botB2ba1bbb_evBoxOk 12 ⟨27, 29, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev12_2 :
    botB2ba1bbb_evBoxOk 12 ⟨29, 31, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev12_3 :
    botB2ba1bbb_evBoxOk 12 ⟨31, 33, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev12_4 :
    botB2ba1bbb_evBoxOk 12 ⟨33, 35, 2, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev12_5 :
    botB2ba1bbb_evBoxOk 12 ⟨35, 37, 2, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev12_6 :
    botB2ba1bbb_evBoxOk 12 ⟨37, 39, 2, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev12_7 :
    botB2ba1bbb_evBoxOk 12 ⟨39, 43, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev12_8 :
    botB2ba1bbb_evBoxOk 12 ⟨43, 47, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev12_9 :
    botB2ba1bbb_evBoxOk 12 ⟨47, 51, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev12_10 :
    botB2ba1bbb_evBoxOk 12 ⟨51, 55, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev12_11 :
    botB2ba1bbb_evBoxOk 12 ⟨55, 59, 2, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev12_12 :
    botB2ba1bbb_evBoxOk 12 ⟨59, 63, 2, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev12_13 :
    botB2ba1bbb_evBoxOk 12 ⟨63, 67, 2, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev12_14 :
    botB2ba1bbb_evBoxOk 12 ⟨67, 75, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev12_15 :
    botB2ba1bbb_evBoxOk 12 ⟨75, 80, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev12_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_m11 botB2ba1bbb_m12 botB2ba1bbb_m22
      botB2ba1bbb_m11Col botB2ba1bbb_m12Col botB2ba1bbb_m22Col
      botB2ba1bbb_hsI botB2ba1bbb_hσI botB2ba1bbb_heI
      12 40 1 13 1 botB2ba1bbb_ev12_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev12_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev12_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev12_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev12_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev12_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev12_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev12_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev12_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev12_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev12_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev12_15 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_ev14_0 :
    botB2ba1bbb_evBoxOk 14 ⟨15, 16, 1, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev14_1 :
    botB2ba1bbb_evBoxOk 14 ⟨16, 17, 1, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev14_2 :
    botB2ba1bbb_evBoxOk 14 ⟨17, 18, 1, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev14_3 :
    botB2ba1bbb_evBoxOk 14 ⟨18, 19, 1, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev14_4 :
    botB2ba1bbb_evBoxOk 14 ⟨19, 21, 1, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev14_5 :
    botB2ba1bbb_evBoxOk 14 ⟨21, 23, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev14_6 :
    botB2ba1bbb_evBoxOk 14 ⟨23, 25, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev14_7 :
    botB2ba1bbb_evBoxOk 14 ⟨25, 27, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev14_8 :
    botB2ba1bbb_evBoxOk 14 ⟨27, 29, 1, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev14_9 :
    botB2ba1bbb_evBoxOk 14 ⟨29, 31, 1, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev14_10 :
    botB2ba1bbb_evBoxOk 14 ⟨31, 33, 1, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev14_11 :
    botB2ba1bbb_evBoxOk 14 ⟨33, 35, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev14_12 :
    botB2ba1bbb_evBoxOk 14 ⟨35, 39, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev14_13 :
    botB2ba1bbb_evBoxOk 14 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev14_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_m11 botB2ba1bbb_m12 botB2ba1bbb_m22
      botB2ba1bbb_m11Col botB2ba1bbb_m12Col botB2ba1bbb_m22Col
      botB2ba1bbb_hsI botB2ba1bbb_hσI botB2ba1bbb_heI
      14 40 1 15 1 botB2ba1bbb_ev14_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev14_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev14_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev14_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev14_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev14_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev14_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev14_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev14_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev14_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev14_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev14_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev14_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev14_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev14_13 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_ev16_0 :
    botB2ba1bbb_evBoxOk 16 ⟨17, 18, 1, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev16_1 :
    botB2ba1bbb_evBoxOk 16 ⟨18, 19, 1, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev16_2 :
    botB2ba1bbb_evBoxOk 16 ⟨19, 21, 1, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev16_3 :
    botB2ba1bbb_evBoxOk 16 ⟨21, 23, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev16_4 :
    botB2ba1bbb_evBoxOk 16 ⟨23, 25, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev16_5 :
    botB2ba1bbb_evBoxOk 16 ⟨25, 27, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev16_6 :
    botB2ba1bbb_evBoxOk 16 ⟨27, 29, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev16_7 :
    botB2ba1bbb_evBoxOk 16 ⟨29, 31, 1, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev16_8 :
    botB2ba1bbb_evBoxOk 16 ⟨31, 33, 1, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev16_9 :
    botB2ba1bbb_evBoxOk 16 ⟨33, 35, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev16_10 :
    botB2ba1bbb_evBoxOk 16 ⟨35, 39, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev16_11 :
    botB2ba1bbb_evBoxOk 16 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev16_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_m11 botB2ba1bbb_m12 botB2ba1bbb_m22
      botB2ba1bbb_m11Col botB2ba1bbb_m12Col botB2ba1bbb_m22Col
      botB2ba1bbb_hsI botB2ba1bbb_hσI botB2ba1bbb_heI
      16 40 1 17 1 botB2ba1bbb_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev16_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev16_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev16_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev16_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev16_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev16_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev16_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev16_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev16_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev16_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev16_11 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_ev18_0 :
    botB2ba1bbb_evBoxOk 18 ⟨19, 20, 1, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev18_1 :
    botB2ba1bbb_evBoxOk 18 ⟨20, 21, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev18_2 :
    botB2ba1bbb_evBoxOk 18 ⟨21, 23, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev18_3 :
    botB2ba1bbb_evBoxOk 18 ⟨23, 25, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev18_4 :
    botB2ba1bbb_evBoxOk 18 ⟨25, 27, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev18_5 :
    botB2ba1bbb_evBoxOk 18 ⟨27, 29, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev18_6 :
    botB2ba1bbb_evBoxOk 18 ⟨29, 31, 1, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev18_7 :
    botB2ba1bbb_evBoxOk 18 ⟨31, 33, 1, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev18_8 :
    botB2ba1bbb_evBoxOk 18 ⟨33, 35, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev18_9 :
    botB2ba1bbb_evBoxOk 18 ⟨35, 39, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev18_10 :
    botB2ba1bbb_evBoxOk 18 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev18_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_m11 botB2ba1bbb_m12 botB2ba1bbb_m22
      botB2ba1bbb_m11Col botB2ba1bbb_m12Col botB2ba1bbb_m22Col
      botB2ba1bbb_hsI botB2ba1bbb_hσI botB2ba1bbb_heI
      18 40 1 19 1 botB2ba1bbb_ev18_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev18_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev18_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev18_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev18_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev18_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev18_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev18_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev18_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev18_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev18_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev18_10 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_ev20_0 :
    botB2ba1bbb_evBoxOk 20 ⟨21, 22, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev20_1 :
    botB2ba1bbb_evBoxOk 20 ⟨22, 24, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev20_2 :
    botB2ba1bbb_evBoxOk 20 ⟨24, 26, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev20_3 :
    botB2ba1bbb_evBoxOk 20 ⟨26, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev20_4 :
    botB2ba1bbb_evBoxOk 20 ⟨28, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev20_5 :
    botB2ba1bbb_evBoxOk 20 ⟨30, 32, 1, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev20_6 :
    botB2ba1bbb_evBoxOk 20 ⟨32, 34, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev20_7 :
    botB2ba1bbb_evBoxOk 20 ⟨34, 38, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev20_8 :
    botB2ba1bbb_evBoxOk 20 ⟨38, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev20_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_m11 botB2ba1bbb_m12 botB2ba1bbb_m22
      botB2ba1bbb_m11Col botB2ba1bbb_m12Col botB2ba1bbb_m22Col
      botB2ba1bbb_hsI botB2ba1bbb_hσI botB2ba1bbb_heI
      20 40 1 21 1 botB2ba1bbb_ev20_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev20_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev20_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev20_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev20_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev20_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev20_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev20_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev20_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev20_8 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_ev22_0 :
    botB2ba1bbb_evBoxOk 22 ⟨23, 24, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev22_1 :
    botB2ba1bbb_evBoxOk 22 ⟨24, 26, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev22_2 :
    botB2ba1bbb_evBoxOk 22 ⟨26, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev22_3 :
    botB2ba1bbb_evBoxOk 22 ⟨28, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev22_4 :
    botB2ba1bbb_evBoxOk 22 ⟨30, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev22_5 :
    botB2ba1bbb_evBoxOk 22 ⟨32, 34, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev22_6 :
    botB2ba1bbb_evBoxOk 22 ⟨34, 38, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev22_7 :
    botB2ba1bbb_evBoxOk 22 ⟨38, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev22_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_m11 botB2ba1bbb_m12 botB2ba1bbb_m22
      botB2ba1bbb_m11Col botB2ba1bbb_m12Col botB2ba1bbb_m22Col
      botB2ba1bbb_hsI botB2ba1bbb_hσI botB2ba1bbb_heI
      22 40 1 23 1 botB2ba1bbb_ev22_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev22_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev22_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev22_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev22_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev22_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev22_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev22_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev22_7 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_ev24_0 :
    botB2ba1bbb_evBoxOk 24 ⟨25, 26, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev24_1 :
    botB2ba1bbb_evBoxOk 24 ⟨26, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev24_2 :
    botB2ba1bbb_evBoxOk 24 ⟨28, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev24_3 :
    botB2ba1bbb_evBoxOk 24 ⟨30, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev24_4 :
    botB2ba1bbb_evBoxOk 24 ⟨32, 34, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev24_5 :
    botB2ba1bbb_evBoxOk 24 ⟨34, 38, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev24_6 :
    botB2ba1bbb_evBoxOk 24 ⟨38, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev24_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_m11 botB2ba1bbb_m12 botB2ba1bbb_m22
      botB2ba1bbb_m11Col botB2ba1bbb_m12Col botB2ba1bbb_m22Col
      botB2ba1bbb_hsI botB2ba1bbb_hσI botB2ba1bbb_heI
      24 40 1 25 1 botB2ba1bbb_ev24_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev24_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev24_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev24_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev24_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev24_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev24_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev24_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_ev26_0 :
    botB2ba1bbb_evBoxOk 26 ⟨27, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev26_1 :
    botB2ba1bbb_evBoxOk 26 ⟨28, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev26_2 :
    botB2ba1bbb_evBoxOk 26 ⟨30, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev26_3 :
    botB2ba1bbb_evBoxOk 26 ⟨32, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev26_4 :
    botB2ba1bbb_evBoxOk 26 ⟨34, 38, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev26_5 :
    botB2ba1bbb_evBoxOk 26 ⟨38, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev26_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_m11 botB2ba1bbb_m12 botB2ba1bbb_m22
      botB2ba1bbb_m11Col botB2ba1bbb_m12Col botB2ba1bbb_m22Col
      botB2ba1bbb_hsI botB2ba1bbb_hσI botB2ba1bbb_heI
      26 40 1 27 1 botB2ba1bbb_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev26_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev26_5 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_ev28_0 :
    botB2ba1bbb_evBoxOk 28 ⟨29, 31, 1, 6, 5, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev28_1 :
    botB2ba1bbb_evBoxOk 28 ⟨31, 33, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev28_2 :
    botB2ba1bbb_evBoxOk 28 ⟨33, 35, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev28_3 :
    botB2ba1bbb_evBoxOk 28 ⟨35, 39, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev28_4 :
    botB2ba1bbb_evBoxOk 28 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev28_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_m11 botB2ba1bbb_m12 botB2ba1bbb_m22
      botB2ba1bbb_m11Col botB2ba1bbb_m12Col botB2ba1bbb_m22Col
      botB2ba1bbb_hsI botB2ba1bbb_hσI botB2ba1bbb_heI
      28 40 1 29 1 botB2ba1bbb_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev28_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev28_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_ev30_0 :
    botB2ba1bbb_evBoxOk 30 ⟨31, 33, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev30_1 :
    botB2ba1bbb_evBoxOk 30 ⟨33, 35, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev30_2 :
    botB2ba1bbb_evBoxOk 30 ⟨35, 39, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev30_3 :
    botB2ba1bbb_evBoxOk 30 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev30_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_m11 botB2ba1bbb_m12 botB2ba1bbb_m22
      botB2ba1bbb_m11Col botB2ba1bbb_m12Col botB2ba1bbb_m22Col
      botB2ba1bbb_hsI botB2ba1bbb_hσI botB2ba1bbb_heI
      30 40 1 31 1 botB2ba1bbb_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev30_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev30_3 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_ev32_0 :
    botB2ba1bbb_evBoxOk 32 ⟨33, 35, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev32_1 :
    botB2ba1bbb_evBoxOk 32 ⟨35, 37, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev32_2 :
    botB2ba1bbb_evBoxOk 32 ⟨37, 40, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev32_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_m11 botB2ba1bbb_m12 botB2ba1bbb_m22
      botB2ba1bbb_m11Col botB2ba1bbb_m12Col botB2ba1bbb_m22Col
      botB2ba1bbb_hsI botB2ba1bbb_hσI botB2ba1bbb_heI
      32 40 1 33 1 botB2ba1bbb_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev32_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev32_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_ev34_0 :
    botB2ba1bbb_evBoxOk 34 ⟨35, 37, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev34_1 :
    botB2ba1bbb_evBoxOk 34 ⟨37, 39, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev34_2 :
    botB2ba1bbb_evBoxOk 34 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev34_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_m11 botB2ba1bbb_m12 botB2ba1bbb_m22
      botB2ba1bbb_m11Col botB2ba1bbb_m12Col botB2ba1bbb_m22Col
      botB2ba1bbb_hsI botB2ba1bbb_hσI botB2ba1bbb_heI
      34 40 1 35 1 botB2ba1bbb_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev34_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev34_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev34_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_ev36_0 :
    botB2ba1bbb_evBoxOk 36 ⟨37, 39, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev36_1 :
    botB2ba1bbb_evBoxOk 36 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev36_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_m11 botB2ba1bbb_m12 botB2ba1bbb_m22
      botB2ba1bbb_m11Col botB2ba1bbb_m12Col botB2ba1bbb_m22Col
      botB2ba1bbb_hsI botB2ba1bbb_hσI botB2ba1bbb_heI
      36 40 1 37 1 botB2ba1bbb_ev36_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev36_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev36_1 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_ev38_0 :
    botB2ba1bbb_evBoxOk 38 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_ev38_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_m11 botB2ba1bbb_m12 botB2ba1bbb_m22
      botB2ba1bbb_m11Col botB2ba1bbb_m12Col botB2ba1bbb_m22Col
      botB2ba1bbb_hsI botB2ba1bbb_hσI botB2ba1bbb_heI
      38 40 1 39 1 botB2ba1bbb_ev38_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_ev38_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem botB2ba1bbb_even_ok :
    checkEvenContinuumFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_m11 botB2ba1bbb_m12 botB2ba1bbb_m22
      botB2ba1bbb_m11Col botB2ba1bbb_m12Col botB2ba1bbb_m22Col
      41360 41472 89625 90000 80000
      40 1 botB2ba1bbb_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact botB2ba1bbb_ev0_ok
  | 1 => exact botB2ba1bbb_ev2_ok
  | 2 => exact botB2ba1bbb_ev4_ok
  | 3 => exact botB2ba1bbb_ev6_ok
  | 4 => exact botB2ba1bbb_ev8_ok
  | 5 => exact botB2ba1bbb_ev10_ok
  | 6 => exact botB2ba1bbb_ev12_ok
  | 7 => exact botB2ba1bbb_ev14_ok
  | 8 => exact botB2ba1bbb_ev16_ok
  | 9 => exact botB2ba1bbb_ev18_ok
  | 10 => exact botB2ba1bbb_ev20_ok
  | 11 => exact botB2ba1bbb_ev22_ok
  | 12 => exact botB2ba1bbb_ev24_ok
  | 13 => exact botB2ba1bbb_ev26_ok
  | 14 => exact botB2ba1bbb_ev28_ok
  | 15 => exact botB2ba1bbb_ev30_ok
  | 16 => exact botB2ba1bbb_ev32_ok
  | 17 => exact botB2ba1bbb_ev34_ok
  | 18 => exact botB2ba1bbb_ev36_ok
  | 19 => exact botB2ba1bbb_ev38_ok
  | _ + 20 => simp [botB2ba1bbb_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
