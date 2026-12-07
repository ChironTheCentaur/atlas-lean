/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb0Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb0Even0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb0Even1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb0Even2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb0Even3

/-!
# Mixed Even Continuum (Final) for `[0.5170, 0.5184] x [1.125000, 1.162500]` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..34]` for `botB2bb0` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2bb0_ev12_0 :
    botB2bb0_evBoxOk 12 ⟨26, 27, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev12_1 :
    botB2bb0_evBoxOk 12 ⟨27, 29, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev12_2 :
    botB2bb0_evBoxOk 12 ⟨29, 31, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev12_3 :
    botB2bb0_evBoxOk 12 ⟨31, 33, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev12_4 :
    botB2bb0_evBoxOk 12 ⟨33, 35, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev12_5 :
    botB2bb0_evBoxOk 12 ⟨35, 37, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev12_6 :
    botB2bb0_evBoxOk 12 ⟨37, 39, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev12_7 :
    botB2bb0_evBoxOk 12 ⟨39, 41, 2, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev12_8 :
    botB2bb0_evBoxOk 12 ⟨41, 43, 2, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev12_9 :
    botB2bb0_evBoxOk 12 ⟨43, 45, 2, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev12_10 :
    botB2bb0_evBoxOk 12 ⟨45, 47, 2, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev12_11 :
    botB2bb0_evBoxOk 12 ⟨47, 51, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev12_12 :
    botB2bb0_evBoxOk 12 ⟨51, 55, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev12_13 :
    botB2bb0_evBoxOk 12 ⟨55, 59, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev12_14 :
    botB2bb0_evBoxOk 12 ⟨59, 63, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev12_15 :
    botB2bb0_evBoxOk 12 ⟨63, 67, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev12_16 :
    botB2bb0_evBoxOk 12 ⟨67, 72, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev12_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb0_m11 botB2bb0_m12 botB2bb0_m22
      botB2bb0_m11Col botB2bb0_m12Col botB2bb0_m22Col
      botB2bb0_hsI botB2bb0_hσI botB2bb0_heI
      12 36 1 13 1 botB2bb0_ev12_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev12_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev12_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev12_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev12_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev12_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev12_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev12_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev12_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev12_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev12_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev12_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev12_16 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2bb0_ev14_0 :
    botB2bb0_evBoxOk 14 ⟨15, 16, 1, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev14_1 :
    botB2bb0_evBoxOk 14 ⟨16, 17, 1, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev14_2 :
    botB2bb0_evBoxOk 14 ⟨17, 18, 1, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev14_3 :
    botB2bb0_evBoxOk 14 ⟨18, 19, 1, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev14_4 :
    botB2bb0_evBoxOk 14 ⟨19, 20, 1, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev14_5 :
    botB2bb0_evBoxOk 14 ⟨20, 21, 1, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev14_6 :
    botB2bb0_evBoxOk 14 ⟨21, 22, 1, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev14_7 :
    botB2bb0_evBoxOk 14 ⟨22, 24, 1, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev14_8 :
    botB2bb0_evBoxOk 14 ⟨24, 26, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev14_9 :
    botB2bb0_evBoxOk 14 ⟨26, 28, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev14_10 :
    botB2bb0_evBoxOk 14 ⟨28, 30, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev14_11 :
    botB2bb0_evBoxOk 14 ⟨30, 32, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev14_12 :
    botB2bb0_evBoxOk 14 ⟨32, 34, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev14_13 :
    botB2bb0_evBoxOk 14 ⟨34, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev14_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb0_m11 botB2bb0_m12 botB2bb0_m22
      botB2bb0_m11Col botB2bb0_m12Col botB2bb0_m22Col
      botB2bb0_hsI botB2bb0_hσI botB2bb0_heI
      14 36 1 15 1 botB2bb0_ev14_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev14_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev14_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev14_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev14_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev14_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev14_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev14_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev14_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev14_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev14_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev14_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev14_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev14_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev14_13 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2bb0_ev16_0 :
    botB2bb0_evBoxOk 16 ⟨17, 18, 1, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev16_1 :
    botB2bb0_evBoxOk 16 ⟨18, 19, 1, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev16_2 :
    botB2bb0_evBoxOk 16 ⟨19, 20, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev16_3 :
    botB2bb0_evBoxOk 16 ⟨20, 22, 1, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev16_4 :
    botB2bb0_evBoxOk 16 ⟨22, 24, 1, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev16_5 :
    botB2bb0_evBoxOk 16 ⟨24, 26, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev16_6 :
    botB2bb0_evBoxOk 16 ⟨26, 28, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev16_7 :
    botB2bb0_evBoxOk 16 ⟨28, 30, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev16_8 :
    botB2bb0_evBoxOk 16 ⟨30, 32, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev16_9 :
    botB2bb0_evBoxOk 16 ⟨32, 34, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev16_10 :
    botB2bb0_evBoxOk 16 ⟨34, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev16_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb0_m11 botB2bb0_m12 botB2bb0_m22
      botB2bb0_m11Col botB2bb0_m12Col botB2bb0_m22Col
      botB2bb0_hsI botB2bb0_hσI botB2bb0_heI
      16 36 1 17 1 botB2bb0_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev16_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev16_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev16_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev16_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev16_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev16_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev16_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev16_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev16_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev16_10 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2bb0_ev18_0 :
    botB2bb0_evBoxOk 18 ⟨19, 20, 1, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev18_1 :
    botB2bb0_evBoxOk 18 ⟨20, 21, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev18_2 :
    botB2bb0_evBoxOk 18 ⟨21, 23, 1, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev18_3 :
    botB2bb0_evBoxOk 18 ⟨23, 25, 1, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev18_4 :
    botB2bb0_evBoxOk 18 ⟨25, 27, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev18_5 :
    botB2bb0_evBoxOk 18 ⟨27, 29, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev18_6 :
    botB2bb0_evBoxOk 18 ⟨29, 31, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev18_7 :
    botB2bb0_evBoxOk 18 ⟨31, 33, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev18_8 :
    botB2bb0_evBoxOk 18 ⟨33, 36, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev18_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb0_m11 botB2bb0_m12 botB2bb0_m22
      botB2bb0_m11Col botB2bb0_m12Col botB2bb0_m22Col
      botB2bb0_hsI botB2bb0_hσI botB2bb0_heI
      18 36 1 19 1 botB2bb0_ev18_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev18_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev18_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev18_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev18_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev18_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev18_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev18_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev18_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev18_8 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2bb0_ev20_0 :
    botB2bb0_evBoxOk 20 ⟨21, 22, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev20_1 :
    botB2bb0_evBoxOk 20 ⟨22, 24, 1, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev20_2 :
    botB2bb0_evBoxOk 20 ⟨24, 26, 1, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev20_3 :
    botB2bb0_evBoxOk 20 ⟨26, 28, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev20_4 :
    botB2bb0_evBoxOk 20 ⟨28, 30, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev20_5 :
    botB2bb0_evBoxOk 20 ⟨30, 32, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev20_6 :
    botB2bb0_evBoxOk 20 ⟨32, 34, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev20_7 :
    botB2bb0_evBoxOk 20 ⟨34, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev20_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb0_m11 botB2bb0_m12 botB2bb0_m22
      botB2bb0_m11Col botB2bb0_m12Col botB2bb0_m22Col
      botB2bb0_hsI botB2bb0_hσI botB2bb0_heI
      20 36 1 21 1 botB2bb0_ev20_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev20_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev20_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev20_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev20_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev20_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev20_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev20_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev20_7 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2bb0_ev22_0 :
    botB2bb0_evBoxOk 22 ⟨23, 24, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev22_1 :
    botB2bb0_evBoxOk 22 ⟨24, 26, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev22_2 :
    botB2bb0_evBoxOk 22 ⟨26, 28, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev22_3 :
    botB2bb0_evBoxOk 22 ⟨28, 30, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev22_4 :
    botB2bb0_evBoxOk 22 ⟨30, 32, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev22_5 :
    botB2bb0_evBoxOk 22 ⟨32, 34, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev22_6 :
    botB2bb0_evBoxOk 22 ⟨34, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev22_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb0_m11 botB2bb0_m12 botB2bb0_m22
      botB2bb0_m11Col botB2bb0_m12Col botB2bb0_m22Col
      botB2bb0_hsI botB2bb0_hσI botB2bb0_heI
      22 36 1 23 1 botB2bb0_ev22_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev22_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev22_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev22_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev22_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev22_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev22_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev22_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2bb0_ev24_0 :
    botB2bb0_evBoxOk 24 ⟨25, 26, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev24_1 :
    botB2bb0_evBoxOk 24 ⟨26, 28, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev24_2 :
    botB2bb0_evBoxOk 24 ⟨28, 30, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev24_3 :
    botB2bb0_evBoxOk 24 ⟨30, 32, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev24_4 :
    botB2bb0_evBoxOk 24 ⟨32, 34, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev24_5 :
    botB2bb0_evBoxOk 24 ⟨34, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev24_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb0_m11 botB2bb0_m12 botB2bb0_m22
      botB2bb0_m11Col botB2bb0_m12Col botB2bb0_m22Col
      botB2bb0_hsI botB2bb0_hσI botB2bb0_heI
      24 36 1 25 1 botB2bb0_ev24_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev24_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev24_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev24_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev24_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev24_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev24_5 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2bb0_ev26_0 :
    botB2bb0_evBoxOk 26 ⟨27, 28, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev26_1 :
    botB2bb0_evBoxOk 26 ⟨28, 30, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev26_2 :
    botB2bb0_evBoxOk 26 ⟨30, 32, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev26_3 :
    botB2bb0_evBoxOk 26 ⟨32, 34, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev26_4 :
    botB2bb0_evBoxOk 26 ⟨34, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev26_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb0_m11 botB2bb0_m12 botB2bb0_m22
      botB2bb0_m11Col botB2bb0_m12Col botB2bb0_m22Col
      botB2bb0_hsI botB2bb0_hσI botB2bb0_heI
      26 36 1 27 1 botB2bb0_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev26_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2bb0_ev28_0 :
    botB2bb0_evBoxOk 28 ⟨29, 30, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev28_1 :
    botB2bb0_evBoxOk 28 ⟨30, 32, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev28_2 :
    botB2bb0_evBoxOk 28 ⟨32, 34, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev28_3 :
    botB2bb0_evBoxOk 28 ⟨34, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev28_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb0_m11 botB2bb0_m12 botB2bb0_m22
      botB2bb0_m11Col botB2bb0_m12Col botB2bb0_m22Col
      botB2bb0_hsI botB2bb0_hσI botB2bb0_heI
      28 36 1 29 1 botB2bb0_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev28_3 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2bb0_ev30_0 :
    botB2bb0_evBoxOk 30 ⟨31, 33, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev30_1 :
    botB2bb0_evBoxOk 30 ⟨33, 35, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev30_2 :
    botB2bb0_evBoxOk 30 ⟨35, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev30_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb0_m11 botB2bb0_m12 botB2bb0_m22
      botB2bb0_m11Col botB2bb0_m12Col botB2bb0_m22Col
      botB2bb0_hsI botB2bb0_hσI botB2bb0_heI
      30 36 1 31 1 botB2bb0_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev30_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2bb0_ev32_0 :
    botB2bb0_evBoxOk 32 ⟨33, 35, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev32_1 :
    botB2bb0_evBoxOk 32 ⟨35, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev32_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb0_m11 botB2bb0_m12 botB2bb0_m22
      botB2bb0_m11Col botB2bb0_m12Col botB2bb0_m22Col
      botB2bb0_hsI botB2bb0_hσI botB2bb0_heI
      32 36 1 33 1 botB2bb0_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev32_1 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB2bb0_ev34_0 :
    botB2bb0_evBoxOk 34 ⟨35, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev34_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb0_m11 botB2bb0_m12 botB2bb0_m22
      botB2bb0_m11Col botB2bb0_m12Col botB2bb0_m22Col
      botB2bb0_hsI botB2bb0_hσI botB2bb0_heI
      34 36 1 35 1 botB2bb0_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev34_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem botB2bb0_even_ok :
    checkEvenContinuumFast s20_scale 7 s20_sqrt2I
      botB2bb0_m11 botB2bb0_m12 botB2bb0_m22
      botB2bb0_m11Col botB2bb0_m12Col botB2bb0_m22Col
      5170 5184 11250 11625 10000
      36 1 botB2bb0_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact botB2bb0_ev0_ok
  | 1 => exact botB2bb0_ev2_ok
  | 2 => exact botB2bb0_ev4_ok
  | 3 => exact botB2bb0_ev6_ok
  | 4 => exact botB2bb0_ev8_ok
  | 5 => exact botB2bb0_ev10_ok
  | 6 => exact botB2bb0_ev12_ok
  | 7 => exact botB2bb0_ev14_ok
  | 8 => exact botB2bb0_ev16_ok
  | 9 => exact botB2bb0_ev18_ok
  | 10 => exact botB2bb0_ev20_ok
  | 11 => exact botB2bb0_ev22_ok
  | 12 => exact botB2bb0_ev24_ok
  | 13 => exact botB2bb0_ev26_ok
  | 14 => exact botB2bb0_ev28_ok
  | 15 => exact botB2bb0_ev30_ok
  | 16 => exact botB2bb0_ev32_ok
  | 17 => exact botB2bb0_ev34_ok
  | _ + 18 => simp [botB2bb0_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
