/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi01baCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi01baEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi01baEven1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi01baEven2

/-!
# Mixed Even Continuum (Final) for `[0.5000, 0.5030] x [0.9750, 0.9875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..34]` for `lm1Hi01ba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi01ba_ev8_0 :
    lm1Hi01ba_evBoxOk 8 ⟨36, 37, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev8_1 :
    lm1Hi01ba_evBoxOk 8 ⟨37, 39, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev8_2 :
    lm1Hi01ba_evBoxOk 8 ⟨39, 41, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev8_3 :
    lm1Hi01ba_evBoxOk 8 ⟨41, 43, 4, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev8_4 :
    lm1Hi01ba_evBoxOk 8 ⟨43, 45, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev8_5 :
    lm1Hi01ba_evBoxOk 8 ⟨45, 47, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev8_6 :
    lm1Hi01ba_evBoxOk 8 ⟨47, 51, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev8_7 :
    lm1Hi01ba_evBoxOk 8 ⟨51, 55, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev8_8 :
    lm1Hi01ba_evBoxOk 8 ⟨55, 59, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev8_9 :
    lm1Hi01ba_evBoxOk 8 ⟨59, 63, 4, 11, 5, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev8_10 :
    lm1Hi01ba_evBoxOk 8 ⟨63, 67, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev8_11 :
    lm1Hi01ba_evBoxOk 8 ⟨67, 71, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev8_12 :
    lm1Hi01ba_evBoxOk 8 ⟨71, 75, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev8_13 :
    lm1Hi01ba_evBoxOk 8 ⟨75, 79, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev8_14 :
    lm1Hi01ba_evBoxOk 8 ⟨79, 83, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev8_15 :
    lm1Hi01ba_evBoxOk 8 ⟨83, 87, 4, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev8_16 :
    lm1Hi01ba_evBoxOk 8 ⟨87, 91, 4, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev8_17 :
    lm1Hi01ba_evBoxOk 8 ⟨91, 95, 4, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev8_18 :
    lm1Hi01ba_evBoxOk 8 ⟨95, 103, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev8_19 :
    lm1Hi01ba_evBoxOk 8 ⟨103, 111, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev8_20 :
    lm1Hi01ba_evBoxOk 8 ⟨111, 119, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev8_21 :
    lm1Hi01ba_evBoxOk 8 ⟨119, 127, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev8_22 :
    lm1Hi01ba_evBoxOk 8 ⟨127, 135, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev8_23 :
    lm1Hi01ba_evBoxOk 8 ⟨135, 144, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev8_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01ba_m11 lm1Hi01ba_m12 lm1Hi01ba_m22
      lm1Hi01ba_m11Col lm1Hi01ba_m12Col lm1Hi01ba_m22Col
      lm1Hi01ba_hsI lm1Hi01ba_hσI lm1Hi01ba_heI
      8 36 1 9 1 lm1Hi01ba_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev8_23 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi01ba_ev10_0 :
    lm1Hi01ba_evBoxOk 10 ⟨22, 23, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev10_1 :
    lm1Hi01ba_evBoxOk 10 ⟨23, 24, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev10_2 :
    lm1Hi01ba_evBoxOk 10 ⟨12, 13, 1, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev10_3 :
    lm1Hi01ba_evBoxOk 10 ⟨13, 14, 1, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev10_4 :
    lm1Hi01ba_evBoxOk 10 ⟨14, 15, 1, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev10_5 :
    lm1Hi01ba_evBoxOk 10 ⟨15, 16, 1, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev10_6 :
    lm1Hi01ba_evBoxOk 10 ⟨16, 17, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev10_7 :
    lm1Hi01ba_evBoxOk 10 ⟨17, 18, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev10_8 :
    lm1Hi01ba_evBoxOk 10 ⟨18, 19, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev10_9 :
    lm1Hi01ba_evBoxOk 10 ⟨19, 20, 1, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev10_10 :
    lm1Hi01ba_evBoxOk 10 ⟨20, 21, 1, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev10_11 :
    lm1Hi01ba_evBoxOk 10 ⟨21, 22, 1, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev10_12 :
    lm1Hi01ba_evBoxOk 10 ⟨22, 24, 1, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev10_13 :
    lm1Hi01ba_evBoxOk 10 ⟨24, 26, 1, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev10_14 :
    lm1Hi01ba_evBoxOk 10 ⟨26, 28, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev10_15 :
    lm1Hi01ba_evBoxOk 10 ⟨28, 30, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev10_16 :
    lm1Hi01ba_evBoxOk 10 ⟨30, 32, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev10_17 :
    lm1Hi01ba_evBoxOk 10 ⟨32, 34, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev10_18 :
    lm1Hi01ba_evBoxOk 10 ⟨34, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev10_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01ba_m11 lm1Hi01ba_m12 lm1Hi01ba_m22
      lm1Hi01ba_m11Col lm1Hi01ba_m12Col lm1Hi01ba_m22Col
      lm1Hi01ba_hsI lm1Hi01ba_hσI lm1Hi01ba_heI
      10 36 1 11 1 lm1Hi01ba_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev10_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev10_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev10_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev10_18 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi01ba_ev12_0 :
    lm1Hi01ba_evBoxOk 12 ⟨26, 27, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev12_1 :
    lm1Hi01ba_evBoxOk 12 ⟨27, 29, 2, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev12_2 :
    lm1Hi01ba_evBoxOk 12 ⟨29, 31, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev12_3 :
    lm1Hi01ba_evBoxOk 12 ⟨31, 33, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev12_4 :
    lm1Hi01ba_evBoxOk 12 ⟨33, 35, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev12_5 :
    lm1Hi01ba_evBoxOk 12 ⟨35, 37, 2, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev12_6 :
    lm1Hi01ba_evBoxOk 12 ⟨37, 39, 2, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev12_7 :
    lm1Hi01ba_evBoxOk 12 ⟨39, 41, 2, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev12_8 :
    lm1Hi01ba_evBoxOk 12 ⟨41, 45, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev12_9 :
    lm1Hi01ba_evBoxOk 12 ⟨45, 49, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev12_10 :
    lm1Hi01ba_evBoxOk 12 ⟨49, 53, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev12_11 :
    lm1Hi01ba_evBoxOk 12 ⟨53, 57, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev12_12 :
    lm1Hi01ba_evBoxOk 12 ⟨57, 61, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev12_13 :
    lm1Hi01ba_evBoxOk 12 ⟨61, 65, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev12_14 :
    lm1Hi01ba_evBoxOk 12 ⟨130, 137, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev12_15 :
    lm1Hi01ba_evBoxOk 12 ⟨137, 144, 4, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev12_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01ba_m11 lm1Hi01ba_m12 lm1Hi01ba_m22
      lm1Hi01ba_m11Col lm1Hi01ba_m12Col lm1Hi01ba_m22Col
      lm1Hi01ba_hsI lm1Hi01ba_hσI lm1Hi01ba_heI
      12 36 1 13 1 lm1Hi01ba_ev12_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev12_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev12_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev12_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev12_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev12_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev12_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev12_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev12_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev12_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev12_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev12_15 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi01ba_ev14_0 :
    lm1Hi01ba_evBoxOk 14 ⟨15, 16, 1, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev14_1 :
    lm1Hi01ba_evBoxOk 14 ⟨16, 17, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev14_2 :
    lm1Hi01ba_evBoxOk 14 ⟨17, 18, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev14_3 :
    lm1Hi01ba_evBoxOk 14 ⟨18, 19, 1, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev14_4 :
    lm1Hi01ba_evBoxOk 14 ⟨19, 21, 1, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev14_5 :
    lm1Hi01ba_evBoxOk 14 ⟨21, 23, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev14_6 :
    lm1Hi01ba_evBoxOk 14 ⟨23, 25, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev14_7 :
    lm1Hi01ba_evBoxOk 14 ⟨25, 27, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev14_8 :
    lm1Hi01ba_evBoxOk 14 ⟨27, 29, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev14_9 :
    lm1Hi01ba_evBoxOk 14 ⟨29, 31, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev14_10 :
    lm1Hi01ba_evBoxOk 14 ⟨31, 33, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev14_11 :
    lm1Hi01ba_evBoxOk 14 ⟨33, 36, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev14_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01ba_m11 lm1Hi01ba_m12 lm1Hi01ba_m22
      lm1Hi01ba_m11Col lm1Hi01ba_m12Col lm1Hi01ba_m22Col
      lm1Hi01ba_hsI lm1Hi01ba_hσI lm1Hi01ba_heI
      14 36 1 15 1 lm1Hi01ba_ev14_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev14_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev14_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev14_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev14_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev14_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev14_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev14_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev14_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev14_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev14_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev14_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev14_11 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi01ba_ev16_0 :
    lm1Hi01ba_evBoxOk 16 ⟨17, 18, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev16_1 :
    lm1Hi01ba_evBoxOk 16 ⟨18, 19, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev16_2 :
    lm1Hi01ba_evBoxOk 16 ⟨19, 21, 1, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev16_3 :
    lm1Hi01ba_evBoxOk 16 ⟨21, 23, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev16_4 :
    lm1Hi01ba_evBoxOk 16 ⟨23, 25, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev16_5 :
    lm1Hi01ba_evBoxOk 16 ⟨25, 27, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev16_6 :
    lm1Hi01ba_evBoxOk 16 ⟨27, 29, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev16_7 :
    lm1Hi01ba_evBoxOk 16 ⟨29, 31, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev16_8 :
    lm1Hi01ba_evBoxOk 16 ⟨31, 33, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev16_9 :
    lm1Hi01ba_evBoxOk 16 ⟨33, 36, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev16_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01ba_m11 lm1Hi01ba_m12 lm1Hi01ba_m22
      lm1Hi01ba_m11Col lm1Hi01ba_m12Col lm1Hi01ba_m22Col
      lm1Hi01ba_hsI lm1Hi01ba_hσI lm1Hi01ba_heI
      16 36 1 17 1 lm1Hi01ba_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev16_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev16_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev16_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev16_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev16_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev16_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev16_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev16_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev16_9 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi01ba_ev18_0 :
    lm1Hi01ba_evBoxOk 18 ⟨19, 20, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev18_1 :
    lm1Hi01ba_evBoxOk 18 ⟨20, 21, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev18_2 :
    lm1Hi01ba_evBoxOk 18 ⟨21, 23, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev18_3 :
    lm1Hi01ba_evBoxOk 18 ⟨23, 25, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev18_4 :
    lm1Hi01ba_evBoxOk 18 ⟨25, 27, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev18_5 :
    lm1Hi01ba_evBoxOk 18 ⟨27, 29, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev18_6 :
    lm1Hi01ba_evBoxOk 18 ⟨29, 31, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev18_7 :
    lm1Hi01ba_evBoxOk 18 ⟨31, 33, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev18_8 :
    lm1Hi01ba_evBoxOk 18 ⟨33, 36, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev18_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01ba_m11 lm1Hi01ba_m12 lm1Hi01ba_m22
      lm1Hi01ba_m11Col lm1Hi01ba_m12Col lm1Hi01ba_m22Col
      lm1Hi01ba_hsI lm1Hi01ba_hσI lm1Hi01ba_heI
      18 36 1 19 1 lm1Hi01ba_ev18_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev18_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev18_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev18_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev18_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev18_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev18_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev18_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev18_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev18_8 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi01ba_ev20_0 :
    lm1Hi01ba_evBoxOk 20 ⟨21, 22, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev20_1 :
    lm1Hi01ba_evBoxOk 20 ⟨22, 24, 1, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev20_2 :
    lm1Hi01ba_evBoxOk 20 ⟨24, 26, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev20_3 :
    lm1Hi01ba_evBoxOk 20 ⟨26, 28, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev20_4 :
    lm1Hi01ba_evBoxOk 20 ⟨28, 30, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev20_5 :
    lm1Hi01ba_evBoxOk 20 ⟨30, 32, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev20_6 :
    lm1Hi01ba_evBoxOk 20 ⟨32, 34, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev20_7 :
    lm1Hi01ba_evBoxOk 20 ⟨34, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev20_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01ba_m11 lm1Hi01ba_m12 lm1Hi01ba_m22
      lm1Hi01ba_m11Col lm1Hi01ba_m12Col lm1Hi01ba_m22Col
      lm1Hi01ba_hsI lm1Hi01ba_hσI lm1Hi01ba_heI
      20 36 1 21 1 lm1Hi01ba_ev20_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev20_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev20_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev20_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev20_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev20_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev20_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev20_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev20_7 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi01ba_ev22_0 :
    lm1Hi01ba_evBoxOk 22 ⟨23, 24, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev22_1 :
    lm1Hi01ba_evBoxOk 22 ⟨24, 26, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev22_2 :
    lm1Hi01ba_evBoxOk 22 ⟨26, 28, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev22_3 :
    lm1Hi01ba_evBoxOk 22 ⟨28, 30, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev22_4 :
    lm1Hi01ba_evBoxOk 22 ⟨30, 32, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev22_5 :
    lm1Hi01ba_evBoxOk 22 ⟨32, 34, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev22_6 :
    lm1Hi01ba_evBoxOk 22 ⟨34, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev22_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01ba_m11 lm1Hi01ba_m12 lm1Hi01ba_m22
      lm1Hi01ba_m11Col lm1Hi01ba_m12Col lm1Hi01ba_m22Col
      lm1Hi01ba_hsI lm1Hi01ba_hσI lm1Hi01ba_heI
      22 36 1 23 1 lm1Hi01ba_ev22_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev22_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev22_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev22_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev22_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev22_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev22_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev22_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi01ba_ev24_0 :
    lm1Hi01ba_evBoxOk 24 ⟨25, 26, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev24_1 :
    lm1Hi01ba_evBoxOk 24 ⟨26, 28, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev24_2 :
    lm1Hi01ba_evBoxOk 24 ⟨28, 30, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev24_3 :
    lm1Hi01ba_evBoxOk 24 ⟨30, 32, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev24_4 :
    lm1Hi01ba_evBoxOk 24 ⟨32, 34, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev24_5 :
    lm1Hi01ba_evBoxOk 24 ⟨34, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev24_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01ba_m11 lm1Hi01ba_m12 lm1Hi01ba_m22
      lm1Hi01ba_m11Col lm1Hi01ba_m12Col lm1Hi01ba_m22Col
      lm1Hi01ba_hsI lm1Hi01ba_hσI lm1Hi01ba_heI
      24 36 1 25 1 lm1Hi01ba_ev24_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev24_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev24_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev24_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev24_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev24_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev24_5 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi01ba_ev26_0 :
    lm1Hi01ba_evBoxOk 26 ⟨27, 28, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev26_1 :
    lm1Hi01ba_evBoxOk 26 ⟨28, 30, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev26_2 :
    lm1Hi01ba_evBoxOk 26 ⟨30, 32, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev26_3 :
    lm1Hi01ba_evBoxOk 26 ⟨32, 34, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev26_4 :
    lm1Hi01ba_evBoxOk 26 ⟨34, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev26_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01ba_m11 lm1Hi01ba_m12 lm1Hi01ba_m22
      lm1Hi01ba_m11Col lm1Hi01ba_m12Col lm1Hi01ba_m22Col
      lm1Hi01ba_hsI lm1Hi01ba_hσI lm1Hi01ba_heI
      26 36 1 27 1 lm1Hi01ba_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev26_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi01ba_ev28_0 :
    lm1Hi01ba_evBoxOk 28 ⟨29, 30, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev28_1 :
    lm1Hi01ba_evBoxOk 28 ⟨30, 32, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev28_2 :
    lm1Hi01ba_evBoxOk 28 ⟨32, 34, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev28_3 :
    lm1Hi01ba_evBoxOk 28 ⟨34, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev28_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01ba_m11 lm1Hi01ba_m12 lm1Hi01ba_m22
      lm1Hi01ba_m11Col lm1Hi01ba_m12Col lm1Hi01ba_m22Col
      lm1Hi01ba_hsI lm1Hi01ba_hσI lm1Hi01ba_heI
      28 36 1 29 1 lm1Hi01ba_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev28_3 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi01ba_ev30_0 :
    lm1Hi01ba_evBoxOk 30 ⟨31, 33, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev30_1 :
    lm1Hi01ba_evBoxOk 30 ⟨33, 35, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev30_2 :
    lm1Hi01ba_evBoxOk 30 ⟨35, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev30_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01ba_m11 lm1Hi01ba_m12 lm1Hi01ba_m22
      lm1Hi01ba_m11Col lm1Hi01ba_m12Col lm1Hi01ba_m22Col
      lm1Hi01ba_hsI lm1Hi01ba_hσI lm1Hi01ba_heI
      30 36 1 31 1 lm1Hi01ba_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev30_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi01ba_ev32_0 :
    lm1Hi01ba_evBoxOk 32 ⟨33, 35, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev32_1 :
    lm1Hi01ba_evBoxOk 32 ⟨35, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev32_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01ba_m11 lm1Hi01ba_m12 lm1Hi01ba_m22
      lm1Hi01ba_m11Col lm1Hi01ba_m12Col lm1Hi01ba_m22Col
      lm1Hi01ba_hsI lm1Hi01ba_hσI lm1Hi01ba_heI
      32 36 1 33 1 lm1Hi01ba_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev32_1 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi01ba_ev34_0 :
    lm1Hi01ba_evBoxOk 34 ⟨35, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi01ba_ev34_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01ba_m11 lm1Hi01ba_m12 lm1Hi01ba_m22
      lm1Hi01ba_m11Col lm1Hi01ba_m12Col lm1Hi01ba_m22Col
      lm1Hi01ba_hsI lm1Hi01ba_hσI lm1Hi01ba_heI
      34 36 1 35 1 lm1Hi01ba_ev34_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi01ba_ev34_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem lm1Hi01ba_even_ok :
    checkEvenContinuumFast s20_scale 7 s20_sqrt2I
      lm1Hi01ba_m11 lm1Hi01ba_m12 lm1Hi01ba_m22
      lm1Hi01ba_m11Col lm1Hi01ba_m12Col lm1Hi01ba_m22Col
      1000 1006 1950 1975 2000
      36 1 lm1Hi01ba_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact lm1Hi01ba_ev0_ok
  | 1 => exact lm1Hi01ba_ev2_ok
  | 2 => exact lm1Hi01ba_ev4_ok
  | 3 => exact lm1Hi01ba_ev6_ok
  | 4 => exact lm1Hi01ba_ev8_ok
  | 5 => exact lm1Hi01ba_ev10_ok
  | 6 => exact lm1Hi01ba_ev12_ok
  | 7 => exact lm1Hi01ba_ev14_ok
  | 8 => exact lm1Hi01ba_ev16_ok
  | 9 => exact lm1Hi01ba_ev18_ok
  | 10 => exact lm1Hi01ba_ev20_ok
  | 11 => exact lm1Hi01ba_ev22_ok
  | 12 => exact lm1Hi01ba_ev24_ok
  | 13 => exact lm1Hi01ba_ev26_ok
  | 14 => exact lm1Hi01ba_ev28_ok
  | 15 => exact lm1Hi01ba_ev30_ok
  | 16 => exact lm1Hi01ba_ev32_ok
  | 17 => exact lm1Hi01ba_ev34_ok
  | _ + 18 => simp [lm1Hi01ba_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
