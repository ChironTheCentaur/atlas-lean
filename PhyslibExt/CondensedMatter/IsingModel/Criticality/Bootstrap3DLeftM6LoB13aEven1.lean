/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB13aCore

/-!
# Mixed Even Continuum Chunk 1 for `[0.5145, 0.5170] x [0.8500, 0.8750]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..12]` for `lm6LoB13a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6LoB13a_ev4_0 :
    lm6LoB13a_evBoxOk 4 ⟨20, 21, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev4_1 :
    lm6LoB13a_evBoxOk 4 ⟨21, 22, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev4_2 :
    lm6LoB13a_evBoxOk 4 ⟨22, 23, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev4_3 :
    lm6LoB13a_evBoxOk 4 ⟨46, 47, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev4_4 :
    lm6LoB13a_evBoxOk 4 ⟨47, 48, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev4_5 :
    lm6LoB13a_evBoxOk 4 ⟨48, 49, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev4_6 :
    lm6LoB13a_evBoxOk 4 ⟨49, 50, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev4_7 :
    lm6LoB13a_evBoxOk 4 ⟨50, 51, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev4_8 :
    lm6LoB13a_evBoxOk 4 ⟨51, 52, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev4_9 :
    lm6LoB13a_evBoxOk 4 ⟨26, 27, 4, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev4_10 :
    lm6LoB13a_evBoxOk 4 ⟨27, 28, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev4_11 :
    lm6LoB13a_evBoxOk 4 ⟨28, 29, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev4_12 :
    lm6LoB13a_evBoxOk 4 ⟨29, 30, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev4_13 :
    lm6LoB13a_evBoxOk 4 ⟨30, 31, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev4_14 :
    lm6LoB13a_evBoxOk 4 ⟨31, 33, 4, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev4_15 :
    lm6LoB13a_evBoxOk 4 ⟨33, 35, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev4_16 :
    lm6LoB13a_evBoxOk 4 ⟨35, 37, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev4_17 :
    lm6LoB13a_evBoxOk 4 ⟨37, 39, 4, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev4_18 :
    lm6LoB13a_evBoxOk 4 ⟨39, 41, 4, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev4_19 :
    lm6LoB13a_evBoxOk 4 ⟨41, 43, 4, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev4_20 :
    lm6LoB13a_evBoxOk 4 ⟨43, 45, 4, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev4_21 :
    lm6LoB13a_evBoxOk 4 ⟨45, 47, 4, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev4_22 :
    lm6LoB13a_evBoxOk 4 ⟨47, 51, 4, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev4_23 :
    lm6LoB13a_evBoxOk 4 ⟨51, 55, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev4_24 :
    lm6LoB13a_evBoxOk 4 ⟨55, 59, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev4_25 :
    lm6LoB13a_evBoxOk 4 ⟨59, 63, 4, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev4_26 :
    lm6LoB13a_evBoxOk 4 ⟨63, 67, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev4_27 :
    lm6LoB13a_evBoxOk 4 ⟨67, 71, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev4_28 :
    lm6LoB13a_evBoxOk 4 ⟨71, 75, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev4_29 :
    lm6LoB13a_evBoxOk 4 ⟨75, 80, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm6LoB13a_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB13a_m11 lm6LoB13a_m12 lm6LoB13a_m22
      lm6LoB13a_m11Col lm6LoB13a_m12Col lm6LoB13a_m22Col
      lm6LoB13a_hsI lm6LoB13a_hσI lm6LoB13a_heI
      4 20 1 5 1 lm6LoB13a_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev4_29 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoB13a_ev6_0 :
    lm6LoB13a_evBoxOk 6 ⟨56, 57, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev6_1 :
    lm6LoB13a_evBoxOk 6 ⟨57, 59, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev6_2 :
    lm6LoB13a_evBoxOk 6 ⟨59, 61, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev6_3 :
    lm6LoB13a_evBoxOk 6 ⟨61, 63, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev6_4 :
    lm6LoB13a_evBoxOk 6 ⟨63, 67, 8, 7, 6, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev6_5 :
    lm6LoB13a_evBoxOk 6 ⟨67, 71, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev6_6 :
    lm6LoB13a_evBoxOk 6 ⟨71, 75, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev6_7 :
    lm6LoB13a_evBoxOk 6 ⟨75, 79, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev6_8 :
    lm6LoB13a_evBoxOk 6 ⟨79, 83, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev6_9 :
    lm6LoB13a_evBoxOk 6 ⟨83, 87, 8, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev6_10 :
    lm6LoB13a_evBoxOk 6 ⟨87, 91, 8, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev6_11 :
    lm6LoB13a_evBoxOk 6 ⟨91, 95, 8, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev6_12 :
    lm6LoB13a_evBoxOk 6 ⟨95, 99, 8, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev6_13 :
    lm6LoB13a_evBoxOk 6 ⟨99, 107, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev6_14 :
    lm6LoB13a_evBoxOk 6 ⟨107, 115, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev6_15 :
    lm6LoB13a_evBoxOk 6 ⟨115, 123, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev6_16 :
    lm6LoB13a_evBoxOk 6 ⟨123, 131, 8, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev6_17 :
    lm6LoB13a_evBoxOk 6 ⟨131, 139, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev6_18 :
    lm6LoB13a_evBoxOk 6 ⟨139, 147, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev6_19 :
    lm6LoB13a_evBoxOk 6 ⟨147, 160, 8, 1, 1, 1⟩ = true := by
  decide +kernel
theorem lm6LoB13a_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB13a_m11 lm6LoB13a_m12 lm6LoB13a_m22
      lm6LoB13a_m11Col lm6LoB13a_m12Col lm6LoB13a_m22Col
      lm6LoB13a_hsI lm6LoB13a_hσI lm6LoB13a_heI
      6 20 1 7 1 lm6LoB13a_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev6_19 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoB13a_ev8_0 :
    lm6LoB13a_evBoxOk 8 ⟨36, 37, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev8_1 :
    lm6LoB13a_evBoxOk 8 ⟨37, 39, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev8_2 :
    lm6LoB13a_evBoxOk 8 ⟨39, 41, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev8_3 :
    lm6LoB13a_evBoxOk 8 ⟨41, 43, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev8_4 :
    lm6LoB13a_evBoxOk 8 ⟨43, 45, 4, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev8_5 :
    lm6LoB13a_evBoxOk 8 ⟨45, 47, 4, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev8_6 :
    lm6LoB13a_evBoxOk 8 ⟨47, 49, 4, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev8_7 :
    lm6LoB13a_evBoxOk 8 ⟨49, 53, 4, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev8_8 :
    lm6LoB13a_evBoxOk 8 ⟨53, 57, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev8_9 :
    lm6LoB13a_evBoxOk 8 ⟨57, 61, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev8_10 :
    lm6LoB13a_evBoxOk 8 ⟨61, 65, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev8_11 :
    lm6LoB13a_evBoxOk 8 ⟨65, 69, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev8_12 :
    lm6LoB13a_evBoxOk 8 ⟨69, 73, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev8_13 :
    lm6LoB13a_evBoxOk 8 ⟨146, 153, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev8_14 :
    lm6LoB13a_evBoxOk 8 ⟨153, 160, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm6LoB13a_ev8_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB13a_m11 lm6LoB13a_m12 lm6LoB13a_m22
      lm6LoB13a_m11Col lm6LoB13a_m12Col lm6LoB13a_m22Col
      lm6LoB13a_hsI lm6LoB13a_hσI lm6LoB13a_heI
      8 20 1 9 1 lm6LoB13a_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev8_14 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoB13a_ev10_0 :
    lm6LoB13a_evBoxOk 10 ⟨22, 23, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev10_1 :
    lm6LoB13a_evBoxOk 10 ⟨23, 24, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev10_2 :
    lm6LoB13a_evBoxOk 10 ⟨24, 25, 2, 4, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev10_3 :
    lm6LoB13a_evBoxOk 10 ⟨25, 27, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev10_4 :
    lm6LoB13a_evBoxOk 10 ⟨27, 29, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev10_5 :
    lm6LoB13a_evBoxOk 10 ⟨29, 31, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev10_6 :
    lm6LoB13a_evBoxOk 10 ⟨31, 33, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev10_7 :
    lm6LoB13a_evBoxOk 10 ⟨33, 35, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev10_8 :
    lm6LoB13a_evBoxOk 10 ⟨35, 37, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev10_9 :
    lm6LoB13a_evBoxOk 10 ⟨37, 40, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem lm6LoB13a_ev10_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB13a_m11 lm6LoB13a_m12 lm6LoB13a_m22
      lm6LoB13a_m11Col lm6LoB13a_m12Col lm6LoB13a_m22Col
      lm6LoB13a_hsI lm6LoB13a_hσI lm6LoB13a_heI
      10 20 1 11 1 lm6LoB13a_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev10_9 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoB13a_ev12_0 :
    lm6LoB13a_evBoxOk 12 ⟨26, 27, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev12_1 :
    lm6LoB13a_evBoxOk 12 ⟨27, 29, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev12_2 :
    lm6LoB13a_evBoxOk 12 ⟨29, 31, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev12_3 :
    lm6LoB13a_evBoxOk 12 ⟨31, 33, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev12_4 :
    lm6LoB13a_evBoxOk 12 ⟨33, 35, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev12_5 :
    lm6LoB13a_evBoxOk 12 ⟨35, 37, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13a_ev12_6 :
    lm6LoB13a_evBoxOk 12 ⟨37, 40, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem lm6LoB13a_ev12_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB13a_m11 lm6LoB13a_m12 lm6LoB13a_m22
      lm6LoB13a_m11Col lm6LoB13a_m12Col lm6LoB13a_m22Col
      lm6LoB13a_hsI lm6LoB13a_hσI lm6LoB13a_heI
      12 20 1 13 1 lm6LoB13a_ev12_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev12_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13a_ev12_6 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
