/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11aCore

/-!
# Mixed Even Continuum Chunk 3 for `[0.5090, 0.5120] x [1.0875, 1.11875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..12]` for `lm3HiB11a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiB11a_ev6_0 :
    lm3HiB11a_evBoxOk 6 ⟨56, 57, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev6_1 :
    lm3HiB11a_evBoxOk 6 ⟨57, 58, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev6_2 :
    lm3HiB11a_evBoxOk 6 ⟨29, 30, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev6_3 :
    lm3HiB11a_evBoxOk 6 ⟨30, 31, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev6_4 :
    lm3HiB11a_evBoxOk 6 ⟨31, 32, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev6_5 :
    lm3HiB11a_evBoxOk 6 ⟨32, 33, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev6_6 :
    lm3HiB11a_evBoxOk 6 ⟨33, 35, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev6_7 :
    lm3HiB11a_evBoxOk 6 ⟨35, 37, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev6_8 :
    lm3HiB11a_evBoxOk 6 ⟨37, 39, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev6_9 :
    lm3HiB11a_evBoxOk 6 ⟨39, 41, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev6_10 :
    lm3HiB11a_evBoxOk 6 ⟨41, 43, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev6_11 :
    lm3HiB11a_evBoxOk 6 ⟨43, 45, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev6_12 :
    lm3HiB11a_evBoxOk 6 ⟨45, 47, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev6_13 :
    lm3HiB11a_evBoxOk 6 ⟨47, 49, 4, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev6_14 :
    lm3HiB11a_evBoxOk 6 ⟨49, 51, 4, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev6_15 :
    lm3HiB11a_evBoxOk 6 ⟨51, 53, 4, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev6_16 :
    lm3HiB11a_evBoxOk 6 ⟨53, 57, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev6_17 :
    lm3HiB11a_evBoxOk 6 ⟨57, 61, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev6_18 :
    lm3HiB11a_evBoxOk 6 ⟨61, 65, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev6_19 :
    lm3HiB11a_evBoxOk 6 ⟨65, 69, 4, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev6_20 :
    lm3HiB11a_evBoxOk 6 ⟨69, 73, 4, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev6_21 :
    lm3HiB11a_evBoxOk 6 ⟨73, 77, 4, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev6_22 :
    lm3HiB11a_evBoxOk 6 ⟨77, 81, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev6_23 :
    lm3HiB11a_evBoxOk 6 ⟨81, 89, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev6_24 :
    lm3HiB11a_evBoxOk 6 ⟨89, 97, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev6_25 :
    lm3HiB11a_evBoxOk 6 ⟨97, 105, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev6_26 :
    lm3HiB11a_evBoxOk 6 ⟨105, 113, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev6_27 :
    lm3HiB11a_evBoxOk 6 ⟨226, 241, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev6_28 :
    lm3HiB11a_evBoxOk 6 ⟨241, 256, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm3HiB11a_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11a_m11 lm3HiB11a_m12 lm3HiB11a_m22
      lm3HiB11a_m11Col lm3HiB11a_m12Col lm3HiB11a_m22Col
      lm3HiB11a_hsI lm3HiB11a_hσI lm3HiB11a_heI
      6 32 1 7 1 lm3HiB11a_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev6_28 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiB11a_ev8_0 :
    lm3HiB11a_evBoxOk 8 ⟨36, 37, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev8_1 :
    lm3HiB11a_evBoxOk 8 ⟨37, 39, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev8_2 :
    lm3HiB11a_evBoxOk 8 ⟨39, 41, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev8_3 :
    lm3HiB11a_evBoxOk 8 ⟨41, 43, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev8_4 :
    lm3HiB11a_evBoxOk 8 ⟨43, 45, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev8_5 :
    lm3HiB11a_evBoxOk 8 ⟨45, 47, 4, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev8_6 :
    lm3HiB11a_evBoxOk 8 ⟨47, 49, 4, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev8_7 :
    lm3HiB11a_evBoxOk 8 ⟨49, 51, 4, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev8_8 :
    lm3HiB11a_evBoxOk 8 ⟨51, 55, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev8_9 :
    lm3HiB11a_evBoxOk 8 ⟨55, 59, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev8_10 :
    lm3HiB11a_evBoxOk 8 ⟨59, 63, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev8_11 :
    lm3HiB11a_evBoxOk 8 ⟨63, 67, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev8_12 :
    lm3HiB11a_evBoxOk 8 ⟨67, 71, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev8_13 :
    lm3HiB11a_evBoxOk 8 ⟨71, 75, 4, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev8_14 :
    lm3HiB11a_evBoxOk 8 ⟨75, 79, 4, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev8_15 :
    lm3HiB11a_evBoxOk 8 ⟨79, 83, 4, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev8_16 :
    lm3HiB11a_evBoxOk 8 ⟨83, 91, 4, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev8_17 :
    lm3HiB11a_evBoxOk 8 ⟨91, 99, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev8_18 :
    lm3HiB11a_evBoxOk 8 ⟨99, 107, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev8_19 :
    lm3HiB11a_evBoxOk 8 ⟨107, 115, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev8_20 :
    lm3HiB11a_evBoxOk 8 ⟨230, 243, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev8_21 :
    lm3HiB11a_evBoxOk 8 ⟨243, 256, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm3HiB11a_ev8_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11a_m11 lm3HiB11a_m12 lm3HiB11a_m22
      lm3HiB11a_m11Col lm3HiB11a_m12Col lm3HiB11a_m22Col
      lm3HiB11a_hsI lm3HiB11a_hσI lm3HiB11a_heI
      8 32 1 9 1 lm3HiB11a_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev8_21 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiB11a_ev10_0 :
    lm3HiB11a_evBoxOk 10 ⟨22, 23, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev10_1 :
    lm3HiB11a_evBoxOk 10 ⟨23, 24, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev10_2 :
    lm3HiB11a_evBoxOk 10 ⟨24, 25, 2, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev10_3 :
    lm3HiB11a_evBoxOk 10 ⟨25, 27, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev10_4 :
    lm3HiB11a_evBoxOk 10 ⟨27, 29, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev10_5 :
    lm3HiB11a_evBoxOk 10 ⟨29, 31, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev10_6 :
    lm3HiB11a_evBoxOk 10 ⟨31, 33, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev10_7 :
    lm3HiB11a_evBoxOk 10 ⟨33, 35, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev10_8 :
    lm3HiB11a_evBoxOk 10 ⟨35, 37, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev10_9 :
    lm3HiB11a_evBoxOk 10 ⟨37, 39, 2, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev10_10 :
    lm3HiB11a_evBoxOk 10 ⟨39, 41, 2, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev10_11 :
    lm3HiB11a_evBoxOk 10 ⟨41, 43, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev10_12 :
    lm3HiB11a_evBoxOk 10 ⟨43, 47, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev10_13 :
    lm3HiB11a_evBoxOk 10 ⟨47, 51, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev10_14 :
    lm3HiB11a_evBoxOk 10 ⟨51, 55, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev10_15 :
    lm3HiB11a_evBoxOk 10 ⟨55, 59, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev10_16 :
    lm3HiB11a_evBoxOk 10 ⟨59, 64, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm3HiB11a_ev10_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11a_m11 lm3HiB11a_m12 lm3HiB11a_m22
      lm3HiB11a_m11Col lm3HiB11a_m12Col lm3HiB11a_m22Col
      lm3HiB11a_hsI lm3HiB11a_hσI lm3HiB11a_heI
      10 32 1 11 1 lm3HiB11a_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev10_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev10_16 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiB11a_ev12_0 :
    lm3HiB11a_evBoxOk 12 ⟨26, 27, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev12_1 :
    lm3HiB11a_evBoxOk 12 ⟨27, 29, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev12_2 :
    lm3HiB11a_evBoxOk 12 ⟨29, 31, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev12_3 :
    lm3HiB11a_evBoxOk 12 ⟨31, 33, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev12_4 :
    lm3HiB11a_evBoxOk 12 ⟨33, 35, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev12_5 :
    lm3HiB11a_evBoxOk 12 ⟨35, 37, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev12_6 :
    lm3HiB11a_evBoxOk 12 ⟨37, 39, 2, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev12_7 :
    lm3HiB11a_evBoxOk 12 ⟨39, 41, 2, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev12_8 :
    lm3HiB11a_evBoxOk 12 ⟨41, 43, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev12_9 :
    lm3HiB11a_evBoxOk 12 ⟨43, 47, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev12_10 :
    lm3HiB11a_evBoxOk 12 ⟨47, 51, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev12_11 :
    lm3HiB11a_evBoxOk 12 ⟨51, 55, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev12_12 :
    lm3HiB11a_evBoxOk 12 ⟨55, 59, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_ev12_13 :
    lm3HiB11a_evBoxOk 12 ⟨59, 64, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm3HiB11a_ev12_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11a_m11 lm3HiB11a_m12 lm3HiB11a_m22
      lm3HiB11a_m11Col lm3HiB11a_m12Col lm3HiB11a_m22Col
      lm3HiB11a_hsI lm3HiB11a_hσI lm3HiB11a_heI
      12 32 1 13 1 lm3HiB11a_ev12_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev12_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev12_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev12_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev12_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev12_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev12_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev12_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev12_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_ev12_13 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
