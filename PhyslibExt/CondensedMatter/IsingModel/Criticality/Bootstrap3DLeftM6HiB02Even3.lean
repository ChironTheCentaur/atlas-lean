/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB02Core

/-!
# Mixed Even Continuum Chunk 3 for `[0.5120, 0.5145] x [1.12500, 1.16250]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..10]` for `lm6HiB02` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiB02_ev6_0 :
    lm6HiB02_evBoxOk 6 ⟨56, 57, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev6_1 :
    lm6HiB02_evBoxOk 6 ⟨57, 58, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev6_2 :
    lm6HiB02_evBoxOk 6 ⟨29, 30, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev6_3 :
    lm6HiB02_evBoxOk 6 ⟨30, 31, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev6_4 :
    lm6HiB02_evBoxOk 6 ⟨31, 32, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev6_5 :
    lm6HiB02_evBoxOk 6 ⟨32, 33, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev6_6 :
    lm6HiB02_evBoxOk 6 ⟨33, 35, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev6_7 :
    lm6HiB02_evBoxOk 6 ⟨35, 37, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev6_8 :
    lm6HiB02_evBoxOk 6 ⟨37, 39, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev6_9 :
    lm6HiB02_evBoxOk 6 ⟨39, 41, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev6_10 :
    lm6HiB02_evBoxOk 6 ⟨41, 43, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev6_11 :
    lm6HiB02_evBoxOk 6 ⟨43, 45, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev6_12 :
    lm6HiB02_evBoxOk 6 ⟨45, 47, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev6_13 :
    lm6HiB02_evBoxOk 6 ⟨47, 49, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev6_14 :
    lm6HiB02_evBoxOk 6 ⟨49, 51, 4, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev6_15 :
    lm6HiB02_evBoxOk 6 ⟨51, 53, 4, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev6_16 :
    lm6HiB02_evBoxOk 6 ⟨53, 55, 4, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev6_17 :
    lm6HiB02_evBoxOk 6 ⟨55, 59, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev6_18 :
    lm6HiB02_evBoxOk 6 ⟨59, 63, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev6_19 :
    lm6HiB02_evBoxOk 6 ⟨63, 67, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev6_20 :
    lm6HiB02_evBoxOk 6 ⟨67, 71, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev6_21 :
    lm6HiB02_evBoxOk 6 ⟨71, 75, 4, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev6_22 :
    lm6HiB02_evBoxOk 6 ⟨75, 79, 4, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev6_23 :
    lm6HiB02_evBoxOk 6 ⟨79, 83, 4, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev6_24 :
    lm6HiB02_evBoxOk 6 ⟨83, 87, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev6_25 :
    lm6HiB02_evBoxOk 6 ⟨87, 95, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev6_26 :
    lm6HiB02_evBoxOk 6 ⟨95, 103, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev6_27 :
    lm6HiB02_evBoxOk 6 ⟨103, 111, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev6_28 :
    lm6HiB02_evBoxOk 6 ⟨111, 119, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev6_29 :
    lm6HiB02_evBoxOk 6 ⟨119, 127, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev6_30 :
    lm6HiB02_evBoxOk 6 ⟨127, 135, 4, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev6_31 :
    lm6HiB02_evBoxOk 6 ⟨135, 143, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev6_32 :
    lm6HiB02_evBoxOk 6 ⟨143, 159, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev6_33 :
    lm6HiB02_evBoxOk 6 ⟨159, 160, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm6HiB02_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB02_m11 lm6HiB02_m12 lm6HiB02_m22
      lm6HiB02_m11Col lm6HiB02_m12Col lm6HiB02_m22Col
      lm6HiB02_hsI lm6HiB02_hσI lm6HiB02_heI
      6 40 1 7 1 lm6HiB02_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev6_33 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiB02_ev8_0 :
    lm6HiB02_evBoxOk 8 ⟨36, 37, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev8_1 :
    lm6HiB02_evBoxOk 8 ⟨37, 39, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev8_2 :
    lm6HiB02_evBoxOk 8 ⟨39, 41, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev8_3 :
    lm6HiB02_evBoxOk 8 ⟨41, 43, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev8_4 :
    lm6HiB02_evBoxOk 8 ⟨43, 45, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev8_5 :
    lm6HiB02_evBoxOk 8 ⟨45, 47, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev8_6 :
    lm6HiB02_evBoxOk 8 ⟨47, 49, 4, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev8_7 :
    lm6HiB02_evBoxOk 8 ⟨49, 51, 4, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev8_8 :
    lm6HiB02_evBoxOk 8 ⟨51, 53, 4, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev8_9 :
    lm6HiB02_evBoxOk 8 ⟨53, 57, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev8_10 :
    lm6HiB02_evBoxOk 8 ⟨57, 61, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev8_11 :
    lm6HiB02_evBoxOk 8 ⟨61, 65, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev8_12 :
    lm6HiB02_evBoxOk 8 ⟨65, 69, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev8_13 :
    lm6HiB02_evBoxOk 8 ⟨69, 73, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev8_14 :
    lm6HiB02_evBoxOk 8 ⟨73, 77, 4, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev8_15 :
    lm6HiB02_evBoxOk 8 ⟨77, 81, 4, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev8_16 :
    lm6HiB02_evBoxOk 8 ⟨81, 85, 4, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev8_17 :
    lm6HiB02_evBoxOk 8 ⟨85, 89, 4, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev8_18 :
    lm6HiB02_evBoxOk 8 ⟨89, 97, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev8_19 :
    lm6HiB02_evBoxOk 8 ⟨97, 105, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev8_20 :
    lm6HiB02_evBoxOk 8 ⟨105, 113, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev8_21 :
    lm6HiB02_evBoxOk 8 ⟨113, 121, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev8_22 :
    lm6HiB02_evBoxOk 8 ⟨121, 129, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev8_23 :
    lm6HiB02_evBoxOk 8 ⟨129, 137, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev8_24 :
    lm6HiB02_evBoxOk 8 ⟨137, 145, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev8_25 :
    lm6HiB02_evBoxOk 8 ⟨145, 160, 4, 2, 2, 1⟩ = true := by
  decide +kernel
theorem lm6HiB02_ev8_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB02_m11 lm6HiB02_m12 lm6HiB02_m22
      lm6HiB02_m11Col lm6HiB02_m12Col lm6HiB02_m22Col
      lm6HiB02_hsI lm6HiB02_hσI lm6HiB02_heI
      8 40 1 9 1 lm6HiB02_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev8_25 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiB02_ev10_0 :
    lm6HiB02_evBoxOk 10 ⟨22, 23, 2, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev10_1 :
    lm6HiB02_evBoxOk 10 ⟨23, 24, 2, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev10_2 :
    lm6HiB02_evBoxOk 10 ⟨24, 25, 2, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev10_3 :
    lm6HiB02_evBoxOk 10 ⟨25, 27, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev10_4 :
    lm6HiB02_evBoxOk 10 ⟨27, 29, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev10_5 :
    lm6HiB02_evBoxOk 10 ⟨29, 31, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev10_6 :
    lm6HiB02_evBoxOk 10 ⟨31, 33, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev10_7 :
    lm6HiB02_evBoxOk 10 ⟨33, 35, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev10_8 :
    lm6HiB02_evBoxOk 10 ⟨35, 37, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev10_9 :
    lm6HiB02_evBoxOk 10 ⟨37, 39, 2, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev10_10 :
    lm6HiB02_evBoxOk 10 ⟨39, 41, 2, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev10_11 :
    lm6HiB02_evBoxOk 10 ⟨41, 43, 2, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev10_12 :
    lm6HiB02_evBoxOk 10 ⟨43, 45, 2, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev10_13 :
    lm6HiB02_evBoxOk 10 ⟨45, 49, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev10_14 :
    lm6HiB02_evBoxOk 10 ⟨49, 53, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev10_15 :
    lm6HiB02_evBoxOk 10 ⟨53, 57, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev10_16 :
    lm6HiB02_evBoxOk 10 ⟨57, 61, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev10_17 :
    lm6HiB02_evBoxOk 10 ⟨61, 65, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev10_18 :
    lm6HiB02_evBoxOk 10 ⟨65, 69, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev10_19 :
    lm6HiB02_evBoxOk 10 ⟨69, 73, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB02_ev10_20 :
    lm6HiB02_evBoxOk 10 ⟨73, 80, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm6HiB02_ev10_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB02_m11 lm6HiB02_m12 lm6HiB02_m22
      lm6HiB02_m11Col lm6HiB02_m12Col lm6HiB02_m22Col
      lm6HiB02_hsI lm6HiB02_hσI lm6HiB02_heI
      10 40 1 11 1 lm6HiB02_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev10_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev10_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev10_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev10_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev10_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB02_ev10_20 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
