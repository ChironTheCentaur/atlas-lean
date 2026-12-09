/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB13bbbbaCore

/-!
# Mixed Even Continuum Chunk 3 for `[0.51575, 0.51700] x [1.1953125, 1.1976563]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..32]` for `lm6HiB13bbbba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiB13bbbba_ev6_0 :
    lm6HiB13bbbba_evBoxOk 6 ⟨112, 113, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev6_1 :
    lm6HiB13bbbba_evBoxOk 6 ⟨113, 115, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev6_2 :
    lm6HiB13bbbba_evBoxOk 6 ⟨115, 119, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev6_3 :
    lm6HiB13bbbba_evBoxOk 6 ⟨119, 123, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev6_4 :
    lm6HiB13bbbba_evBoxOk 6 ⟨123, 127, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev6_5 :
    lm6HiB13bbbba_evBoxOk 6 ⟨127, 131, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev6_6 :
    lm6HiB13bbbba_evBoxOk 6 ⟨131, 135, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev6_7 :
    lm6HiB13bbbba_evBoxOk 6 ⟨135, 143, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev6_8 :
    lm6HiB13bbbba_evBoxOk 6 ⟨143, 151, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev6_9 :
    lm6HiB13bbbba_evBoxOk 6 ⟨151, 159, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev6_10 :
    lm6HiB13bbbba_evBoxOk 6 ⟨159, 167, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev6_11 :
    lm6HiB13bbbba_evBoxOk 6 ⟨167, 175, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev6_12 :
    lm6HiB13bbbba_evBoxOk 6 ⟨175, 183, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev6_13 :
    lm6HiB13bbbba_evBoxOk 6 ⟨183, 191, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev6_14 :
    lm6HiB13bbbba_evBoxOk 6 ⟨191, 199, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev6_15 :
    lm6HiB13bbbba_evBoxOk 6 ⟨199, 207, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev6_16 :
    lm6HiB13bbbba_evBoxOk 6 ⟨207, 215, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev6_17 :
    lm6HiB13bbbba_evBoxOk 6 ⟨215, 223, 16, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev6_18 :
    lm6HiB13bbbba_evBoxOk 6 ⟨223, 239, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev6_19 :
    lm6HiB13bbbba_evBoxOk 6 ⟨239, 255, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev6_20 :
    lm6HiB13bbbba_evBoxOk 6 ⟨255, 271, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev6_21 :
    lm6HiB13bbbba_evBoxOk 6 ⟨271, 287, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev6_22 :
    lm6HiB13bbbba_evBoxOk 6 ⟨287, 303, 16, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev6_23 :
    lm6HiB13bbbba_evBoxOk 6 ⟨303, 319, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev6_24 :
    lm6HiB13bbbba_evBoxOk 6 ⟨319, 335, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev6_25 :
    lm6HiB13bbbba_evBoxOk 6 ⟨335, 367, 16, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev6_26 :
    lm6HiB13bbbba_evBoxOk 6 ⟨367, 399, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev6_27 :
    lm6HiB13bbbba_evBoxOk 6 ⟨399, 431, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev6_28 :
    lm6HiB13bbbba_evBoxOk 6 ⟨431, 463, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev6_29 :
    lm6HiB13bbbba_evBoxOk 6 ⟨463, 495, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev6_30 :
    lm6HiB13bbbba_evBoxOk 6 ⟨495, 527, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev6_31 :
    lm6HiB13bbbba_evBoxOk 6 ⟨527, 559, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev6_32 :
    lm6HiB13bbbba_evBoxOk 6 ⟨559, 591, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev6_33 :
    lm6HiB13bbbba_evBoxOk 6 ⟨591, 640, 16, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm6HiB13bbbba_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13bbbba_m11 lm6HiB13bbbba_m12 lm6HiB13bbbba_m22
      lm6HiB13bbbba_m11Col lm6HiB13bbbba_m12Col lm6HiB13bbbba_m22Col
      lm6HiB13bbbba_hsI lm6HiB13bbbba_hσI lm6HiB13bbbba_heI
      6 40 1 7 1 lm6HiB13bbbba_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev6_33 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiB13bbbba_ev8_0 :
    lm6HiB13bbbba_evBoxOk 8 ⟨36, 37, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev8_1 :
    lm6HiB13bbbba_evBoxOk 8 ⟨37, 39, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev8_2 :
    lm6HiB13bbbba_evBoxOk 8 ⟨39, 41, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev8_3 :
    lm6HiB13bbbba_evBoxOk 8 ⟨41, 43, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev8_4 :
    lm6HiB13bbbba_evBoxOk 8 ⟨43, 45, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev8_5 :
    lm6HiB13bbbba_evBoxOk 8 ⟨45, 47, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev8_6 :
    lm6HiB13bbbba_evBoxOk 8 ⟨47, 49, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev8_7 :
    lm6HiB13bbbba_evBoxOk 8 ⟨49, 51, 4, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev8_8 :
    lm6HiB13bbbba_evBoxOk 8 ⟨51, 53, 4, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev8_9 :
    lm6HiB13bbbba_evBoxOk 8 ⟨53, 57, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev8_10 :
    lm6HiB13bbbba_evBoxOk 8 ⟨57, 61, 4, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev8_11 :
    lm6HiB13bbbba_evBoxOk 8 ⟨61, 65, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev8_12 :
    lm6HiB13bbbba_evBoxOk 8 ⟨65, 69, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev8_13 :
    lm6HiB13bbbba_evBoxOk 8 ⟨69, 73, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev8_14 :
    lm6HiB13bbbba_evBoxOk 8 ⟨73, 77, 4, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev8_15 :
    lm6HiB13bbbba_evBoxOk 8 ⟨77, 81, 4, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev8_16 :
    lm6HiB13bbbba_evBoxOk 8 ⟨81, 85, 4, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev8_17 :
    lm6HiB13bbbba_evBoxOk 8 ⟨85, 89, 4, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev8_18 :
    lm6HiB13bbbba_evBoxOk 8 ⟨89, 97, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev8_19 :
    lm6HiB13bbbba_evBoxOk 8 ⟨97, 105, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev8_20 :
    lm6HiB13bbbba_evBoxOk 8 ⟨105, 113, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev8_21 :
    lm6HiB13bbbba_evBoxOk 8 ⟨113, 121, 4, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev8_22 :
    lm6HiB13bbbba_evBoxOk 8 ⟨121, 129, 4, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev8_23 :
    lm6HiB13bbbba_evBoxOk 8 ⟨129, 137, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev8_24 :
    lm6HiB13bbbba_evBoxOk 8 ⟨137, 145, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev8_25 :
    lm6HiB13bbbba_evBoxOk 8 ⟨145, 160, 4, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm6HiB13bbbba_ev8_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13bbbba_m11 lm6HiB13bbbba_m12 lm6HiB13bbbba_m22
      lm6HiB13bbbba_m11Col lm6HiB13bbbba_m12Col lm6HiB13bbbba_m22Col
      lm6HiB13bbbba_hsI lm6HiB13bbbba_hσI lm6HiB13bbbba_heI
      8 40 1 9 1 lm6HiB13bbbba_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev8_25 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiB13bbbba_ev10_0 :
    lm6HiB13bbbba_evBoxOk 10 ⟨22, 23, 2, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev10_1 :
    lm6HiB13bbbba_evBoxOk 10 ⟨23, 24, 2, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev10_2 :
    lm6HiB13bbbba_evBoxOk 10 ⟨24, 25, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev10_3 :
    lm6HiB13bbbba_evBoxOk 10 ⟨25, 27, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev10_4 :
    lm6HiB13bbbba_evBoxOk 10 ⟨27, 29, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev10_5 :
    lm6HiB13bbbba_evBoxOk 10 ⟨29, 31, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev10_6 :
    lm6HiB13bbbba_evBoxOk 10 ⟨31, 33, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev10_7 :
    lm6HiB13bbbba_evBoxOk 10 ⟨33, 35, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev10_8 :
    lm6HiB13bbbba_evBoxOk 10 ⟨35, 37, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev10_9 :
    lm6HiB13bbbba_evBoxOk 10 ⟨37, 39, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev10_10 :
    lm6HiB13bbbba_evBoxOk 10 ⟨39, 41, 2, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev10_11 :
    lm6HiB13bbbba_evBoxOk 10 ⟨41, 43, 2, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev10_12 :
    lm6HiB13bbbba_evBoxOk 10 ⟨43, 45, 2, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev10_13 :
    lm6HiB13bbbba_evBoxOk 10 ⟨45, 49, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev10_14 :
    lm6HiB13bbbba_evBoxOk 10 ⟨49, 53, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev10_15 :
    lm6HiB13bbbba_evBoxOk 10 ⟨53, 57, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev10_16 :
    lm6HiB13bbbba_evBoxOk 10 ⟨57, 61, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev10_17 :
    lm6HiB13bbbba_evBoxOk 10 ⟨61, 65, 2, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev10_18 :
    lm6HiB13bbbba_evBoxOk 10 ⟨65, 69, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev10_19 :
    lm6HiB13bbbba_evBoxOk 10 ⟨69, 73, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev10_20 :
    lm6HiB13bbbba_evBoxOk 10 ⟨73, 80, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm6HiB13bbbba_ev10_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13bbbba_m11 lm6HiB13bbbba_m12 lm6HiB13bbbba_m22
      lm6HiB13bbbba_m11Col lm6HiB13bbbba_m12Col lm6HiB13bbbba_m22Col
      lm6HiB13bbbba_hsI lm6HiB13bbbba_hσI lm6HiB13bbbba_heI
      10 40 1 11 1 lm6HiB13bbbba_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev10_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev10_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev10_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev10_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev10_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev10_20 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiB13bbbba_ev12_0 :
    lm6HiB13bbbba_evBoxOk 12 ⟨26, 27, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev12_1 :
    lm6HiB13bbbba_evBoxOk 12 ⟨27, 29, 2, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev12_2 :
    lm6HiB13bbbba_evBoxOk 12 ⟨29, 31, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev12_3 :
    lm6HiB13bbbba_evBoxOk 12 ⟨31, 33, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev12_4 :
    lm6HiB13bbbba_evBoxOk 12 ⟨33, 35, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev12_5 :
    lm6HiB13bbbba_evBoxOk 12 ⟨35, 37, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev12_6 :
    lm6HiB13bbbba_evBoxOk 12 ⟨37, 39, 2, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev12_7 :
    lm6HiB13bbbba_evBoxOk 12 ⟨39, 41, 2, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev12_8 :
    lm6HiB13bbbba_evBoxOk 12 ⟨41, 43, 2, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev12_9 :
    lm6HiB13bbbba_evBoxOk 12 ⟨43, 45, 2, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev12_10 :
    lm6HiB13bbbba_evBoxOk 12 ⟨45, 49, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev12_11 :
    lm6HiB13bbbba_evBoxOk 12 ⟨49, 53, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev12_12 :
    lm6HiB13bbbba_evBoxOk 12 ⟨53, 57, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev12_13 :
    lm6HiB13bbbba_evBoxOk 12 ⟨57, 61, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev12_14 :
    lm6HiB13bbbba_evBoxOk 12 ⟨61, 65, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev12_15 :
    lm6HiB13bbbba_evBoxOk 12 ⟨65, 69, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev12_16 :
    lm6HiB13bbbba_evBoxOk 12 ⟨69, 73, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev12_17 :
    lm6HiB13bbbba_evBoxOk 12 ⟨73, 80, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm6HiB13bbbba_ev12_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13bbbba_m11 lm6HiB13bbbba_m12 lm6HiB13bbbba_m22
      lm6HiB13bbbba_m11Col lm6HiB13bbbba_m12Col lm6HiB13bbbba_m22Col
      lm6HiB13bbbba_hsI lm6HiB13bbbba_hσI lm6HiB13bbbba_heI
      12 40 1 13 1 lm6HiB13bbbba_ev12_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev12_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev12_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev12_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev12_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev12_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev12_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev12_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev12_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev12_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev12_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev12_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev12_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev12_17 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiB13bbbba_ev14_0 :
    lm6HiB13bbbba_evBoxOk 14 ⟨15, 16, 1, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev14_1 :
    lm6HiB13bbbba_evBoxOk 14 ⟨16, 17, 1, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev14_2 :
    lm6HiB13bbbba_evBoxOk 14 ⟨17, 18, 1, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev14_3 :
    lm6HiB13bbbba_evBoxOk 14 ⟨18, 19, 1, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev14_4 :
    lm6HiB13bbbba_evBoxOk 14 ⟨19, 20, 1, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev14_5 :
    lm6HiB13bbbba_evBoxOk 14 ⟨20, 21, 1, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev14_6 :
    lm6HiB13bbbba_evBoxOk 14 ⟨21, 23, 1, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev14_7 :
    lm6HiB13bbbba_evBoxOk 14 ⟨23, 25, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev14_8 :
    lm6HiB13bbbba_evBoxOk 14 ⟨25, 27, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev14_9 :
    lm6HiB13bbbba_evBoxOk 14 ⟨27, 29, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev14_10 :
    lm6HiB13bbbba_evBoxOk 14 ⟨29, 31, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev14_11 :
    lm6HiB13bbbba_evBoxOk 14 ⟨31, 33, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev14_12 :
    lm6HiB13bbbba_evBoxOk 14 ⟨33, 35, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev14_13 :
    lm6HiB13bbbba_evBoxOk 14 ⟨35, 37, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev14_14 :
    lm6HiB13bbbba_evBoxOk 14 ⟨37, 40, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm6HiB13bbbba_ev14_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13bbbba_m11 lm6HiB13bbbba_m12 lm6HiB13bbbba_m22
      lm6HiB13bbbba_m11Col lm6HiB13bbbba_m12Col lm6HiB13bbbba_m22Col
      lm6HiB13bbbba_hsI lm6HiB13bbbba_hσI lm6HiB13bbbba_heI
      14 40 1 15 1 lm6HiB13bbbba_ev14_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev14_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev14_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev14_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev14_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev14_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev14_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev14_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev14_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev14_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev14_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev14_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev14_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev14_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev14_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev14_14 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiB13bbbba_ev16_0 :
    lm6HiB13bbbba_evBoxOk 16 ⟨17, 18, 1, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev16_1 :
    lm6HiB13bbbba_evBoxOk 16 ⟨18, 19, 1, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev16_2 :
    lm6HiB13bbbba_evBoxOk 16 ⟨19, 20, 1, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev16_3 :
    lm6HiB13bbbba_evBoxOk 16 ⟨20, 22, 1, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev16_4 :
    lm6HiB13bbbba_evBoxOk 16 ⟨22, 24, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev16_5 :
    lm6HiB13bbbba_evBoxOk 16 ⟨24, 26, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev16_6 :
    lm6HiB13bbbba_evBoxOk 16 ⟨26, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev16_7 :
    lm6HiB13bbbba_evBoxOk 16 ⟨28, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev16_8 :
    lm6HiB13bbbba_evBoxOk 16 ⟨30, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev16_9 :
    lm6HiB13bbbba_evBoxOk 16 ⟨32, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev16_10 :
    lm6HiB13bbbba_evBoxOk 16 ⟨34, 36, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev16_11 :
    lm6HiB13bbbba_evBoxOk 16 ⟨36, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev16_12 :
    lm6HiB13bbbba_evBoxOk 16 ⟨38, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm6HiB13bbbba_ev16_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13bbbba_m11 lm6HiB13bbbba_m12 lm6HiB13bbbba_m22
      lm6HiB13bbbba_m11Col lm6HiB13bbbba_m12Col lm6HiB13bbbba_m22Col
      lm6HiB13bbbba_hsI lm6HiB13bbbba_hσI lm6HiB13bbbba_heI
      16 40 1 17 1 lm6HiB13bbbba_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev16_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev16_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev16_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev16_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev16_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev16_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev16_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev16_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev16_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev16_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev16_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev16_12 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiB13bbbba_ev18_0 :
    lm6HiB13bbbba_evBoxOk 18 ⟨19, 20, 1, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev18_1 :
    lm6HiB13bbbba_evBoxOk 18 ⟨20, 21, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev18_2 :
    lm6HiB13bbbba_evBoxOk 18 ⟨21, 23, 1, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev18_3 :
    lm6HiB13bbbba_evBoxOk 18 ⟨23, 25, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev18_4 :
    lm6HiB13bbbba_evBoxOk 18 ⟨25, 27, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev18_5 :
    lm6HiB13bbbba_evBoxOk 18 ⟨27, 29, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev18_6 :
    lm6HiB13bbbba_evBoxOk 18 ⟨29, 31, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev18_7 :
    lm6HiB13bbbba_evBoxOk 18 ⟨31, 33, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev18_8 :
    lm6HiB13bbbba_evBoxOk 18 ⟨33, 35, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev18_9 :
    lm6HiB13bbbba_evBoxOk 18 ⟨35, 37, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev18_10 :
    lm6HiB13bbbba_evBoxOk 18 ⟨37, 40, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm6HiB13bbbba_ev18_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13bbbba_m11 lm6HiB13bbbba_m12 lm6HiB13bbbba_m22
      lm6HiB13bbbba_m11Col lm6HiB13bbbba_m12Col lm6HiB13bbbba_m22Col
      lm6HiB13bbbba_hsI lm6HiB13bbbba_hσI lm6HiB13bbbba_heI
      18 40 1 19 1 lm6HiB13bbbba_ev18_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev18_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev18_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev18_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev18_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev18_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev18_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev18_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev18_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev18_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev18_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev18_10 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiB13bbbba_ev20_0 :
    lm6HiB13bbbba_evBoxOk 20 ⟨21, 22, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev20_1 :
    lm6HiB13bbbba_evBoxOk 20 ⟨22, 24, 1, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev20_2 :
    lm6HiB13bbbba_evBoxOk 20 ⟨24, 26, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev20_3 :
    lm6HiB13bbbba_evBoxOk 20 ⟨26, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev20_4 :
    lm6HiB13bbbba_evBoxOk 20 ⟨28, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev20_5 :
    lm6HiB13bbbba_evBoxOk 20 ⟨30, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev20_6 :
    lm6HiB13bbbba_evBoxOk 20 ⟨32, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev20_7 :
    lm6HiB13bbbba_evBoxOk 20 ⟨34, 36, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev20_8 :
    lm6HiB13bbbba_evBoxOk 20 ⟨36, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev20_9 :
    lm6HiB13bbbba_evBoxOk 20 ⟨38, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm6HiB13bbbba_ev20_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13bbbba_m11 lm6HiB13bbbba_m12 lm6HiB13bbbba_m22
      lm6HiB13bbbba_m11Col lm6HiB13bbbba_m12Col lm6HiB13bbbba_m22Col
      lm6HiB13bbbba_hsI lm6HiB13bbbba_hσI lm6HiB13bbbba_heI
      20 40 1 21 1 lm6HiB13bbbba_ev20_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev20_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev20_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev20_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev20_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev20_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev20_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev20_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev20_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev20_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev20_9 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiB13bbbba_ev22_0 :
    lm6HiB13bbbba_evBoxOk 22 ⟨23, 24, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev22_1 :
    lm6HiB13bbbba_evBoxOk 22 ⟨24, 26, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev22_2 :
    lm6HiB13bbbba_evBoxOk 22 ⟨26, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev22_3 :
    lm6HiB13bbbba_evBoxOk 22 ⟨28, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev22_4 :
    lm6HiB13bbbba_evBoxOk 22 ⟨30, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev22_5 :
    lm6HiB13bbbba_evBoxOk 22 ⟨32, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev22_6 :
    lm6HiB13bbbba_evBoxOk 22 ⟨34, 36, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev22_7 :
    lm6HiB13bbbba_evBoxOk 22 ⟨36, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev22_8 :
    lm6HiB13bbbba_evBoxOk 22 ⟨38, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm6HiB13bbbba_ev22_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13bbbba_m11 lm6HiB13bbbba_m12 lm6HiB13bbbba_m22
      lm6HiB13bbbba_m11Col lm6HiB13bbbba_m12Col lm6HiB13bbbba_m22Col
      lm6HiB13bbbba_hsI lm6HiB13bbbba_hσI lm6HiB13bbbba_heI
      22 40 1 23 1 lm6HiB13bbbba_ev22_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev22_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev22_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev22_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev22_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev22_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev22_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev22_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev22_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev22_8 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiB13bbbba_ev24_0 :
    lm6HiB13bbbba_evBoxOk 24 ⟨25, 26, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev24_1 :
    lm6HiB13bbbba_evBoxOk 24 ⟨26, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev24_2 :
    lm6HiB13bbbba_evBoxOk 24 ⟨28, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev24_3 :
    lm6HiB13bbbba_evBoxOk 24 ⟨30, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev24_4 :
    lm6HiB13bbbba_evBoxOk 24 ⟨32, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev24_5 :
    lm6HiB13bbbba_evBoxOk 24 ⟨34, 36, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev24_6 :
    lm6HiB13bbbba_evBoxOk 24 ⟨36, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev24_7 :
    lm6HiB13bbbba_evBoxOk 24 ⟨38, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm6HiB13bbbba_ev24_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13bbbba_m11 lm6HiB13bbbba_m12 lm6HiB13bbbba_m22
      lm6HiB13bbbba_m11Col lm6HiB13bbbba_m12Col lm6HiB13bbbba_m22Col
      lm6HiB13bbbba_hsI lm6HiB13bbbba_hσI lm6HiB13bbbba_heI
      24 40 1 25 1 lm6HiB13bbbba_ev24_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev24_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev24_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev24_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev24_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev24_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev24_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev24_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev24_7 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiB13bbbba_ev26_0 :
    lm6HiB13bbbba_evBoxOk 26 ⟨27, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev26_1 :
    lm6HiB13bbbba_evBoxOk 26 ⟨28, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev26_2 :
    lm6HiB13bbbba_evBoxOk 26 ⟨30, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev26_3 :
    lm6HiB13bbbba_evBoxOk 26 ⟨32, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev26_4 :
    lm6HiB13bbbba_evBoxOk 26 ⟨34, 36, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev26_5 :
    lm6HiB13bbbba_evBoxOk 26 ⟨36, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev26_6 :
    lm6HiB13bbbba_evBoxOk 26 ⟨38, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm6HiB13bbbba_ev26_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13bbbba_m11 lm6HiB13bbbba_m12 lm6HiB13bbbba_m22
      lm6HiB13bbbba_m11Col lm6HiB13bbbba_m12Col lm6HiB13bbbba_m22Col
      lm6HiB13bbbba_hsI lm6HiB13bbbba_hσI lm6HiB13bbbba_heI
      26 40 1 27 1 lm6HiB13bbbba_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev26_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev26_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev26_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiB13bbbba_ev28_0 :
    lm6HiB13bbbba_evBoxOk 28 ⟨29, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev28_1 :
    lm6HiB13bbbba_evBoxOk 28 ⟨30, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev28_2 :
    lm6HiB13bbbba_evBoxOk 28 ⟨32, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev28_3 :
    lm6HiB13bbbba_evBoxOk 28 ⟨34, 36, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev28_4 :
    lm6HiB13bbbba_evBoxOk 28 ⟨36, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev28_5 :
    lm6HiB13bbbba_evBoxOk 28 ⟨38, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm6HiB13bbbba_ev28_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13bbbba_m11 lm6HiB13bbbba_m12 lm6HiB13bbbba_m22
      lm6HiB13bbbba_m11Col lm6HiB13bbbba_m12Col lm6HiB13bbbba_m22Col
      lm6HiB13bbbba_hsI lm6HiB13bbbba_hσI lm6HiB13bbbba_heI
      28 40 1 29 1 lm6HiB13bbbba_ev28_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev28_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev28_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev28_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev28_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev28_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev28_5 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiB13bbbba_ev30_0 :
    lm6HiB13bbbba_evBoxOk 30 ⟨31, 33, 1, 5, 5, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev30_1 :
    lm6HiB13bbbba_evBoxOk 30 ⟨33, 35, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev30_2 :
    lm6HiB13bbbba_evBoxOk 30 ⟨35, 37, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev30_3 :
    lm6HiB13bbbba_evBoxOk 30 ⟨37, 40, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm6HiB13bbbba_ev30_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13bbbba_m11 lm6HiB13bbbba_m12 lm6HiB13bbbba_m22
      lm6HiB13bbbba_m11Col lm6HiB13bbbba_m12Col lm6HiB13bbbba_m22Col
      lm6HiB13bbbba_hsI lm6HiB13bbbba_hσI lm6HiB13bbbba_heI
      30 40 1 31 1 lm6HiB13bbbba_ev30_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev30_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev30_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev30_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev30_3 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiB13bbbba_ev32_0 :
    lm6HiB13bbbba_evBoxOk 32 ⟨33, 35, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev32_1 :
    lm6HiB13bbbba_evBoxOk 32 ⟨35, 37, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bbbba_ev32_2 :
    lm6HiB13bbbba_evBoxOk 32 ⟨37, 40, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm6HiB13bbbba_ev32_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13bbbba_m11 lm6HiB13bbbba_m12 lm6HiB13bbbba_m22
      lm6HiB13bbbba_m11Col lm6HiB13bbbba_m12Col lm6HiB13bbbba_m22Col
      lm6HiB13bbbba_hsI lm6HiB13bbbba_hσI lm6HiB13bbbba_heI
      32 40 1 33 1 lm6HiB13bbbba_ev32_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev32_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev32_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bbbba_ev32_2 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
