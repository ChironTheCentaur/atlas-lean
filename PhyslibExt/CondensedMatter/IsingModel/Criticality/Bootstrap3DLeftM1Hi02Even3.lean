/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi02Core

/-!
# Mixed Even Continuum Chunk 3 for `[0.5000, 0.5030] x [1.0000, 1.0450]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..10]` for `lm1Hi02` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi02_ev6_0 :
    lm1Hi02_evBoxOk 6 ⟨56, 57, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev6_1 :
    lm1Hi02_evBoxOk 6 ⟨57, 59, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev6_2 :
    lm1Hi02_evBoxOk 6 ⟨59, 61, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev6_3 :
    lm1Hi02_evBoxOk 6 ⟨61, 63, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev6_4 :
    lm1Hi02_evBoxOk 6 ⟨63, 67, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev6_5 :
    lm1Hi02_evBoxOk 6 ⟨67, 71, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev6_6 :
    lm1Hi02_evBoxOk 6 ⟨71, 75, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev6_7 :
    lm1Hi02_evBoxOk 6 ⟨75, 79, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev6_8 :
    lm1Hi02_evBoxOk 6 ⟨79, 83, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev6_9 :
    lm1Hi02_evBoxOk 6 ⟨83, 87, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev6_10 :
    lm1Hi02_evBoxOk 6 ⟨87, 91, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev6_11 :
    lm1Hi02_evBoxOk 6 ⟨91, 95, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev6_12 :
    lm1Hi02_evBoxOk 6 ⟨95, 99, 8, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev6_13 :
    lm1Hi02_evBoxOk 6 ⟨99, 103, 8, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev6_14 :
    lm1Hi02_evBoxOk 6 ⟨103, 107, 8, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev6_15 :
    lm1Hi02_evBoxOk 6 ⟨107, 111, 8, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev6_16 :
    lm1Hi02_evBoxOk 6 ⟨111, 119, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev6_17 :
    lm1Hi02_evBoxOk 6 ⟨119, 127, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev6_18 :
    lm1Hi02_evBoxOk 6 ⟨127, 135, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev6_19 :
    lm1Hi02_evBoxOk 6 ⟨135, 143, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev6_20 :
    lm1Hi02_evBoxOk 6 ⟨143, 151, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev6_21 :
    lm1Hi02_evBoxOk 6 ⟨151, 159, 8, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev6_22 :
    lm1Hi02_evBoxOk 6 ⟨159, 167, 8, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev6_23 :
    lm1Hi02_evBoxOk 6 ⟨167, 175, 8, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev6_24 :
    lm1Hi02_evBoxOk 6 ⟨175, 183, 8, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev6_25 :
    lm1Hi02_evBoxOk 6 ⟨183, 191, 8, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev6_26 :
    lm1Hi02_evBoxOk 6 ⟨191, 207, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev6_27 :
    lm1Hi02_evBoxOk 6 ⟨207, 223, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev6_28 :
    lm1Hi02_evBoxOk 6 ⟨223, 239, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev6_29 :
    lm1Hi02_evBoxOk 6 ⟨239, 255, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev6_30 :
    lm1Hi02_evBoxOk 6 ⟨255, 271, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev6_31 :
    lm1Hi02_evBoxOk 6 ⟨271, 287, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev6_32 :
    lm1Hi02_evBoxOk 6 ⟨287, 303, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev6_33 :
    lm1Hi02_evBoxOk 6 ⟨303, 320, 8, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm1Hi02_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi02_m11 lm1Hi02_m12 lm1Hi02_m22
      lm1Hi02_m11Col lm1Hi02_m12Col lm1Hi02_m22Col
      lm1Hi02_hsI lm1Hi02_hσI lm1Hi02_heI
      6 40 1 7 1 lm1Hi02_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev6_33 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi02_ev8_0 :
    lm1Hi02_evBoxOk 8 ⟨36, 37, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev8_1 :
    lm1Hi02_evBoxOk 8 ⟨37, 39, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev8_2 :
    lm1Hi02_evBoxOk 8 ⟨39, 41, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev8_3 :
    lm1Hi02_evBoxOk 8 ⟨41, 43, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev8_4 :
    lm1Hi02_evBoxOk 8 ⟨43, 45, 4, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev8_5 :
    lm1Hi02_evBoxOk 8 ⟨45, 47, 4, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev8_6 :
    lm1Hi02_evBoxOk 8 ⟨47, 51, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev8_7 :
    lm1Hi02_evBoxOk 8 ⟨51, 55, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev8_8 :
    lm1Hi02_evBoxOk 8 ⟨55, 59, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev8_9 :
    lm1Hi02_evBoxOk 8 ⟨59, 63, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev8_10 :
    lm1Hi02_evBoxOk 8 ⟨63, 67, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev8_11 :
    lm1Hi02_evBoxOk 8 ⟨67, 71, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev8_12 :
    lm1Hi02_evBoxOk 8 ⟨71, 75, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev8_13 :
    lm1Hi02_evBoxOk 8 ⟨75, 79, 4, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev8_14 :
    lm1Hi02_evBoxOk 8 ⟨79, 83, 4, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev8_15 :
    lm1Hi02_evBoxOk 8 ⟨83, 87, 4, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev8_16 :
    lm1Hi02_evBoxOk 8 ⟨87, 91, 4, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev8_17 :
    lm1Hi02_evBoxOk 8 ⟨91, 95, 4, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev8_18 :
    lm1Hi02_evBoxOk 8 ⟨95, 103, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev8_19 :
    lm1Hi02_evBoxOk 8 ⟨103, 111, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev8_20 :
    lm1Hi02_evBoxOk 8 ⟨111, 119, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev8_21 :
    lm1Hi02_evBoxOk 8 ⟨119, 127, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev8_22 :
    lm1Hi02_evBoxOk 8 ⟨127, 135, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev8_23 :
    lm1Hi02_evBoxOk 8 ⟨135, 143, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev8_24 :
    lm1Hi02_evBoxOk 8 ⟨143, 151, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev8_25 :
    lm1Hi02_evBoxOk 8 ⟨151, 160, 4, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm1Hi02_ev8_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi02_m11 lm1Hi02_m12 lm1Hi02_m22
      lm1Hi02_m11Col lm1Hi02_m12Col lm1Hi02_m22Col
      lm1Hi02_hsI lm1Hi02_hσI lm1Hi02_heI
      8 40 1 9 1 lm1Hi02_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev8_25 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi02_ev10_0 :
    lm1Hi02_evBoxOk 10 ⟨22, 23, 2, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev10_1 :
    lm1Hi02_evBoxOk 10 ⟨23, 24, 2, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev10_2 :
    lm1Hi02_evBoxOk 10 ⟨12, 13, 1, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev10_3 :
    lm1Hi02_evBoxOk 10 ⟨13, 14, 1, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev10_4 :
    lm1Hi02_evBoxOk 10 ⟨14, 15, 1, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev10_5 :
    lm1Hi02_evBoxOk 10 ⟨15, 16, 1, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev10_6 :
    lm1Hi02_evBoxOk 10 ⟨16, 17, 1, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev10_7 :
    lm1Hi02_evBoxOk 10 ⟨17, 18, 1, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev10_8 :
    lm1Hi02_evBoxOk 10 ⟨18, 19, 1, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev10_9 :
    lm1Hi02_evBoxOk 10 ⟨19, 20, 1, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev10_10 :
    lm1Hi02_evBoxOk 10 ⟨20, 21, 1, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev10_11 :
    lm1Hi02_evBoxOk 10 ⟨21, 22, 1, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev10_12 :
    lm1Hi02_evBoxOk 10 ⟨22, 23, 1, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev10_13 :
    lm1Hi02_evBoxOk 10 ⟨23, 25, 1, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev10_14 :
    lm1Hi02_evBoxOk 10 ⟨25, 27, 1, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev10_15 :
    lm1Hi02_evBoxOk 10 ⟨27, 29, 1, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev10_16 :
    lm1Hi02_evBoxOk 10 ⟨29, 31, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev10_17 :
    lm1Hi02_evBoxOk 10 ⟨31, 33, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev10_18 :
    lm1Hi02_evBoxOk 10 ⟨33, 35, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev10_19 :
    lm1Hi02_evBoxOk 10 ⟨35, 37, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi02_ev10_20 :
    lm1Hi02_evBoxOk 10 ⟨37, 40, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm1Hi02_ev10_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi02_m11 lm1Hi02_m12 lm1Hi02_m22
      lm1Hi02_m11Col lm1Hi02_m12Col lm1Hi02_m22Col
      lm1Hi02_hsI lm1Hi02_hσI lm1Hi02_heI
      10 40 1 11 1 lm1Hi02_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev10_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev10_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev10_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev10_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev10_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi02_ev10_20 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
