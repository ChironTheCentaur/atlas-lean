/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12aCore

/-!
# Mixed Even Continuum Chunk 3 for `[0.5030, 0.5060] x [1.0000, 1.0225]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..16]` for `lm1Hi12a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi12a_ev6_0 :
    lm1Hi12a_evBoxOk 6 ⟨56, 57, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev6_1 :
    lm1Hi12a_evBoxOk 6 ⟨57, 59, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev6_2 :
    lm1Hi12a_evBoxOk 6 ⟨59, 61, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev6_3 :
    lm1Hi12a_evBoxOk 6 ⟨61, 63, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev6_4 :
    lm1Hi12a_evBoxOk 6 ⟨63, 67, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev6_5 :
    lm1Hi12a_evBoxOk 6 ⟨67, 71, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev6_6 :
    lm1Hi12a_evBoxOk 6 ⟨71, 75, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev6_7 :
    lm1Hi12a_evBoxOk 6 ⟨75, 79, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev6_8 :
    lm1Hi12a_evBoxOk 6 ⟨79, 83, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev6_9 :
    lm1Hi12a_evBoxOk 6 ⟨83, 87, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev6_10 :
    lm1Hi12a_evBoxOk 6 ⟨87, 91, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev6_11 :
    lm1Hi12a_evBoxOk 6 ⟨91, 95, 8, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev6_12 :
    lm1Hi12a_evBoxOk 6 ⟨95, 99, 8, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev6_13 :
    lm1Hi12a_evBoxOk 6 ⟨99, 103, 8, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev6_14 :
    lm1Hi12a_evBoxOk 6 ⟨103, 107, 8, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev6_15 :
    lm1Hi12a_evBoxOk 6 ⟨107, 111, 8, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev6_16 :
    lm1Hi12a_evBoxOk 6 ⟨111, 119, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev6_17 :
    lm1Hi12a_evBoxOk 6 ⟨119, 127, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev6_18 :
    lm1Hi12a_evBoxOk 6 ⟨127, 135, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev6_19 :
    lm1Hi12a_evBoxOk 6 ⟨135, 143, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev6_20 :
    lm1Hi12a_evBoxOk 6 ⟨143, 151, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev6_21 :
    lm1Hi12a_evBoxOk 6 ⟨151, 159, 8, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev6_22 :
    lm1Hi12a_evBoxOk 6 ⟨159, 167, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev6_23 :
    lm1Hi12a_evBoxOk 6 ⟨167, 175, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev6_24 :
    lm1Hi12a_evBoxOk 6 ⟨175, 183, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev6_25 :
    lm1Hi12a_evBoxOk 6 ⟨183, 191, 8, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev6_26 :
    lm1Hi12a_evBoxOk 6 ⟨191, 207, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev6_27 :
    lm1Hi12a_evBoxOk 6 ⟨207, 223, 8, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev6_28 :
    lm1Hi12a_evBoxOk 6 ⟨223, 239, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev6_29 :
    lm1Hi12a_evBoxOk 6 ⟨239, 255, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev6_30 :
    lm1Hi12a_evBoxOk 6 ⟨255, 271, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev6_31 :
    lm1Hi12a_evBoxOk 6 ⟨271, 288, 8, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm1Hi12a_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12a_m11 lm1Hi12a_m12 lm1Hi12a_m22
      lm1Hi12a_m11Col lm1Hi12a_m12Col lm1Hi12a_m22Col
      lm1Hi12a_hsI lm1Hi12a_hσI lm1Hi12a_heI
      6 36 1 7 1 lm1Hi12a_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev6_31 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi12a_ev8_0 :
    lm1Hi12a_evBoxOk 8 ⟨36, 37, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev8_1 :
    lm1Hi12a_evBoxOk 8 ⟨37, 39, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev8_2 :
    lm1Hi12a_evBoxOk 8 ⟨39, 41, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev8_3 :
    lm1Hi12a_evBoxOk 8 ⟨41, 43, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev8_4 :
    lm1Hi12a_evBoxOk 8 ⟨43, 45, 4, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev8_5 :
    lm1Hi12a_evBoxOk 8 ⟨45, 47, 4, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev8_6 :
    lm1Hi12a_evBoxOk 8 ⟨47, 51, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev8_7 :
    lm1Hi12a_evBoxOk 8 ⟨51, 55, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev8_8 :
    lm1Hi12a_evBoxOk 8 ⟨55, 59, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev8_9 :
    lm1Hi12a_evBoxOk 8 ⟨59, 63, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev8_10 :
    lm1Hi12a_evBoxOk 8 ⟨63, 67, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev8_11 :
    lm1Hi12a_evBoxOk 8 ⟨67, 71, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev8_12 :
    lm1Hi12a_evBoxOk 8 ⟨71, 75, 4, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev8_13 :
    lm1Hi12a_evBoxOk 8 ⟨75, 79, 4, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev8_14 :
    lm1Hi12a_evBoxOk 8 ⟨79, 83, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev8_15 :
    lm1Hi12a_evBoxOk 8 ⟨83, 87, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev8_16 :
    lm1Hi12a_evBoxOk 8 ⟨87, 91, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev8_17 :
    lm1Hi12a_evBoxOk 8 ⟨91, 95, 4, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev8_18 :
    lm1Hi12a_evBoxOk 8 ⟨95, 103, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev8_19 :
    lm1Hi12a_evBoxOk 8 ⟨103, 111, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev8_20 :
    lm1Hi12a_evBoxOk 8 ⟨111, 119, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev8_21 :
    lm1Hi12a_evBoxOk 8 ⟨119, 127, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev8_22 :
    lm1Hi12a_evBoxOk 8 ⟨127, 135, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev8_23 :
    lm1Hi12a_evBoxOk 8 ⟨135, 144, 4, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm1Hi12a_ev8_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12a_m11 lm1Hi12a_m12 lm1Hi12a_m22
      lm1Hi12a_m11Col lm1Hi12a_m12Col lm1Hi12a_m22Col
      lm1Hi12a_hsI lm1Hi12a_hσI lm1Hi12a_heI
      8 36 1 9 1 lm1Hi12a_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev8_23 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi12a_ev10_0 :
    lm1Hi12a_evBoxOk 10 ⟨22, 23, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev10_1 :
    lm1Hi12a_evBoxOk 10 ⟨23, 24, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev10_2 :
    lm1Hi12a_evBoxOk 10 ⟨12, 13, 1, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev10_3 :
    lm1Hi12a_evBoxOk 10 ⟨13, 14, 1, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev10_4 :
    lm1Hi12a_evBoxOk 10 ⟨14, 15, 1, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev10_5 :
    lm1Hi12a_evBoxOk 10 ⟨15, 16, 1, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev10_6 :
    lm1Hi12a_evBoxOk 10 ⟨16, 17, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev10_7 :
    lm1Hi12a_evBoxOk 10 ⟨17, 18, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev10_8 :
    lm1Hi12a_evBoxOk 10 ⟨18, 19, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev10_9 :
    lm1Hi12a_evBoxOk 10 ⟨19, 20, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev10_10 :
    lm1Hi12a_evBoxOk 10 ⟨20, 21, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev10_11 :
    lm1Hi12a_evBoxOk 10 ⟨21, 22, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev10_12 :
    lm1Hi12a_evBoxOk 10 ⟨22, 23, 1, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev10_13 :
    lm1Hi12a_evBoxOk 10 ⟨23, 25, 1, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev10_14 :
    lm1Hi12a_evBoxOk 10 ⟨25, 27, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev10_15 :
    lm1Hi12a_evBoxOk 10 ⟨27, 29, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev10_16 :
    lm1Hi12a_evBoxOk 10 ⟨29, 31, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev10_17 :
    lm1Hi12a_evBoxOk 10 ⟨31, 33, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev10_18 :
    lm1Hi12a_evBoxOk 10 ⟨33, 36, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem lm1Hi12a_ev10_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12a_m11 lm1Hi12a_m12 lm1Hi12a_m22
      lm1Hi12a_m11Col lm1Hi12a_m12Col lm1Hi12a_m22Col
      lm1Hi12a_hsI lm1Hi12a_hσI lm1Hi12a_heI
      10 36 1 11 1 lm1Hi12a_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev10_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev10_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev10_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev10_18 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi12a_ev12_0 :
    lm1Hi12a_evBoxOk 12 ⟨26, 27, 2, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev12_1 :
    lm1Hi12a_evBoxOk 12 ⟨27, 29, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev12_2 :
    lm1Hi12a_evBoxOk 12 ⟨29, 31, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev12_3 :
    lm1Hi12a_evBoxOk 12 ⟨31, 33, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev12_4 :
    lm1Hi12a_evBoxOk 12 ⟨33, 35, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev12_5 :
    lm1Hi12a_evBoxOk 12 ⟨35, 37, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev12_6 :
    lm1Hi12a_evBoxOk 12 ⟨37, 39, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev12_7 :
    lm1Hi12a_evBoxOk 12 ⟨39, 41, 2, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev12_8 :
    lm1Hi12a_evBoxOk 12 ⟨41, 45, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev12_9 :
    lm1Hi12a_evBoxOk 12 ⟨45, 49, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev12_10 :
    lm1Hi12a_evBoxOk 12 ⟨49, 53, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev12_11 :
    lm1Hi12a_evBoxOk 12 ⟨53, 57, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev12_12 :
    lm1Hi12a_evBoxOk 12 ⟨57, 61, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev12_13 :
    lm1Hi12a_evBoxOk 12 ⟨61, 65, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev12_14 :
    lm1Hi12a_evBoxOk 12 ⟨130, 137, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev12_15 :
    lm1Hi12a_evBoxOk 12 ⟨137, 144, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1Hi12a_ev12_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12a_m11 lm1Hi12a_m12 lm1Hi12a_m22
      lm1Hi12a_m11Col lm1Hi12a_m12Col lm1Hi12a_m22Col
      lm1Hi12a_hsI lm1Hi12a_hσI lm1Hi12a_heI
      12 36 1 13 1 lm1Hi12a_ev12_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev12_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev12_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev12_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev12_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev12_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev12_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev12_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev12_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev12_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev12_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev12_15 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi12a_ev14_0 :
    lm1Hi12a_evBoxOk 14 ⟨15, 16, 1, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev14_1 :
    lm1Hi12a_evBoxOk 14 ⟨16, 17, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev14_2 :
    lm1Hi12a_evBoxOk 14 ⟨17, 18, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev14_3 :
    lm1Hi12a_evBoxOk 14 ⟨18, 19, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev14_4 :
    lm1Hi12a_evBoxOk 14 ⟨19, 21, 1, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev14_5 :
    lm1Hi12a_evBoxOk 14 ⟨21, 23, 1, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev14_6 :
    lm1Hi12a_evBoxOk 14 ⟨23, 25, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev14_7 :
    lm1Hi12a_evBoxOk 14 ⟨25, 27, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev14_8 :
    lm1Hi12a_evBoxOk 14 ⟨27, 29, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev14_9 :
    lm1Hi12a_evBoxOk 14 ⟨29, 31, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev14_10 :
    lm1Hi12a_evBoxOk 14 ⟨31, 33, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev14_11 :
    lm1Hi12a_evBoxOk 14 ⟨33, 36, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem lm1Hi12a_ev14_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12a_m11 lm1Hi12a_m12 lm1Hi12a_m22
      lm1Hi12a_m11Col lm1Hi12a_m12Col lm1Hi12a_m22Col
      lm1Hi12a_hsI lm1Hi12a_hσI lm1Hi12a_heI
      14 36 1 15 1 lm1Hi12a_ev14_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev14_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev14_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev14_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev14_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev14_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev14_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev14_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev14_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev14_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev14_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev14_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev14_11 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi12a_ev16_0 :
    lm1Hi12a_evBoxOk 16 ⟨17, 18, 1, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev16_1 :
    lm1Hi12a_evBoxOk 16 ⟨18, 19, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev16_2 :
    lm1Hi12a_evBoxOk 16 ⟨19, 21, 1, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev16_3 :
    lm1Hi12a_evBoxOk 16 ⟨21, 23, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev16_4 :
    lm1Hi12a_evBoxOk 16 ⟨23, 25, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev16_5 :
    lm1Hi12a_evBoxOk 16 ⟨25, 27, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev16_6 :
    lm1Hi12a_evBoxOk 16 ⟨27, 29, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev16_7 :
    lm1Hi12a_evBoxOk 16 ⟨29, 31, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev16_8 :
    lm1Hi12a_evBoxOk 16 ⟨31, 33, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_ev16_9 :
    lm1Hi12a_evBoxOk 16 ⟨33, 36, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm1Hi12a_ev16_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12a_m11 lm1Hi12a_m12 lm1Hi12a_m22
      lm1Hi12a_m11Col lm1Hi12a_m12Col lm1Hi12a_m22Col
      lm1Hi12a_hsI lm1Hi12a_hσI lm1Hi12a_heI
      16 36 1 17 1 lm1Hi12a_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev16_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev16_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev16_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev16_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev16_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev16_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev16_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev16_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_ev16_9 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
