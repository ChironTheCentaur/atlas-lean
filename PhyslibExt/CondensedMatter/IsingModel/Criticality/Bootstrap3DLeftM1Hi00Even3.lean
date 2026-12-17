/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi00Core

/-!
# Mixed Even Continuum Chunk 3 for `[0.5000, 0.5030] x [0.9000, 0.9500]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..10]` for `lm1Hi00` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi00_ev6_0 :
    lm1Hi00_evBoxOk 6 ⟨56, 57, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev6_1 :
    lm1Hi00_evBoxOk 6 ⟨57, 59, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev6_2 :
    lm1Hi00_evBoxOk 6 ⟨59, 61, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev6_3 :
    lm1Hi00_evBoxOk 6 ⟨61, 63, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev6_4 :
    lm1Hi00_evBoxOk 6 ⟨63, 67, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev6_5 :
    lm1Hi00_evBoxOk 6 ⟨67, 71, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev6_6 :
    lm1Hi00_evBoxOk 6 ⟨71, 75, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev6_7 :
    lm1Hi00_evBoxOk 6 ⟨75, 79, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev6_8 :
    lm1Hi00_evBoxOk 6 ⟨79, 83, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev6_9 :
    lm1Hi00_evBoxOk 6 ⟨83, 87, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev6_10 :
    lm1Hi00_evBoxOk 6 ⟨87, 91, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev6_11 :
    lm1Hi00_evBoxOk 6 ⟨91, 95, 8, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev6_12 :
    lm1Hi00_evBoxOk 6 ⟨95, 99, 8, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev6_13 :
    lm1Hi00_evBoxOk 6 ⟨99, 103, 8, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev6_14 :
    lm1Hi00_evBoxOk 6 ⟨103, 107, 8, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev6_15 :
    lm1Hi00_evBoxOk 6 ⟨107, 115, 8, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev6_16 :
    lm1Hi00_evBoxOk 6 ⟨115, 123, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev6_17 :
    lm1Hi00_evBoxOk 6 ⟨123, 131, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev6_18 :
    lm1Hi00_evBoxOk 6 ⟨131, 139, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev6_19 :
    lm1Hi00_evBoxOk 6 ⟨139, 147, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev6_20 :
    lm1Hi00_evBoxOk 6 ⟨147, 155, 8, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev6_21 :
    lm1Hi00_evBoxOk 6 ⟨155, 163, 8, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev6_22 :
    lm1Hi00_evBoxOk 6 ⟨163, 171, 8, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev6_23 :
    lm1Hi00_evBoxOk 6 ⟨171, 179, 8, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev6_24 :
    lm1Hi00_evBoxOk 6 ⟨179, 187, 8, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev6_25 :
    lm1Hi00_evBoxOk 6 ⟨187, 203, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev6_26 :
    lm1Hi00_evBoxOk 6 ⟨203, 219, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev6_27 :
    lm1Hi00_evBoxOk 6 ⟨219, 235, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev6_28 :
    lm1Hi00_evBoxOk 6 ⟨235, 251, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev6_29 :
    lm1Hi00_evBoxOk 6 ⟨251, 267, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev6_30 :
    lm1Hi00_evBoxOk 6 ⟨267, 288, 8, 2, 2, 1⟩ = true := by
  decide +kernel
theorem lm1Hi00_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi00_m11 lm1Hi00_m12 lm1Hi00_m22
      lm1Hi00_m11Col lm1Hi00_m12Col lm1Hi00_m22Col
      lm1Hi00_hsI lm1Hi00_hσI lm1Hi00_heI
      6 36 1 7 1 lm1Hi00_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev6_30 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi00_ev8_0 :
    lm1Hi00_evBoxOk 8 ⟨36, 37, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev8_1 :
    lm1Hi00_evBoxOk 8 ⟨37, 39, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev8_2 :
    lm1Hi00_evBoxOk 8 ⟨39, 41, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev8_3 :
    lm1Hi00_evBoxOk 8 ⟨41, 43, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev8_4 :
    lm1Hi00_evBoxOk 8 ⟨43, 45, 4, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev8_5 :
    lm1Hi00_evBoxOk 8 ⟨45, 47, 4, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev8_6 :
    lm1Hi00_evBoxOk 8 ⟨47, 51, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev8_7 :
    lm1Hi00_evBoxOk 8 ⟨51, 55, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev8_8 :
    lm1Hi00_evBoxOk 8 ⟨55, 59, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev8_9 :
    lm1Hi00_evBoxOk 8 ⟨59, 63, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev8_10 :
    lm1Hi00_evBoxOk 8 ⟨63, 67, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev8_11 :
    lm1Hi00_evBoxOk 8 ⟨67, 71, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev8_12 :
    lm1Hi00_evBoxOk 8 ⟨71, 75, 4, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev8_13 :
    lm1Hi00_evBoxOk 8 ⟨75, 79, 4, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev8_14 :
    lm1Hi00_evBoxOk 8 ⟨79, 83, 4, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev8_15 :
    lm1Hi00_evBoxOk 8 ⟨83, 87, 4, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev8_16 :
    lm1Hi00_evBoxOk 8 ⟨87, 91, 4, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev8_17 :
    lm1Hi00_evBoxOk 8 ⟨91, 95, 4, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev8_18 :
    lm1Hi00_evBoxOk 8 ⟨95, 103, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev8_19 :
    lm1Hi00_evBoxOk 8 ⟨103, 111, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev8_20 :
    lm1Hi00_evBoxOk 8 ⟨111, 119, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev8_21 :
    lm1Hi00_evBoxOk 8 ⟨119, 127, 4, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev8_22 :
    lm1Hi00_evBoxOk 8 ⟨127, 135, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev8_23 :
    lm1Hi00_evBoxOk 8 ⟨135, 144, 4, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm1Hi00_ev8_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi00_m11 lm1Hi00_m12 lm1Hi00_m22
      lm1Hi00_m11Col lm1Hi00_m12Col lm1Hi00_m22Col
      lm1Hi00_hsI lm1Hi00_hσI lm1Hi00_heI
      8 36 1 9 1 lm1Hi00_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev8_23 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi00_ev10_0 :
    lm1Hi00_evBoxOk 10 ⟨22, 23, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev10_1 :
    lm1Hi00_evBoxOk 10 ⟨23, 24, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev10_2 :
    lm1Hi00_evBoxOk 10 ⟨12, 13, 1, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev10_3 :
    lm1Hi00_evBoxOk 10 ⟨13, 14, 1, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev10_4 :
    lm1Hi00_evBoxOk 10 ⟨14, 15, 1, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev10_5 :
    lm1Hi00_evBoxOk 10 ⟨15, 16, 1, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev10_6 :
    lm1Hi00_evBoxOk 10 ⟨16, 17, 1, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev10_7 :
    lm1Hi00_evBoxOk 10 ⟨17, 18, 1, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev10_8 :
    lm1Hi00_evBoxOk 10 ⟨18, 19, 1, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev10_9 :
    lm1Hi00_evBoxOk 10 ⟨19, 20, 1, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev10_10 :
    lm1Hi00_evBoxOk 10 ⟨20, 21, 1, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev10_11 :
    lm1Hi00_evBoxOk 10 ⟨21, 22, 1, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev10_12 :
    lm1Hi00_evBoxOk 10 ⟨22, 24, 1, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev10_13 :
    lm1Hi00_evBoxOk 10 ⟨24, 26, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev10_14 :
    lm1Hi00_evBoxOk 10 ⟨26, 28, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev10_15 :
    lm1Hi00_evBoxOk 10 ⟨28, 30, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev10_16 :
    lm1Hi00_evBoxOk 10 ⟨30, 32, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev10_17 :
    lm1Hi00_evBoxOk 10 ⟨32, 34, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev10_18 :
    lm1Hi00_evBoxOk 10 ⟨34, 36, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1Hi00_ev10_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi00_m11 lm1Hi00_m12 lm1Hi00_m22
      lm1Hi00_m11Col lm1Hi00_m12Col lm1Hi00_m22Col
      lm1Hi00_hsI lm1Hi00_hσI lm1Hi00_heI
      10 36 1 11 1 lm1Hi00_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev10_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev10_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev10_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev10_18 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
