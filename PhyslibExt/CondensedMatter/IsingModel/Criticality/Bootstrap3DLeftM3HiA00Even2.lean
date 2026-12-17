/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA00Core

/-!
# Mixed Even Continuum Chunk 2 for `[0.5060, 0.5090] x [0.9000, 0.9625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..10]` for `lm3HiA00` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiA00_ev4_0 :
    lm3HiA00_evBoxOk 4 ⟨40, 41, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev4_1 :
    lm3HiA00_evBoxOk 4 ⟨41, 42, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev4_2 :
    lm3HiA00_evBoxOk 4 ⟨42, 43, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev4_3 :
    lm3HiA00_evBoxOk 4 ⟨43, 44, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev4_4 :
    lm3HiA00_evBoxOk 4 ⟨44, 45, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev4_5 :
    lm3HiA00_evBoxOk 4 ⟨45, 46, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev4_6 :
    lm3HiA00_evBoxOk 4 ⟨46, 47, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev4_7 :
    lm3HiA00_evBoxOk 4 ⟨47, 48, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev4_8 :
    lm3HiA00_evBoxOk 4 ⟨24, 25, 4, 15, 5, 2⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev4_9 :
    lm3HiA00_evBoxOk 4 ⟨25, 26, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev4_10 :
    lm3HiA00_evBoxOk 4 ⟨26, 27, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev4_11 :
    lm3HiA00_evBoxOk 4 ⟨27, 28, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev4_12 :
    lm3HiA00_evBoxOk 4 ⟨28, 29, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev4_13 :
    lm3HiA00_evBoxOk 4 ⟨29, 30, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev4_14 :
    lm3HiA00_evBoxOk 4 ⟨30, 31, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev4_15 :
    lm3HiA00_evBoxOk 4 ⟨31, 33, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev4_16 :
    lm3HiA00_evBoxOk 4 ⟨33, 35, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev4_17 :
    lm3HiA00_evBoxOk 4 ⟨35, 37, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev4_18 :
    lm3HiA00_evBoxOk 4 ⟨37, 39, 4, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev4_19 :
    lm3HiA00_evBoxOk 4 ⟨39, 41, 4, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev4_20 :
    lm3HiA00_evBoxOk 4 ⟨41, 45, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev4_21 :
    lm3HiA00_evBoxOk 4 ⟨45, 49, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev4_22 :
    lm3HiA00_evBoxOk 4 ⟨49, 53, 4, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev4_23 :
    lm3HiA00_evBoxOk 4 ⟨53, 57, 4, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev4_24 :
    lm3HiA00_evBoxOk 4 ⟨57, 61, 4, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev4_25 :
    lm3HiA00_evBoxOk 4 ⟨61, 65, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev4_26 :
    lm3HiA00_evBoxOk 4 ⟨65, 73, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev4_27 :
    lm3HiA00_evBoxOk 4 ⟨73, 81, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev4_28 :
    lm3HiA00_evBoxOk 4 ⟨81, 89, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev4_29 :
    lm3HiA00_evBoxOk 4 ⟨89, 97, 4, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev4_30 :
    lm3HiA00_evBoxOk 4 ⟨97, 105, 4, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev4_31 :
    lm3HiA00_evBoxOk 4 ⟨105, 113, 4, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev4_32 :
    lm3HiA00_evBoxOk 4 ⟨113, 129, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev4_33 :
    lm3HiA00_evBoxOk 4 ⟨129, 144, 4, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm3HiA00_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA00_m11 lm3HiA00_m12 lm3HiA00_m22
      lm3HiA00_m11Col lm3HiA00_m12Col lm3HiA00_m22Col
      lm3HiA00_hsI lm3HiA00_hσI lm3HiA00_heI
      4 36 1 5 1 lm3HiA00_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev4_33 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiA00_ev6_0 :
    lm3HiA00_evBoxOk 6 ⟨28, 29, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev6_1 :
    lm3HiA00_evBoxOk 6 ⟨29, 30, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev6_2 :
    lm3HiA00_evBoxOk 6 ⟨30, 31, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev6_3 :
    lm3HiA00_evBoxOk 6 ⟨31, 33, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev6_4 :
    lm3HiA00_evBoxOk 6 ⟨33, 35, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev6_5 :
    lm3HiA00_evBoxOk 6 ⟨35, 37, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev6_6 :
    lm3HiA00_evBoxOk 6 ⟨37, 39, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev6_7 :
    lm3HiA00_evBoxOk 6 ⟨39, 41, 4, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev6_8 :
    lm3HiA00_evBoxOk 6 ⟨41, 43, 4, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev6_9 :
    lm3HiA00_evBoxOk 6 ⟨43, 47, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev6_10 :
    lm3HiA00_evBoxOk 6 ⟨47, 51, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev6_11 :
    lm3HiA00_evBoxOk 6 ⟨51, 55, 4, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev6_12 :
    lm3HiA00_evBoxOk 6 ⟨55, 59, 4, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev6_13 :
    lm3HiA00_evBoxOk 6 ⟨59, 63, 4, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev6_14 :
    lm3HiA00_evBoxOk 6 ⟨63, 67, 4, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev6_15 :
    lm3HiA00_evBoxOk 6 ⟨67, 75, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev6_16 :
    lm3HiA00_evBoxOk 6 ⟨75, 83, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev6_17 :
    lm3HiA00_evBoxOk 6 ⟨83, 91, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev6_18 :
    lm3HiA00_evBoxOk 6 ⟨91, 99, 4, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev6_19 :
    lm3HiA00_evBoxOk 6 ⟨99, 107, 4, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev6_20 :
    lm3HiA00_evBoxOk 6 ⟨107, 115, 4, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev6_21 :
    lm3HiA00_evBoxOk 6 ⟨115, 131, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev6_22 :
    lm3HiA00_evBoxOk 6 ⟨131, 144, 4, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm3HiA00_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA00_m11 lm3HiA00_m12 lm3HiA00_m22
      lm3HiA00_m11Col lm3HiA00_m12Col lm3HiA00_m22Col
      lm3HiA00_hsI lm3HiA00_hσI lm3HiA00_heI
      6 36 1 7 1 lm3HiA00_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev6_22 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiA00_ev8_0 :
    lm3HiA00_evBoxOk 8 ⟨18, 19, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev8_1 :
    lm3HiA00_evBoxOk 8 ⟨19, 20, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev8_2 :
    lm3HiA00_evBoxOk 8 ⟨20, 21, 2, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev8_3 :
    lm3HiA00_evBoxOk 8 ⟨21, 23, 2, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev8_4 :
    lm3HiA00_evBoxOk 8 ⟨23, 25, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev8_5 :
    lm3HiA00_evBoxOk 8 ⟨25, 27, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev8_6 :
    lm3HiA00_evBoxOk 8 ⟨27, 29, 2, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev8_7 :
    lm3HiA00_evBoxOk 8 ⟨29, 31, 2, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev8_8 :
    lm3HiA00_evBoxOk 8 ⟨31, 33, 2, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev8_9 :
    lm3HiA00_evBoxOk 8 ⟨33, 37, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev8_10 :
    lm3HiA00_evBoxOk 8 ⟨37, 41, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev8_11 :
    lm3HiA00_evBoxOk 8 ⟨41, 45, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev8_12 :
    lm3HiA00_evBoxOk 8 ⟨45, 49, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev8_13 :
    lm3HiA00_evBoxOk 8 ⟨49, 53, 2, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev8_14 :
    lm3HiA00_evBoxOk 8 ⟨53, 57, 2, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev8_15 :
    lm3HiA00_evBoxOk 8 ⟨57, 65, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev8_16 :
    lm3HiA00_evBoxOk 8 ⟨65, 72, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm3HiA00_ev8_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA00_m11 lm3HiA00_m12 lm3HiA00_m22
      lm3HiA00_m11Col lm3HiA00_m12Col lm3HiA00_m22Col
      lm3HiA00_hsI lm3HiA00_hσI lm3HiA00_heI
      8 36 1 9 1 lm3HiA00_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev8_16 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiA00_ev10_0 :
    lm3HiA00_evBoxOk 10 ⟨22, 23, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev10_1 :
    lm3HiA00_evBoxOk 10 ⟨23, 25, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev10_2 :
    lm3HiA00_evBoxOk 10 ⟨25, 27, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev10_3 :
    lm3HiA00_evBoxOk 10 ⟨27, 29, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev10_4 :
    lm3HiA00_evBoxOk 10 ⟨29, 31, 2, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev10_5 :
    lm3HiA00_evBoxOk 10 ⟨31, 33, 2, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev10_6 :
    lm3HiA00_evBoxOk 10 ⟨33, 35, 2, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev10_7 :
    lm3HiA00_evBoxOk 10 ⟨35, 39, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev10_8 :
    lm3HiA00_evBoxOk 10 ⟨39, 43, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev10_9 :
    lm3HiA00_evBoxOk 10 ⟨43, 47, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev10_10 :
    lm3HiA00_evBoxOk 10 ⟨47, 51, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev10_11 :
    lm3HiA00_evBoxOk 10 ⟨51, 55, 2, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev10_12 :
    lm3HiA00_evBoxOk 10 ⟨55, 59, 2, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev10_13 :
    lm3HiA00_evBoxOk 10 ⟨59, 67, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA00_ev10_14 :
    lm3HiA00_evBoxOk 10 ⟨67, 72, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm3HiA00_ev10_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA00_m11 lm3HiA00_m12 lm3HiA00_m22
      lm3HiA00_m11Col lm3HiA00_m12Col lm3HiA00_m22Col
      lm3HiA00_hsI lm3HiA00_hσI lm3HiA00_heI
      10 36 1 11 1 lm3HiA00_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_ev10_14 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
