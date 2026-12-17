/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB13bbbCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB13bbbEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB13bbbEven1

/-!
# Mixed Even Continuum (Final) for `[0.5045, 0.5060] x [0.8875, 0.9000]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..18]` for `lm1LoB13bbb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1LoB13bbb_ev4_0 :
    lm1LoB13bbb_evBoxOk 4 ⟨20, 21, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev4_1 :
    lm1LoB13bbb_evBoxOk 4 ⟨21, 22, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev4_2 :
    lm1LoB13bbb_evBoxOk 4 ⟨22, 23, 4, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev4_3 :
    lm1LoB13bbb_evBoxOk 4 ⟨46, 47, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev4_4 :
    lm1LoB13bbb_evBoxOk 4 ⟨47, 48, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev4_5 :
    lm1LoB13bbb_evBoxOk 4 ⟨96, 97, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev4_6 :
    lm1LoB13bbb_evBoxOk 4 ⟨97, 98, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev4_7 :
    lm1LoB13bbb_evBoxOk 4 ⟨98, 99, 16, 7, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev4_8 :
    lm1LoB13bbb_evBoxOk 4 ⟨99, 100, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev4_9 :
    lm1LoB13bbb_evBoxOk 4 ⟨100, 101, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev4_10 :
    lm1LoB13bbb_evBoxOk 4 ⟨101, 103, 16, 7, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev4_11 :
    lm1LoB13bbb_evBoxOk 4 ⟨103, 105, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev4_12 :
    lm1LoB13bbb_evBoxOk 4 ⟨105, 107, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev4_13 :
    lm1LoB13bbb_evBoxOk 4 ⟨107, 111, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev4_14 :
    lm1LoB13bbb_evBoxOk 4 ⟨111, 115, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev4_15 :
    lm1LoB13bbb_evBoxOk 4 ⟨115, 119, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev4_16 :
    lm1LoB13bbb_evBoxOk 4 ⟨119, 123, 16, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev4_17 :
    lm1LoB13bbb_evBoxOk 4 ⟨123, 131, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev4_18 :
    lm1LoB13bbb_evBoxOk 4 ⟨131, 139, 16, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev4_19 :
    lm1LoB13bbb_evBoxOk 4 ⟨139, 147, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev4_20 :
    lm1LoB13bbb_evBoxOk 4 ⟨147, 155, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev4_21 :
    lm1LoB13bbb_evBoxOk 4 ⟨155, 163, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev4_22 :
    lm1LoB13bbb_evBoxOk 4 ⟨163, 179, 16, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev4_23 :
    lm1LoB13bbb_evBoxOk 4 ⟨179, 195, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev4_24 :
    lm1LoB13bbb_evBoxOk 4 ⟨195, 211, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev4_25 :
    lm1LoB13bbb_evBoxOk 4 ⟨211, 227, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev4_26 :
    lm1LoB13bbb_evBoxOk 4 ⟨227, 243, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev4_27 :
    lm1LoB13bbb_evBoxOk 4 ⟨243, 259, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev4_28 :
    lm1LoB13bbb_evBoxOk 4 ⟨259, 291, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev4_29 :
    lm1LoB13bbb_evBoxOk 4 ⟨291, 320, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB13bbb_m11 lm1LoB13bbb_m12 lm1LoB13bbb_m22
      lm1LoB13bbb_m11Col lm1LoB13bbb_m12Col lm1LoB13bbb_m22Col
      lm1LoB13bbb_hsI lm1LoB13bbb_hσI lm1LoB13bbb_heI
      4 20 1 5 1 lm1LoB13bbb_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev4_29 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1LoB13bbb_ev6_0 :
    lm1LoB13bbb_evBoxOk 6 ⟨28, 29, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev6_1 :
    lm1LoB13bbb_evBoxOk 6 ⟨29, 30, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev6_2 :
    lm1LoB13bbb_evBoxOk 6 ⟨15, 16, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev6_3 :
    lm1LoB13bbb_evBoxOk 6 ⟨16, 17, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev6_4 :
    lm1LoB13bbb_evBoxOk 6 ⟨17, 18, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev6_5 :
    lm1LoB13bbb_evBoxOk 6 ⟨18, 19, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev6_6 :
    lm1LoB13bbb_evBoxOk 6 ⟨19, 20, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev6_7 :
    lm1LoB13bbb_evBoxOk 6 ⟨20, 21, 2, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev6_8 :
    lm1LoB13bbb_evBoxOk 6 ⟨21, 23, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev6_9 :
    lm1LoB13bbb_evBoxOk 6 ⟨23, 25, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev6_10 :
    lm1LoB13bbb_evBoxOk 6 ⟨25, 27, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev6_11 :
    lm1LoB13bbb_evBoxOk 6 ⟨27, 29, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev6_12 :
    lm1LoB13bbb_evBoxOk 6 ⟨29, 31, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev6_13 :
    lm1LoB13bbb_evBoxOk 6 ⟨31, 33, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev6_14 :
    lm1LoB13bbb_evBoxOk 6 ⟨33, 37, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev6_15 :
    lm1LoB13bbb_evBoxOk 6 ⟨37, 40, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB13bbb_m11 lm1LoB13bbb_m12 lm1LoB13bbb_m22
      lm1LoB13bbb_m11Col lm1LoB13bbb_m12Col lm1LoB13bbb_m22Col
      lm1LoB13bbb_hsI lm1LoB13bbb_hσI lm1LoB13bbb_heI
      6 20 1 7 1 lm1LoB13bbb_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev6_15 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1LoB13bbb_ev8_0 :
    lm1LoB13bbb_evBoxOk 8 ⟨18, 19, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev8_1 :
    lm1LoB13bbb_evBoxOk 8 ⟨19, 20, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev8_2 :
    lm1LoB13bbb_evBoxOk 8 ⟨20, 21, 2, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev8_3 :
    lm1LoB13bbb_evBoxOk 8 ⟨21, 23, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev8_4 :
    lm1LoB13bbb_evBoxOk 8 ⟨23, 25, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev8_5 :
    lm1LoB13bbb_evBoxOk 8 ⟨25, 27, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev8_6 :
    lm1LoB13bbb_evBoxOk 8 ⟨27, 29, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev8_7 :
    lm1LoB13bbb_evBoxOk 8 ⟨29, 31, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev8_8 :
    lm1LoB13bbb_evBoxOk 8 ⟨31, 33, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev8_9 :
    lm1LoB13bbb_evBoxOk 8 ⟨33, 37, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev8_10 :
    lm1LoB13bbb_evBoxOk 8 ⟨37, 40, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev8_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB13bbb_m11 lm1LoB13bbb_m12 lm1LoB13bbb_m22
      lm1LoB13bbb_m11Col lm1LoB13bbb_m12Col lm1LoB13bbb_m22Col
      lm1LoB13bbb_hsI lm1LoB13bbb_hσI lm1LoB13bbb_heI
      8 20 1 9 1 lm1LoB13bbb_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev8_10 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1LoB13bbb_ev10_0 :
    lm1LoB13bbb_evBoxOk 10 ⟨22, 23, 2, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev10_1 :
    lm1LoB13bbb_evBoxOk 10 ⟨23, 25, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev10_2 :
    lm1LoB13bbb_evBoxOk 10 ⟨25, 27, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev10_3 :
    lm1LoB13bbb_evBoxOk 10 ⟨27, 29, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev10_4 :
    lm1LoB13bbb_evBoxOk 10 ⟨29, 31, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev10_5 :
    lm1LoB13bbb_evBoxOk 10 ⟨31, 33, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev10_6 :
    lm1LoB13bbb_evBoxOk 10 ⟨33, 37, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev10_7 :
    lm1LoB13bbb_evBoxOk 10 ⟨37, 40, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev10_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB13bbb_m11 lm1LoB13bbb_m12 lm1LoB13bbb_m22
      lm1LoB13bbb_m11Col lm1LoB13bbb_m12Col lm1LoB13bbb_m22Col
      lm1LoB13bbb_hsI lm1LoB13bbb_hσI lm1LoB13bbb_heI
      10 20 1 11 1 lm1LoB13bbb_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev10_7 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1LoB13bbb_ev12_0 :
    lm1LoB13bbb_evBoxOk 12 ⟨13, 14, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev12_1 :
    lm1LoB13bbb_evBoxOk 12 ⟨14, 15, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev12_2 :
    lm1LoB13bbb_evBoxOk 12 ⟨15, 16, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev12_3 :
    lm1LoB13bbb_evBoxOk 12 ⟨16, 17, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev12_4 :
    lm1LoB13bbb_evBoxOk 12 ⟨17, 19, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev12_5 :
    lm1LoB13bbb_evBoxOk 12 ⟨19, 20, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev12_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB13bbb_m11 lm1LoB13bbb_m12 lm1LoB13bbb_m22
      lm1LoB13bbb_m11Col lm1LoB13bbb_m12Col lm1LoB13bbb_m22Col
      lm1LoB13bbb_hsI lm1LoB13bbb_hσI lm1LoB13bbb_heI
      12 20 1 13 1 lm1LoB13bbb_ev12_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev12_5 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1LoB13bbb_ev14_0 :
    lm1LoB13bbb_evBoxOk 14 ⟨15, 16, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev14_1 :
    lm1LoB13bbb_evBoxOk 14 ⟨16, 17, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev14_2 :
    lm1LoB13bbb_evBoxOk 14 ⟨17, 18, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev14_3 :
    lm1LoB13bbb_evBoxOk 14 ⟨18, 20, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev14_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB13bbb_m11 lm1LoB13bbb_m12 lm1LoB13bbb_m22
      lm1LoB13bbb_m11Col lm1LoB13bbb_m12Col lm1LoB13bbb_m22Col
      lm1LoB13bbb_hsI lm1LoB13bbb_hσI lm1LoB13bbb_heI
      14 20 1 15 1 lm1LoB13bbb_ev14_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev14_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev14_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev14_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev14_3 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1LoB13bbb_ev16_0 :
    lm1LoB13bbb_evBoxOk 16 ⟨17, 18, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev16_1 :
    lm1LoB13bbb_evBoxOk 16 ⟨18, 20, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev16_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB13bbb_m11 lm1LoB13bbb_m12 lm1LoB13bbb_m22
      lm1LoB13bbb_m11Col lm1LoB13bbb_m12Col lm1LoB13bbb_m22Col
      lm1LoB13bbb_hsI lm1LoB13bbb_hσI lm1LoB13bbb_heI
      16 20 1 17 1 lm1LoB13bbb_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev16_1 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1LoB13bbb_ev18_0 :
    lm1LoB13bbb_evBoxOk 18 ⟨19, 20, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev18_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB13bbb_m11 lm1LoB13bbb_m12 lm1LoB13bbb_m22
      lm1LoB13bbb_m11Col lm1LoB13bbb_m12Col lm1LoB13bbb_m22Col
      lm1LoB13bbb_hsI lm1LoB13bbb_hσI lm1LoB13bbb_heI
      18 20 1 19 1 lm1LoB13bbb_ev18_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev18_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem lm1LoB13bbb_even_ok :
    checkEvenContinuumFast s20_scale 7 s20_sqrt2I
      lm1LoB13bbb_m11 lm1LoB13bbb_m12 lm1LoB13bbb_m22
      lm1LoB13bbb_m11Col lm1LoB13bbb_m12Col lm1LoB13bbb_m22Col
      1009 1012 1775 1800 2000
      20 1 lm1LoB13bbb_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact lm1LoB13bbb_ev0_ok
  | 1 => exact lm1LoB13bbb_ev2_ok
  | 2 => exact lm1LoB13bbb_ev4_ok
  | 3 => exact lm1LoB13bbb_ev6_ok
  | 4 => exact lm1LoB13bbb_ev8_ok
  | 5 => exact lm1LoB13bbb_ev10_ok
  | 6 => exact lm1LoB13bbb_ev12_ok
  | 7 => exact lm1LoB13bbb_ev14_ok
  | 8 => exact lm1LoB13bbb_ev16_ok
  | 9 => exact lm1LoB13bbb_ev18_ok
  | _ + 10 => simp [lm1LoB13bbb_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
