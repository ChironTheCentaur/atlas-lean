/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB13bbaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB13bbaEven0

/-!
# Mixed Even Continuum (Final) for `[0.5045, 0.5060] x [0.8750, 0.8875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..18]` for `lm1LoB13bba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1LoB13bba_ev4_0 :
    lm1LoB13bba_evBoxOk 4 ⟨20, 21, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev4_1 :
    lm1LoB13bba_evBoxOk 4 ⟨21, 22, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev4_2 :
    lm1LoB13bba_evBoxOk 4 ⟨22, 23, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev4_3 :
    lm1LoB13bba_evBoxOk 4 ⟨46, 47, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev4_4 :
    lm1LoB13bba_evBoxOk 4 ⟨47, 48, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev4_5 :
    lm1LoB13bba_evBoxOk 4 ⟨48, 49, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev4_6 :
    lm1LoB13bba_evBoxOk 4 ⟨49, 50, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev4_7 :
    lm1LoB13bba_evBoxOk 4 ⟨50, 51, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev4_8 :
    lm1LoB13bba_evBoxOk 4 ⟨51, 52, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev4_9 :
    lm1LoB13bba_evBoxOk 4 ⟨52, 53, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev4_10 :
    lm1LoB13bba_evBoxOk 4 ⟨53, 55, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev4_11 :
    lm1LoB13bba_evBoxOk 4 ⟨55, 57, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev4_12 :
    lm1LoB13bba_evBoxOk 4 ⟨57, 59, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev4_13 :
    lm1LoB13bba_evBoxOk 4 ⟨59, 61, 8, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev4_14 :
    lm1LoB13bba_evBoxOk 4 ⟨61, 65, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev4_15 :
    lm1LoB13bba_evBoxOk 4 ⟨65, 69, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev4_16 :
    lm1LoB13bba_evBoxOk 4 ⟨69, 73, 8, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev4_17 :
    lm1LoB13bba_evBoxOk 4 ⟨73, 77, 8, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev4_18 :
    lm1LoB13bba_evBoxOk 4 ⟨77, 81, 8, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev4_19 :
    lm1LoB13bba_evBoxOk 4 ⟨81, 89, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev4_20 :
    lm1LoB13bba_evBoxOk 4 ⟨89, 97, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev4_21 :
    lm1LoB13bba_evBoxOk 4 ⟨97, 105, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev4_22 :
    lm1LoB13bba_evBoxOk 4 ⟨105, 113, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev4_23 :
    lm1LoB13bba_evBoxOk 4 ⟨113, 121, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev4_24 :
    lm1LoB13bba_evBoxOk 4 ⟨121, 129, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev4_25 :
    lm1LoB13bba_evBoxOk 4 ⟨129, 145, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev4_26 :
    lm1LoB13bba_evBoxOk 4 ⟨145, 160, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB13bba_m11 lm1LoB13bba_m12 lm1LoB13bba_m22
      lm1LoB13bba_m11Col lm1LoB13bba_m12Col lm1LoB13bba_m22Col
      lm1LoB13bba_hsI lm1LoB13bba_hσI lm1LoB13bba_heI
      4 20 1 5 1 lm1LoB13bba_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev4_26 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1LoB13bba_ev6_0 :
    lm1LoB13bba_evBoxOk 6 ⟨28, 29, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev6_1 :
    lm1LoB13bba_evBoxOk 6 ⟨29, 30, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev6_2 :
    lm1LoB13bba_evBoxOk 6 ⟨15, 16, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev6_3 :
    lm1LoB13bba_evBoxOk 6 ⟨16, 17, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev6_4 :
    lm1LoB13bba_evBoxOk 6 ⟨17, 18, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev6_5 :
    lm1LoB13bba_evBoxOk 6 ⟨18, 19, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev6_6 :
    lm1LoB13bba_evBoxOk 6 ⟨19, 20, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev6_7 :
    lm1LoB13bba_evBoxOk 6 ⟨20, 21, 2, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev6_8 :
    lm1LoB13bba_evBoxOk 6 ⟨21, 23, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev6_9 :
    lm1LoB13bba_evBoxOk 6 ⟨23, 25, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev6_10 :
    lm1LoB13bba_evBoxOk 6 ⟨25, 27, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev6_11 :
    lm1LoB13bba_evBoxOk 6 ⟨27, 29, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev6_12 :
    lm1LoB13bba_evBoxOk 6 ⟨29, 31, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev6_13 :
    lm1LoB13bba_evBoxOk 6 ⟨31, 33, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev6_14 :
    lm1LoB13bba_evBoxOk 6 ⟨33, 37, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev6_15 :
    lm1LoB13bba_evBoxOk 6 ⟨37, 40, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB13bba_m11 lm1LoB13bba_m12 lm1LoB13bba_m22
      lm1LoB13bba_m11Col lm1LoB13bba_m12Col lm1LoB13bba_m22Col
      lm1LoB13bba_hsI lm1LoB13bba_hσI lm1LoB13bba_heI
      6 20 1 7 1 lm1LoB13bba_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev6_15 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1LoB13bba_ev8_0 :
    lm1LoB13bba_evBoxOk 8 ⟨18, 19, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev8_1 :
    lm1LoB13bba_evBoxOk 8 ⟨19, 20, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev8_2 :
    lm1LoB13bba_evBoxOk 8 ⟨20, 21, 2, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev8_3 :
    lm1LoB13bba_evBoxOk 8 ⟨21, 23, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev8_4 :
    lm1LoB13bba_evBoxOk 8 ⟨23, 25, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev8_5 :
    lm1LoB13bba_evBoxOk 8 ⟨25, 27, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev8_6 :
    lm1LoB13bba_evBoxOk 8 ⟨27, 29, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev8_7 :
    lm1LoB13bba_evBoxOk 8 ⟨29, 31, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev8_8 :
    lm1LoB13bba_evBoxOk 8 ⟨31, 33, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev8_9 :
    lm1LoB13bba_evBoxOk 8 ⟨33, 37, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev8_10 :
    lm1LoB13bba_evBoxOk 8 ⟨37, 40, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev8_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB13bba_m11 lm1LoB13bba_m12 lm1LoB13bba_m22
      lm1LoB13bba_m11Col lm1LoB13bba_m12Col lm1LoB13bba_m22Col
      lm1LoB13bba_hsI lm1LoB13bba_hσI lm1LoB13bba_heI
      8 20 1 9 1 lm1LoB13bba_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev8_10 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1LoB13bba_ev10_0 :
    lm1LoB13bba_evBoxOk 10 ⟨22, 23, 2, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev10_1 :
    lm1LoB13bba_evBoxOk 10 ⟨23, 25, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev10_2 :
    lm1LoB13bba_evBoxOk 10 ⟨25, 27, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev10_3 :
    lm1LoB13bba_evBoxOk 10 ⟨27, 29, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev10_4 :
    lm1LoB13bba_evBoxOk 10 ⟨29, 31, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev10_5 :
    lm1LoB13bba_evBoxOk 10 ⟨31, 33, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev10_6 :
    lm1LoB13bba_evBoxOk 10 ⟨33, 37, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev10_7 :
    lm1LoB13bba_evBoxOk 10 ⟨37, 40, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev10_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB13bba_m11 lm1LoB13bba_m12 lm1LoB13bba_m22
      lm1LoB13bba_m11Col lm1LoB13bba_m12Col lm1LoB13bba_m22Col
      lm1LoB13bba_hsI lm1LoB13bba_hσI lm1LoB13bba_heI
      10 20 1 11 1 lm1LoB13bba_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev10_7 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1LoB13bba_ev12_0 :
    lm1LoB13bba_evBoxOk 12 ⟨13, 14, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev12_1 :
    lm1LoB13bba_evBoxOk 12 ⟨14, 15, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev12_2 :
    lm1LoB13bba_evBoxOk 12 ⟨15, 16, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev12_3 :
    lm1LoB13bba_evBoxOk 12 ⟨16, 17, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev12_4 :
    lm1LoB13bba_evBoxOk 12 ⟨17, 19, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev12_5 :
    lm1LoB13bba_evBoxOk 12 ⟨19, 20, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev12_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB13bba_m11 lm1LoB13bba_m12 lm1LoB13bba_m22
      lm1LoB13bba_m11Col lm1LoB13bba_m12Col lm1LoB13bba_m22Col
      lm1LoB13bba_hsI lm1LoB13bba_hσI lm1LoB13bba_heI
      12 20 1 13 1 lm1LoB13bba_ev12_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev12_5 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1LoB13bba_ev14_0 :
    lm1LoB13bba_evBoxOk 14 ⟨15, 16, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev14_1 :
    lm1LoB13bba_evBoxOk 14 ⟨16, 17, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev14_2 :
    lm1LoB13bba_evBoxOk 14 ⟨17, 18, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev14_3 :
    lm1LoB13bba_evBoxOk 14 ⟨18, 20, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev14_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB13bba_m11 lm1LoB13bba_m12 lm1LoB13bba_m22
      lm1LoB13bba_m11Col lm1LoB13bba_m12Col lm1LoB13bba_m22Col
      lm1LoB13bba_hsI lm1LoB13bba_hσI lm1LoB13bba_heI
      14 20 1 15 1 lm1LoB13bba_ev14_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev14_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev14_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev14_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev14_3 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1LoB13bba_ev16_0 :
    lm1LoB13bba_evBoxOk 16 ⟨17, 18, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev16_1 :
    lm1LoB13bba_evBoxOk 16 ⟨18, 20, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev16_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB13bba_m11 lm1LoB13bba_m12 lm1LoB13bba_m22
      lm1LoB13bba_m11Col lm1LoB13bba_m12Col lm1LoB13bba_m22Col
      lm1LoB13bba_hsI lm1LoB13bba_hσI lm1LoB13bba_heI
      16 20 1 17 1 lm1LoB13bba_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev16_1 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1LoB13bba_ev18_0 :
    lm1LoB13bba_evBoxOk 18 ⟨19, 20, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev18_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB13bba_m11 lm1LoB13bba_m12 lm1LoB13bba_m22
      lm1LoB13bba_m11Col lm1LoB13bba_m12Col lm1LoB13bba_m22Col
      lm1LoB13bba_hsI lm1LoB13bba_hσI lm1LoB13bba_heI
      18 20 1 19 1 lm1LoB13bba_ev18_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev18_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem lm1LoB13bba_even_ok :
    checkEvenContinuumFast s20_scale 7 s20_sqrt2I
      lm1LoB13bba_m11 lm1LoB13bba_m12 lm1LoB13bba_m22
      lm1LoB13bba_m11Col lm1LoB13bba_m12Col lm1LoB13bba_m22Col
      1009 1012 1750 1775 2000
      20 1 lm1LoB13bba_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact lm1LoB13bba_ev0_ok
  | 1 => exact lm1LoB13bba_ev2_ok
  | 2 => exact lm1LoB13bba_ev4_ok
  | 3 => exact lm1LoB13bba_ev6_ok
  | 4 => exact lm1LoB13bba_ev8_ok
  | 5 => exact lm1LoB13bba_ev10_ok
  | 6 => exact lm1LoB13bba_ev12_ok
  | 7 => exact lm1LoB13bba_ev14_ok
  | 8 => exact lm1LoB13bba_ev16_ok
  | 9 => exact lm1LoB13bba_ev18_ok
  | _ + 10 => simp [lm1LoB13bba_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
