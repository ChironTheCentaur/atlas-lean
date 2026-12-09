/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB01aCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB01aEven0

/-!
# Mixed Even Continuum (Final) for `[0.5060, 0.5090] x [0.7500, 0.7750]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..18]` for `lm3LoB01a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3LoB01a_ev4_0 :
    lm3LoB01a_evBoxOk 4 ⟨20, 21, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev4_1 :
    lm3LoB01a_evBoxOk 4 ⟨21, 22, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev4_2 :
    lm3LoB01a_evBoxOk 4 ⟨22, 23, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev4_3 :
    lm3LoB01a_evBoxOk 4 ⟨23, 24, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev4_4 :
    lm3LoB01a_evBoxOk 4 ⟨24, 25, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev4_5 :
    lm3LoB01a_evBoxOk 4 ⟨25, 26, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev4_6 :
    lm3LoB01a_evBoxOk 4 ⟨26, 27, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev4_7 :
    lm3LoB01a_evBoxOk 4 ⟨27, 28, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev4_8 :
    lm3LoB01a_evBoxOk 4 ⟨28, 29, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev4_9 :
    lm3LoB01a_evBoxOk 4 ⟨29, 31, 4, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev4_10 :
    lm3LoB01a_evBoxOk 4 ⟨31, 33, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev4_11 :
    lm3LoB01a_evBoxOk 4 ⟨33, 35, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev4_12 :
    lm3LoB01a_evBoxOk 4 ⟨35, 37, 4, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev4_13 :
    lm3LoB01a_evBoxOk 4 ⟨37, 39, 4, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev4_14 :
    lm3LoB01a_evBoxOk 4 ⟨39, 41, 4, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev4_15 :
    lm3LoB01a_evBoxOk 4 ⟨41, 43, 4, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev4_16 :
    lm3LoB01a_evBoxOk 4 ⟨43, 45, 4, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev4_17 :
    lm3LoB01a_evBoxOk 4 ⟨45, 49, 4, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev4_18 :
    lm3LoB01a_evBoxOk 4 ⟨49, 53, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev4_19 :
    lm3LoB01a_evBoxOk 4 ⟨53, 57, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev4_20 :
    lm3LoB01a_evBoxOk 4 ⟨57, 61, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev4_21 :
    lm3LoB01a_evBoxOk 4 ⟨61, 65, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev4_22 :
    lm3LoB01a_evBoxOk 4 ⟨65, 69, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev4_23 :
    lm3LoB01a_evBoxOk 4 ⟨69, 73, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev4_24 :
    lm3LoB01a_evBoxOk 4 ⟨146, 153, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev4_25 :
    lm3LoB01a_evBoxOk 4 ⟨153, 160, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB01a_m11 lm3LoB01a_m12 lm3LoB01a_m22
      lm3LoB01a_m11Col lm3LoB01a_m12Col lm3LoB01a_m22Col
      lm3LoB01a_hsI lm3LoB01a_hσI lm3LoB01a_heI
      4 20 1 5 1 lm3LoB01a_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev4_25 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoB01a_ev6_0 :
    lm3LoB01a_evBoxOk 6 ⟨28, 29, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev6_1 :
    lm3LoB01a_evBoxOk 6 ⟨29, 30, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev6_2 :
    lm3LoB01a_evBoxOk 6 ⟨15, 16, 2, 7, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev6_3 :
    lm3LoB01a_evBoxOk 6 ⟨16, 17, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev6_4 :
    lm3LoB01a_evBoxOk 6 ⟨17, 18, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev6_5 :
    lm3LoB01a_evBoxOk 6 ⟨18, 19, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev6_6 :
    lm3LoB01a_evBoxOk 6 ⟨19, 20, 2, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev6_7 :
    lm3LoB01a_evBoxOk 6 ⟨20, 21, 2, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev6_8 :
    lm3LoB01a_evBoxOk 6 ⟨21, 22, 2, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev6_9 :
    lm3LoB01a_evBoxOk 6 ⟨22, 23, 2, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev6_10 :
    lm3LoB01a_evBoxOk 6 ⟨23, 24, 2, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev6_11 :
    lm3LoB01a_evBoxOk 6 ⟨12, 13, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev6_12 :
    lm3LoB01a_evBoxOk 6 ⟨13, 14, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev6_13 :
    lm3LoB01a_evBoxOk 6 ⟨14, 15, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev6_14 :
    lm3LoB01a_evBoxOk 6 ⟨15, 16, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev6_15 :
    lm3LoB01a_evBoxOk 6 ⟨16, 17, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev6_16 :
    lm3LoB01a_evBoxOk 6 ⟨17, 18, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev6_17 :
    lm3LoB01a_evBoxOk 6 ⟨18, 19, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev6_18 :
    lm3LoB01a_evBoxOk 6 ⟨19, 20, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB01a_m11 lm3LoB01a_m12 lm3LoB01a_m22
      lm3LoB01a_m11Col lm3LoB01a_m12Col lm3LoB01a_m22Col
      lm3LoB01a_hsI lm3LoB01a_hσI lm3LoB01a_heI
      6 20 1 7 1 lm3LoB01a_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev6_18 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoB01a_ev8_0 :
    lm3LoB01a_evBoxOk 8 ⟨18, 19, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev8_1 :
    lm3LoB01a_evBoxOk 8 ⟨19, 20, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev8_2 :
    lm3LoB01a_evBoxOk 8 ⟨20, 21, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev8_3 :
    lm3LoB01a_evBoxOk 8 ⟨21, 22, 2, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev8_4 :
    lm3LoB01a_evBoxOk 8 ⟨22, 23, 2, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev8_5 :
    lm3LoB01a_evBoxOk 8 ⟨23, 24, 2, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev8_6 :
    lm3LoB01a_evBoxOk 8 ⟨12, 13, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev8_7 :
    lm3LoB01a_evBoxOk 8 ⟨13, 14, 1, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev8_8 :
    lm3LoB01a_evBoxOk 8 ⟨14, 15, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev8_9 :
    lm3LoB01a_evBoxOk 8 ⟨15, 16, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev8_10 :
    lm3LoB01a_evBoxOk 8 ⟨16, 17, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev8_11 :
    lm3LoB01a_evBoxOk 8 ⟨17, 18, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev8_12 :
    lm3LoB01a_evBoxOk 8 ⟨18, 19, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev8_13 :
    lm3LoB01a_evBoxOk 8 ⟨19, 20, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev8_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB01a_m11 lm3LoB01a_m12 lm3LoB01a_m22
      lm3LoB01a_m11Col lm3LoB01a_m12Col lm3LoB01a_m22Col
      lm3LoB01a_hsI lm3LoB01a_hσI lm3LoB01a_heI
      8 20 1 9 1 lm3LoB01a_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev8_13 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoB01a_ev10_0 :
    lm3LoB01a_evBoxOk 10 ⟨22, 23, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev10_1 :
    lm3LoB01a_evBoxOk 10 ⟨23, 24, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev10_2 :
    lm3LoB01a_evBoxOk 10 ⟨24, 25, 2, 4, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev10_3 :
    lm3LoB01a_evBoxOk 10 ⟨25, 27, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev10_4 :
    lm3LoB01a_evBoxOk 10 ⟨27, 29, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev10_5 :
    lm3LoB01a_evBoxOk 10 ⟨29, 31, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev10_6 :
    lm3LoB01a_evBoxOk 10 ⟨31, 33, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev10_7 :
    lm3LoB01a_evBoxOk 10 ⟨33, 35, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev10_8 :
    lm3LoB01a_evBoxOk 10 ⟨35, 37, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev10_9 :
    lm3LoB01a_evBoxOk 10 ⟨37, 40, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev10_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB01a_m11 lm3LoB01a_m12 lm3LoB01a_m22
      lm3LoB01a_m11Col lm3LoB01a_m12Col lm3LoB01a_m22Col
      lm3LoB01a_hsI lm3LoB01a_hσI lm3LoB01a_heI
      10 20 1 11 1 lm3LoB01a_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev10_9 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoB01a_ev12_0 :
    lm3LoB01a_evBoxOk 12 ⟨26, 27, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev12_1 :
    lm3LoB01a_evBoxOk 12 ⟨27, 29, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev12_2 :
    lm3LoB01a_evBoxOk 12 ⟨29, 31, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev12_3 :
    lm3LoB01a_evBoxOk 12 ⟨31, 33, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev12_4 :
    lm3LoB01a_evBoxOk 12 ⟨33, 35, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev12_5 :
    lm3LoB01a_evBoxOk 12 ⟨35, 37, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev12_6 :
    lm3LoB01a_evBoxOk 12 ⟨37, 40, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev12_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB01a_m11 lm3LoB01a_m12 lm3LoB01a_m22
      lm3LoB01a_m11Col lm3LoB01a_m12Col lm3LoB01a_m22Col
      lm3LoB01a_hsI lm3LoB01a_hσI lm3LoB01a_heI
      12 20 1 13 1 lm3LoB01a_ev12_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev12_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev12_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoB01a_ev14_0 :
    lm3LoB01a_evBoxOk 14 ⟨30, 31, 2, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev14_1 :
    lm3LoB01a_evBoxOk 14 ⟨31, 33, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev14_2 :
    lm3LoB01a_evBoxOk 14 ⟨33, 35, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev14_3 :
    lm3LoB01a_evBoxOk 14 ⟨35, 37, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev14_4 :
    lm3LoB01a_evBoxOk 14 ⟨37, 40, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev14_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB01a_m11 lm3LoB01a_m12 lm3LoB01a_m22
      lm3LoB01a_m11Col lm3LoB01a_m12Col lm3LoB01a_m22Col
      lm3LoB01a_hsI lm3LoB01a_hσI lm3LoB01a_heI
      14 20 1 15 1 lm3LoB01a_ev14_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev14_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev14_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev14_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev14_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev14_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoB01a_ev16_0 :
    lm3LoB01a_evBoxOk 16 ⟨17, 18, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev16_1 :
    lm3LoB01a_evBoxOk 16 ⟨18, 19, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev16_2 :
    lm3LoB01a_evBoxOk 16 ⟨19, 20, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev16_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB01a_m11 lm3LoB01a_m12 lm3LoB01a_m22
      lm3LoB01a_m11Col lm3LoB01a_m12Col lm3LoB01a_m22Col
      lm3LoB01a_hsI lm3LoB01a_hσI lm3LoB01a_heI
      16 20 1 17 1 lm3LoB01a_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev16_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev16_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoB01a_ev18_0 :
    lm3LoB01a_evBoxOk 18 ⟨19, 20, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB01a_ev18_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB01a_m11 lm3LoB01a_m12 lm3LoB01a_m22
      lm3LoB01a_m11Col lm3LoB01a_m12Col lm3LoB01a_m22Col
      lm3LoB01a_hsI lm3LoB01a_hσI lm3LoB01a_heI
      18 20 1 19 1 lm3LoB01a_ev18_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB01a_ev18_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem lm3LoB01a_even_ok :
    checkEvenContinuumFast s20_scale 7 s20_sqrt2I
      lm3LoB01a_m11 lm3LoB01a_m12 lm3LoB01a_m22
      lm3LoB01a_m11Col lm3LoB01a_m12Col lm3LoB01a_m22Col
      506 509 750 775 1000
      20 1 lm3LoB01a_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact lm3LoB01a_ev0_ok
  | 1 => exact lm3LoB01a_ev2_ok
  | 2 => exact lm3LoB01a_ev4_ok
  | 3 => exact lm3LoB01a_ev6_ok
  | 4 => exact lm3LoB01a_ev8_ok
  | 5 => exact lm3LoB01a_ev10_ok
  | 6 => exact lm3LoB01a_ev12_ok
  | 7 => exact lm3LoB01a_ev14_ok
  | 8 => exact lm3LoB01a_ev16_ok
  | 9 => exact lm3LoB01a_ev18_ok
  | _ + 10 => simp [lm3LoB01a_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
