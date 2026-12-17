/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAS00aCore

/-!
# Mixed Even Continuum (Final) for `[0.5120, 0.5145] x [0.5050, 0.5085]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..14]` for `lm6LoAS00a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6LoAS00a_ev0_0 :
    lm6LoAS00a_evBoxOk 0 ⟨12, 13, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev0_1 :
    lm6LoAS00a_evBoxOk 0 ⟨13, 14, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev0_2 :
    lm6LoAS00a_evBoxOk 0 ⟨14, 15, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev0_3 :
    lm6LoAS00a_evBoxOk 0 ⟨15, 16, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev0_4 :
    lm6LoAS00a_evBoxOk 0 ⟨16, 17, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev0_5 :
    lm6LoAS00a_evBoxOk 0 ⟨17, 18, 4, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev0_6 :
    lm6LoAS00a_evBoxOk 0 ⟨9, 10, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev0_7 :
    lm6LoAS00a_evBoxOk 0 ⟨10, 11, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev0_8 :
    lm6LoAS00a_evBoxOk 0 ⟨11, 12, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev0_9 :
    lm6LoAS00a_evBoxOk 0 ⟨12, 13, 2, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev0_10 :
    lm6LoAS00a_evBoxOk 0 ⟨13, 14, 2, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev0_11 :
    lm6LoAS00a_evBoxOk 0 ⟨7, 8, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev0_12 :
    lm6LoAS00a_evBoxOk 0 ⟨8, 9, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev0_13 :
    lm6LoAS00a_evBoxOk 0 ⟨9, 10, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev0_14 :
    lm6LoAS00a_evBoxOk 0 ⟨10, 11, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev0_15 :
    lm6LoAS00a_evBoxOk 0 ⟨11, 12, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev0_16 :
    lm6LoAS00a_evBoxOk 0 ⟨12, 14, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev0_17 :
    lm6LoAS00a_evBoxOk 0 ⟨14, 16, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev0_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAS00a_m11 lm6LoAS00a_m12 lm6LoAS00a_m22
      lm6LoAS00a_m11Col lm6LoAS00a_m12Col lm6LoAS00a_m22Col
      lm6LoAS00a_hsI lm6LoAS00a_hσI lm6LoAS00a_heI
      0 16 1 3 1 lm6LoAS00a_ev0_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev0_17 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoAS00a_ev2_0 :
    lm6LoAS00a_evBoxOk 2 ⟨48, 49, 16, 7, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev2_1 :
    lm6LoAS00a_evBoxOk 2 ⟨49, 51, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev2_2 :
    lm6LoAS00a_evBoxOk 2 ⟨51, 53, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev2_3 :
    lm6LoAS00a_evBoxOk 2 ⟨53, 57, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev2_4 :
    lm6LoAS00a_evBoxOk 2 ⟨57, 61, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev2_5 :
    lm6LoAS00a_evBoxOk 2 ⟨61, 65, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev2_6 :
    lm6LoAS00a_evBoxOk 2 ⟨65, 69, 16, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev2_7 :
    lm6LoAS00a_evBoxOk 2 ⟨69, 73, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev2_8 :
    lm6LoAS00a_evBoxOk 2 ⟨73, 81, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev2_9 :
    lm6LoAS00a_evBoxOk 2 ⟨81, 89, 16, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev2_10 :
    lm6LoAS00a_evBoxOk 2 ⟨89, 97, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev2_11 :
    lm6LoAS00a_evBoxOk 2 ⟨97, 105, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev2_12 :
    lm6LoAS00a_evBoxOk 2 ⟨105, 113, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev2_13 :
    lm6LoAS00a_evBoxOk 2 ⟨113, 121, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev2_14 :
    lm6LoAS00a_evBoxOk 2 ⟨121, 137, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev2_15 :
    lm6LoAS00a_evBoxOk 2 ⟨137, 153, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev2_16 :
    lm6LoAS00a_evBoxOk 2 ⟨153, 169, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev2_17 :
    lm6LoAS00a_evBoxOk 2 ⟨169, 185, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev2_18 :
    lm6LoAS00a_evBoxOk 2 ⟨185, 201, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev2_19 :
    lm6LoAS00a_evBoxOk 2 ⟨201, 233, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev2_20 :
    lm6LoAS00a_evBoxOk 2 ⟨233, 256, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAS00a_m11 lm6LoAS00a_m12 lm6LoAS00a_m22
      lm6LoAS00a_m11Col lm6LoAS00a_m12Col lm6LoAS00a_m22Col
      lm6LoAS00a_hsI lm6LoAS00a_hσI lm6LoAS00a_heI
      2 16 1 3 1 lm6LoAS00a_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev2_20 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoAS00a_ev4_0 :
    lm6LoAS00a_evBoxOk 4 ⟨40, 41, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev4_1 :
    lm6LoAS00a_evBoxOk 4 ⟨41, 43, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev4_2 :
    lm6LoAS00a_evBoxOk 4 ⟨43, 45, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev4_3 :
    lm6LoAS00a_evBoxOk 4 ⟨45, 49, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev4_4 :
    lm6LoAS00a_evBoxOk 4 ⟨49, 53, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev4_5 :
    lm6LoAS00a_evBoxOk 4 ⟨53, 57, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev4_6 :
    lm6LoAS00a_evBoxOk 4 ⟨57, 61, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev4_7 :
    lm6LoAS00a_evBoxOk 4 ⟨61, 69, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev4_8 :
    lm6LoAS00a_evBoxOk 4 ⟨69, 77, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev4_9 :
    lm6LoAS00a_evBoxOk 4 ⟨77, 85, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev4_10 :
    lm6LoAS00a_evBoxOk 4 ⟨85, 93, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev4_11 :
    lm6LoAS00a_evBoxOk 4 ⟨93, 101, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev4_12 :
    lm6LoAS00a_evBoxOk 4 ⟨101, 117, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev4_13 :
    lm6LoAS00a_evBoxOk 4 ⟨117, 128, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAS00a_m11 lm6LoAS00a_m12 lm6LoAS00a_m22
      lm6LoAS00a_m11Col lm6LoAS00a_m12Col lm6LoAS00a_m22Col
      lm6LoAS00a_hsI lm6LoAS00a_hσI lm6LoAS00a_heI
      4 16 1 5 1 lm6LoAS00a_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev4_13 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoAS00a_ev6_0 :
    lm6LoAS00a_evBoxOk 6 ⟨14, 15, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev6_1 :
    lm6LoAS00a_evBoxOk 6 ⟨15, 16, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev6_2 :
    lm6LoAS00a_evBoxOk 6 ⟨16, 17, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev6_3 :
    lm6LoAS00a_evBoxOk 6 ⟨17, 19, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev6_4 :
    lm6LoAS00a_evBoxOk 6 ⟨19, 21, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev6_5 :
    lm6LoAS00a_evBoxOk 6 ⟨21, 23, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev6_6 :
    lm6LoAS00a_evBoxOk 6 ⟨23, 25, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev6_7 :
    lm6LoAS00a_evBoxOk 6 ⟨25, 27, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev6_8 :
    lm6LoAS00a_evBoxOk 6 ⟨27, 31, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev6_9 :
    lm6LoAS00a_evBoxOk 6 ⟨31, 32, 2, 1, 0, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAS00a_m11 lm6LoAS00a_m12 lm6LoAS00a_m22
      lm6LoAS00a_m11Col lm6LoAS00a_m12Col lm6LoAS00a_m22Col
      lm6LoAS00a_hsI lm6LoAS00a_hσI lm6LoAS00a_heI
      6 16 1 7 1 lm6LoAS00a_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev6_9 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoAS00a_ev8_0 :
    lm6LoAS00a_evBoxOk 8 ⟨18, 19, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev8_1 :
    lm6LoAS00a_evBoxOk 8 ⟨19, 21, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev8_2 :
    lm6LoAS00a_evBoxOk 8 ⟨21, 23, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev8_3 :
    lm6LoAS00a_evBoxOk 8 ⟨23, 25, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev8_4 :
    lm6LoAS00a_evBoxOk 8 ⟨25, 27, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev8_5 :
    lm6LoAS00a_evBoxOk 8 ⟨27, 31, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev8_6 :
    lm6LoAS00a_evBoxOk 8 ⟨31, 32, 2, 1, 0, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev8_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAS00a_m11 lm6LoAS00a_m12 lm6LoAS00a_m22
      lm6LoAS00a_m11Col lm6LoAS00a_m12Col lm6LoAS00a_m22Col
      lm6LoAS00a_hsI lm6LoAS00a_hσI lm6LoAS00a_heI
      8 16 1 9 1 lm6LoAS00a_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev8_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoAS00a_ev10_0 :
    lm6LoAS00a_evBoxOk 10 ⟨22, 23, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev10_1 :
    lm6LoAS00a_evBoxOk 10 ⟨23, 25, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev10_2 :
    lm6LoAS00a_evBoxOk 10 ⟨25, 27, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev10_3 :
    lm6LoAS00a_evBoxOk 10 ⟨27, 29, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev10_4 :
    lm6LoAS00a_evBoxOk 10 ⟨29, 32, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev10_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAS00a_m11 lm6LoAS00a_m12 lm6LoAS00a_m22
      lm6LoAS00a_m11Col lm6LoAS00a_m12Col lm6LoAS00a_m22Col
      lm6LoAS00a_hsI lm6LoAS00a_hσI lm6LoAS00a_heI
      10 16 1 11 1 lm6LoAS00a_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev10_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoAS00a_ev12_0 :
    lm6LoAS00a_evBoxOk 12 ⟨13, 14, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev12_1 :
    lm6LoAS00a_evBoxOk 12 ⟨14, 16, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev12_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAS00a_m11 lm6LoAS00a_m12 lm6LoAS00a_m22
      lm6LoAS00a_m11Col lm6LoAS00a_m12Col lm6LoAS00a_m22Col
      lm6LoAS00a_hsI lm6LoAS00a_hσI lm6LoAS00a_heI
      12 16 1 13 1 lm6LoAS00a_ev12_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev12_1 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoAS00a_ev14_0 :
    lm6LoAS00a_evBoxOk 14 ⟨15, 16, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoAS00a_ev14_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAS00a_m11 lm6LoAS00a_m12 lm6LoAS00a_m22
      lm6LoAS00a_m11Col lm6LoAS00a_m12Col lm6LoAS00a_m22Col
      lm6LoAS00a_hsI lm6LoAS00a_hσI lm6LoAS00a_heI
      14 16 1 15 1 lm6LoAS00a_ev14_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoAS00a_ev14_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem lm6LoAS00a_even_ok :
    checkEvenContinuumFast s20_scale 7 s20_sqrt2I
      lm6LoAS00a_m11 lm6LoAS00a_m12 lm6LoAS00a_m22
      lm6LoAS00a_m11Col lm6LoAS00a_m12Col lm6LoAS00a_m22Col
      1024 1029 1010 1017 2000
      16 1 lm6LoAS00a_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact lm6LoAS00a_ev0_ok
  | 1 => exact lm6LoAS00a_ev2_ok
  | 2 => exact lm6LoAS00a_ev4_ok
  | 3 => exact lm6LoAS00a_ev6_ok
  | 4 => exact lm6LoAS00a_ev8_ok
  | 5 => exact lm6LoAS00a_ev10_ok
  | 6 => exact lm6LoAS00a_ev12_ok
  | 7 => exact lm6LoAS00a_ev14_ok
  | _ + 8 => simp [lm6LoAS00a_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
