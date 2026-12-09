/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB13bbbCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB13bbbEven0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB13bbbEven1

/-!
# Mixed Even Continuum (Final) for `[0.5145, 0.5170] x [0.8938, 0.9000]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..18]` for `lm6LoB13bbb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6LoB13bbb_ev4_0 :
    lm6LoB13bbb_evBoxOk 4 ⟨20, 21, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev4_1 :
    lm6LoB13bbb_evBoxOk 4 ⟨21, 22, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev4_2 :
    lm6LoB13bbb_evBoxOk 4 ⟨44, 45, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev4_3 :
    lm6LoB13bbb_evBoxOk 4 ⟨45, 46, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev4_4 :
    lm6LoB13bbb_evBoxOk 4 ⟨46, 47, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev4_5 :
    lm6LoB13bbb_evBoxOk 4 ⟨47, 48, 8, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev4_6 :
    lm6LoB13bbb_evBoxOk 4 ⟨96, 97, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev4_7 :
    lm6LoB13bbb_evBoxOk 4 ⟨97, 98, 16, 7, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev4_8 :
    lm6LoB13bbb_evBoxOk 4 ⟨196, 197, 32, 7, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev4_9 :
    lm6LoB13bbb_evBoxOk 4 ⟨197, 198, 32, 7, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev4_10 :
    lm6LoB13bbb_evBoxOk 4 ⟨198, 199, 32, 7, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev4_11 :
    lm6LoB13bbb_evBoxOk 4 ⟨199, 201, 32, 7, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev4_12 :
    lm6LoB13bbb_evBoxOk 4 ⟨201, 203, 32, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev4_13 :
    lm6LoB13bbb_evBoxOk 4 ⟨203, 207, 32, 7, 6, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev4_14 :
    lm6LoB13bbb_evBoxOk 4 ⟨207, 211, 32, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev4_15 :
    lm6LoB13bbb_evBoxOk 4 ⟨211, 215, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev4_16 :
    lm6LoB13bbb_evBoxOk 4 ⟨215, 223, 32, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev4_17 :
    lm6LoB13bbb_evBoxOk 4 ⟨223, 231, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev4_18 :
    lm6LoB13bbb_evBoxOk 4 ⟨231, 239, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev4_19 :
    lm6LoB13bbb_evBoxOk 4 ⟨239, 247, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev4_20 :
    lm6LoB13bbb_evBoxOk 4 ⟨247, 255, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev4_21 :
    lm6LoB13bbb_evBoxOk 4 ⟨255, 271, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev4_22 :
    lm6LoB13bbb_evBoxOk 4 ⟨271, 287, 32, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev4_23 :
    lm6LoB13bbb_evBoxOk 4 ⟨287, 303, 32, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev4_24 :
    lm6LoB13bbb_evBoxOk 4 ⟨303, 319, 32, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev4_25 :
    lm6LoB13bbb_evBoxOk 4 ⟨319, 335, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev4_26 :
    lm6LoB13bbb_evBoxOk 4 ⟨335, 351, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev4_27 :
    lm6LoB13bbb_evBoxOk 4 ⟨351, 367, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev4_28 :
    lm6LoB13bbb_evBoxOk 4 ⟨367, 383, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev4_29 :
    lm6LoB13bbb_evBoxOk 4 ⟨383, 415, 32, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev4_30 :
    lm6LoB13bbb_evBoxOk 4 ⟨415, 447, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev4_31 :
    lm6LoB13bbb_evBoxOk 4 ⟨447, 479, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev4_32 :
    lm6LoB13bbb_evBoxOk 4 ⟨479, 511, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev4_33 :
    lm6LoB13bbb_evBoxOk 4 ⟨511, 543, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev4_34 :
    lm6LoB13bbb_evBoxOk 4 ⟨543, 575, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev4_35 :
    lm6LoB13bbb_evBoxOk 4 ⟨575, 607, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev4_36 :
    lm6LoB13bbb_evBoxOk 4 ⟨607, 640, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB13bbb_m11 lm6LoB13bbb_m12 lm6LoB13bbb_m22
      lm6LoB13bbb_m11Col lm6LoB13bbb_m12Col lm6LoB13bbb_m22Col
      lm6LoB13bbb_hsI lm6LoB13bbb_hσI lm6LoB13bbb_heI
      4 20 1 5 1 lm6LoB13bbb_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev4_36 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoB13bbb_ev6_0 :
    lm6LoB13bbb_evBoxOk 6 ⟨56, 57, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev6_1 :
    lm6LoB13bbb_evBoxOk 6 ⟨57, 59, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev6_2 :
    lm6LoB13bbb_evBoxOk 6 ⟨59, 61, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev6_3 :
    lm6LoB13bbb_evBoxOk 6 ⟨61, 63, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev6_4 :
    lm6LoB13bbb_evBoxOk 6 ⟨63, 65, 8, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev6_5 :
    lm6LoB13bbb_evBoxOk 6 ⟨65, 69, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev6_6 :
    lm6LoB13bbb_evBoxOk 6 ⟨69, 73, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev6_7 :
    lm6LoB13bbb_evBoxOk 6 ⟨73, 77, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev6_8 :
    lm6LoB13bbb_evBoxOk 6 ⟨77, 81, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev6_9 :
    lm6LoB13bbb_evBoxOk 6 ⟨81, 85, 8, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev6_10 :
    lm6LoB13bbb_evBoxOk 6 ⟨85, 89, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev6_11 :
    lm6LoB13bbb_evBoxOk 6 ⟨89, 93, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev6_12 :
    lm6LoB13bbb_evBoxOk 6 ⟨93, 97, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev6_13 :
    lm6LoB13bbb_evBoxOk 6 ⟨97, 105, 8, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev6_14 :
    lm6LoB13bbb_evBoxOk 6 ⟨105, 113, 8, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev6_15 :
    lm6LoB13bbb_evBoxOk 6 ⟨113, 121, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev6_16 :
    lm6LoB13bbb_evBoxOk 6 ⟨121, 129, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev6_17 :
    lm6LoB13bbb_evBoxOk 6 ⟨129, 137, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev6_18 :
    lm6LoB13bbb_evBoxOk 6 ⟨137, 145, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev6_19 :
    lm6LoB13bbb_evBoxOk 6 ⟨290, 305, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev6_20 :
    lm6LoB13bbb_evBoxOk 6 ⟨305, 320, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB13bbb_m11 lm6LoB13bbb_m12 lm6LoB13bbb_m22
      lm6LoB13bbb_m11Col lm6LoB13bbb_m12Col lm6LoB13bbb_m22Col
      lm6LoB13bbb_hsI lm6LoB13bbb_hσI lm6LoB13bbb_heI
      6 20 1 7 1 lm6LoB13bbb_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev6_20 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoB13bbb_ev8_0 :
    lm6LoB13bbb_evBoxOk 8 ⟨36, 37, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev8_1 :
    lm6LoB13bbb_evBoxOk 8 ⟨37, 39, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev8_2 :
    lm6LoB13bbb_evBoxOk 8 ⟨39, 41, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev8_3 :
    lm6LoB13bbb_evBoxOk 8 ⟨41, 43, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev8_4 :
    lm6LoB13bbb_evBoxOk 8 ⟨43, 45, 4, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev8_5 :
    lm6LoB13bbb_evBoxOk 8 ⟨45, 47, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev8_6 :
    lm6LoB13bbb_evBoxOk 8 ⟨47, 49, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev8_7 :
    lm6LoB13bbb_evBoxOk 8 ⟨49, 53, 4, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev8_8 :
    lm6LoB13bbb_evBoxOk 8 ⟨53, 57, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev8_9 :
    lm6LoB13bbb_evBoxOk 8 ⟨57, 61, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev8_10 :
    lm6LoB13bbb_evBoxOk 8 ⟨61, 65, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev8_11 :
    lm6LoB13bbb_evBoxOk 8 ⟨65, 69, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev8_12 :
    lm6LoB13bbb_evBoxOk 8 ⟨69, 73, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev8_13 :
    lm6LoB13bbb_evBoxOk 8 ⟨146, 153, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev8_14 :
    lm6LoB13bbb_evBoxOk 8 ⟨153, 160, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev8_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB13bbb_m11 lm6LoB13bbb_m12 lm6LoB13bbb_m22
      lm6LoB13bbb_m11Col lm6LoB13bbb_m12Col lm6LoB13bbb_m22Col
      lm6LoB13bbb_hsI lm6LoB13bbb_hσI lm6LoB13bbb_heI
      8 20 1 9 1 lm6LoB13bbb_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev8_14 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoB13bbb_ev10_0 :
    lm6LoB13bbb_evBoxOk 10 ⟨22, 23, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev10_1 :
    lm6LoB13bbb_evBoxOk 10 ⟨23, 24, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev10_2 :
    lm6LoB13bbb_evBoxOk 10 ⟨24, 25, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev10_3 :
    lm6LoB13bbb_evBoxOk 10 ⟨25, 27, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev10_4 :
    lm6LoB13bbb_evBoxOk 10 ⟨27, 29, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev10_5 :
    lm6LoB13bbb_evBoxOk 10 ⟨29, 31, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev10_6 :
    lm6LoB13bbb_evBoxOk 10 ⟨31, 33, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev10_7 :
    lm6LoB13bbb_evBoxOk 10 ⟨33, 35, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev10_8 :
    lm6LoB13bbb_evBoxOk 10 ⟨35, 37, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev10_9 :
    lm6LoB13bbb_evBoxOk 10 ⟨37, 40, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev10_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB13bbb_m11 lm6LoB13bbb_m12 lm6LoB13bbb_m22
      lm6LoB13bbb_m11Col lm6LoB13bbb_m12Col lm6LoB13bbb_m22Col
      lm6LoB13bbb_hsI lm6LoB13bbb_hσI lm6LoB13bbb_heI
      10 20 1 11 1 lm6LoB13bbb_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev10_9 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoB13bbb_ev12_0 :
    lm6LoB13bbb_evBoxOk 12 ⟨26, 27, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev12_1 :
    lm6LoB13bbb_evBoxOk 12 ⟨27, 29, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev12_2 :
    lm6LoB13bbb_evBoxOk 12 ⟨29, 31, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev12_3 :
    lm6LoB13bbb_evBoxOk 12 ⟨31, 33, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev12_4 :
    lm6LoB13bbb_evBoxOk 12 ⟨33, 35, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev12_5 :
    lm6LoB13bbb_evBoxOk 12 ⟨35, 37, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev12_6 :
    lm6LoB13bbb_evBoxOk 12 ⟨37, 40, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev12_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB13bbb_m11 lm6LoB13bbb_m12 lm6LoB13bbb_m22
      lm6LoB13bbb_m11Col lm6LoB13bbb_m12Col lm6LoB13bbb_m22Col
      lm6LoB13bbb_hsI lm6LoB13bbb_hσI lm6LoB13bbb_heI
      12 20 1 13 1 lm6LoB13bbb_ev12_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev12_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev12_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoB13bbb_ev14_0 :
    lm6LoB13bbb_evBoxOk 14 ⟨30, 31, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev14_1 :
    lm6LoB13bbb_evBoxOk 14 ⟨31, 33, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev14_2 :
    lm6LoB13bbb_evBoxOk 14 ⟨33, 35, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev14_3 :
    lm6LoB13bbb_evBoxOk 14 ⟨35, 37, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev14_4 :
    lm6LoB13bbb_evBoxOk 14 ⟨37, 40, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev14_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB13bbb_m11 lm6LoB13bbb_m12 lm6LoB13bbb_m22
      lm6LoB13bbb_m11Col lm6LoB13bbb_m12Col lm6LoB13bbb_m22Col
      lm6LoB13bbb_hsI lm6LoB13bbb_hσI lm6LoB13bbb_heI
      14 20 1 15 1 lm6LoB13bbb_ev14_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev14_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev14_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev14_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev14_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev14_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoB13bbb_ev16_0 :
    lm6LoB13bbb_evBoxOk 16 ⟨17, 18, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev16_1 :
    lm6LoB13bbb_evBoxOk 16 ⟨18, 19, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev16_2 :
    lm6LoB13bbb_evBoxOk 16 ⟨19, 20, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev16_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB13bbb_m11 lm6LoB13bbb_m12 lm6LoB13bbb_m22
      lm6LoB13bbb_m11Col lm6LoB13bbb_m12Col lm6LoB13bbb_m22Col
      lm6LoB13bbb_hsI lm6LoB13bbb_hσI lm6LoB13bbb_heI
      16 20 1 17 1 lm6LoB13bbb_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev16_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev16_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoB13bbb_ev18_0 :
    lm6LoB13bbb_evBoxOk 18 ⟨19, 20, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB13bbb_ev18_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB13bbb_m11 lm6LoB13bbb_m12 lm6LoB13bbb_m22
      lm6LoB13bbb_m11Col lm6LoB13bbb_m12Col lm6LoB13bbb_m22Col
      lm6LoB13bbb_hsI lm6LoB13bbb_hσI lm6LoB13bbb_heI
      18 20 1 19 1 lm6LoB13bbb_ev18_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB13bbb_ev18_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem lm6LoB13bbb_even_ok :
    checkEvenContinuumFast s20_scale 7 s20_sqrt2I
      lm6LoB13bbb_m11 lm6LoB13bbb_m12 lm6LoB13bbb_m22
      lm6LoB13bbb_m11Col lm6LoB13bbb_m12Col lm6LoB13bbb_m22Col
      2058 2068 3575 3600 4000
      20 1 lm6LoB13bbb_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact lm6LoB13bbb_ev0_ok
  | 1 => exact lm6LoB13bbb_ev2_ok
  | 2 => exact lm6LoB13bbb_ev4_ok
  | 3 => exact lm6LoB13bbb_ev6_ok
  | 4 => exact lm6LoB13bbb_ev8_ok
  | 5 => exact lm6LoB13bbb_ev10_ok
  | 6 => exact lm6LoB13bbb_ev12_ok
  | 7 => exact lm6LoB13bbb_ev14_ok
  | 8 => exact lm6LoB13bbb_ev16_ok
  | 9 => exact lm6LoB13bbb_ev18_ok
  | _ + 10 => simp [lm6LoB13bbb_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
