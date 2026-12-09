/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13abCore

/-!
# Mixed Even Continuum Chunk 2 for `[0.5030, 0.5045] x [1.05625, 1.0900]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..6]` for `lm1Hi13ab` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi13ab_ev4_0 :
    lm1Hi13ab_evBoxOk 4 ⟨80, 81, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_1 :
    lm1Hi13ab_evBoxOk 4 ⟨81, 82, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_2 :
    lm1Hi13ab_evBoxOk 4 ⟨82, 83, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_3 :
    lm1Hi13ab_evBoxOk 4 ⟨83, 84, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_4 :
    lm1Hi13ab_evBoxOk 4 ⟨42, 43, 8, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_5 :
    lm1Hi13ab_evBoxOk 4 ⟨43, 44, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_6 :
    lm1Hi13ab_evBoxOk 4 ⟨44, 45, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_7 :
    lm1Hi13ab_evBoxOk 4 ⟨45, 46, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_8 :
    lm1Hi13ab_evBoxOk 4 ⟨46, 47, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_9 :
    lm1Hi13ab_evBoxOk 4 ⟨47, 48, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_10 :
    lm1Hi13ab_evBoxOk 4 ⟨48, 49, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_11 :
    lm1Hi13ab_evBoxOk 4 ⟨49, 50, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_12 :
    lm1Hi13ab_evBoxOk 4 ⟨50, 51, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_13 :
    lm1Hi13ab_evBoxOk 4 ⟨51, 52, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_14 :
    lm1Hi13ab_evBoxOk 4 ⟨52, 53, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_15 :
    lm1Hi13ab_evBoxOk 4 ⟨53, 54, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_16 :
    lm1Hi13ab_evBoxOk 4 ⟨54, 55, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_17 :
    lm1Hi13ab_evBoxOk 4 ⟨55, 56, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_18 :
    lm1Hi13ab_evBoxOk 4 ⟨56, 57, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_19 :
    lm1Hi13ab_evBoxOk 4 ⟨57, 58, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_20 :
    lm1Hi13ab_evBoxOk 4 ⟨29, 30, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_21 :
    lm1Hi13ab_evBoxOk 4 ⟨30, 31, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_22 :
    lm1Hi13ab_evBoxOk 4 ⟨31, 32, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_23 :
    lm1Hi13ab_evBoxOk 4 ⟨32, 33, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_24 :
    lm1Hi13ab_evBoxOk 4 ⟨33, 34, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_25 :
    lm1Hi13ab_evBoxOk 4 ⟨34, 35, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_26 :
    lm1Hi13ab_evBoxOk 4 ⟨35, 36, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_27 :
    lm1Hi13ab_evBoxOk 4 ⟨36, 37, 4, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_28 :
    lm1Hi13ab_evBoxOk 4 ⟨37, 39, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_29 :
    lm1Hi13ab_evBoxOk 4 ⟨39, 41, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_30 :
    lm1Hi13ab_evBoxOk 4 ⟨41, 43, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_31 :
    lm1Hi13ab_evBoxOk 4 ⟨43, 45, 4, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_32 :
    lm1Hi13ab_evBoxOk 4 ⟨45, 47, 4, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_33 :
    lm1Hi13ab_evBoxOk 4 ⟨47, 49, 4, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_34 :
    lm1Hi13ab_evBoxOk 4 ⟨49, 51, 4, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_35 :
    lm1Hi13ab_evBoxOk 4 ⟨51, 55, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_36 :
    lm1Hi13ab_evBoxOk 4 ⟨55, 59, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_37 :
    lm1Hi13ab_evBoxOk 4 ⟨59, 63, 4, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_38 :
    lm1Hi13ab_evBoxOk 4 ⟨63, 67, 4, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_39 :
    lm1Hi13ab_evBoxOk 4 ⟨67, 71, 4, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_40 :
    lm1Hi13ab_evBoxOk 4 ⟨71, 75, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_41 :
    lm1Hi13ab_evBoxOk 4 ⟨75, 79, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_42 :
    lm1Hi13ab_evBoxOk 4 ⟨79, 87, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_43 :
    lm1Hi13ab_evBoxOk 4 ⟨87, 95, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_44 :
    lm1Hi13ab_evBoxOk 4 ⟨95, 103, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_45 :
    lm1Hi13ab_evBoxOk 4 ⟨103, 111, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_46 :
    lm1Hi13ab_evBoxOk 4 ⟨111, 119, 4, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_47 :
    lm1Hi13ab_evBoxOk 4 ⟨119, 127, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_48 :
    lm1Hi13ab_evBoxOk 4 ⟨127, 135, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev4_49 :
    lm1Hi13ab_evBoxOk 4 ⟨135, 144, 4, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm1Hi13ab_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_m11 lm1Hi13ab_m12 lm1Hi13ab_m22
      lm1Hi13ab_m11Col lm1Hi13ab_m12Col lm1Hi13ab_m22Col
      lm1Hi13ab_hsI lm1Hi13ab_hσI lm1Hi13ab_heI
      4 36 1 5 1 lm1Hi13ab_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev4_49 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1Hi13ab_ev6_0 :
    lm1Hi13ab_evBoxOk 6 ⟨56, 57, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev6_1 :
    lm1Hi13ab_evBoxOk 6 ⟨57, 59, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev6_2 :
    lm1Hi13ab_evBoxOk 6 ⟨59, 61, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev6_3 :
    lm1Hi13ab_evBoxOk 6 ⟨61, 63, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev6_4 :
    lm1Hi13ab_evBoxOk 6 ⟨63, 65, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev6_5 :
    lm1Hi13ab_evBoxOk 6 ⟨65, 69, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev6_6 :
    lm1Hi13ab_evBoxOk 6 ⟨69, 73, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev6_7 :
    lm1Hi13ab_evBoxOk 6 ⟨73, 77, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev6_8 :
    lm1Hi13ab_evBoxOk 6 ⟨77, 81, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev6_9 :
    lm1Hi13ab_evBoxOk 6 ⟨81, 85, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev6_10 :
    lm1Hi13ab_evBoxOk 6 ⟨85, 89, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev6_11 :
    lm1Hi13ab_evBoxOk 6 ⟨89, 93, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev6_12 :
    lm1Hi13ab_evBoxOk 6 ⟨93, 97, 8, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev6_13 :
    lm1Hi13ab_evBoxOk 6 ⟨97, 101, 8, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev6_14 :
    lm1Hi13ab_evBoxOk 6 ⟨101, 105, 8, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev6_15 :
    lm1Hi13ab_evBoxOk 6 ⟨105, 113, 8, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev6_16 :
    lm1Hi13ab_evBoxOk 6 ⟨113, 121, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev6_17 :
    lm1Hi13ab_evBoxOk 6 ⟨121, 129, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev6_18 :
    lm1Hi13ab_evBoxOk 6 ⟨129, 137, 8, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev6_19 :
    lm1Hi13ab_evBoxOk 6 ⟨137, 145, 8, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev6_20 :
    lm1Hi13ab_evBoxOk 6 ⟨145, 153, 8, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev6_21 :
    lm1Hi13ab_evBoxOk 6 ⟨153, 161, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev6_22 :
    lm1Hi13ab_evBoxOk 6 ⟨161, 177, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev6_23 :
    lm1Hi13ab_evBoxOk 6 ⟨177, 193, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev6_24 :
    lm1Hi13ab_evBoxOk 6 ⟨193, 209, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev6_25 :
    lm1Hi13ab_evBoxOk 6 ⟨209, 225, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev6_26 :
    lm1Hi13ab_evBoxOk 6 ⟨225, 241, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev6_27 :
    lm1Hi13ab_evBoxOk 6 ⟨241, 257, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev6_28 :
    lm1Hi13ab_evBoxOk 6 ⟨514, 545, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_ev6_29 :
    lm1Hi13ab_evBoxOk 6 ⟨545, 576, 16, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1Hi13ab_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_m11 lm1Hi13ab_m12 lm1Hi13ab_m22
      lm1Hi13ab_m11Col lm1Hi13ab_m12Col lm1Hi13ab_m22Col
      lm1Hi13ab_hsI lm1Hi13ab_hσI lm1Hi13ab_heI
      6 36 1 7 1 lm1Hi13ab_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_ev6_29 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
