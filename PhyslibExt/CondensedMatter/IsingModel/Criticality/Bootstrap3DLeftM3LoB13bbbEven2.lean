/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB13bbbCore

/-!
# Mixed Even Continuum Chunk 2 for `[0.5090, 0.5120] x [0.8938, 0.9000]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..12]` for `lm3LoB13bbb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3LoB13bbb_ev4_0 :
    lm3LoB13bbb_evBoxOk 4 ⟨20, 21, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev4_1 :
    lm3LoB13bbb_evBoxOk 4 ⟨21, 22, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev4_2 :
    lm3LoB13bbb_evBoxOk 4 ⟨44, 45, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev4_3 :
    lm3LoB13bbb_evBoxOk 4 ⟨45, 46, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev4_4 :
    lm3LoB13bbb_evBoxOk 4 ⟨46, 47, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev4_5 :
    lm3LoB13bbb_evBoxOk 4 ⟨47, 48, 8, 10, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev4_6 :
    lm3LoB13bbb_evBoxOk 4 ⟨96, 97, 16, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev4_7 :
    lm3LoB13bbb_evBoxOk 4 ⟨97, 98, 16, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev4_8 :
    lm3LoB13bbb_evBoxOk 4 ⟨196, 197, 32, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev4_9 :
    lm3LoB13bbb_evBoxOk 4 ⟨197, 198, 32, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev4_10 :
    lm3LoB13bbb_evBoxOk 4 ⟨99, 100, 16, 9, 6, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev4_11 :
    lm3LoB13bbb_evBoxOk 4 ⟨100, 101, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev4_12 :
    lm3LoB13bbb_evBoxOk 4 ⟨101, 102, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev4_13 :
    lm3LoB13bbb_evBoxOk 4 ⟨51, 52, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev4_14 :
    lm3LoB13bbb_evBoxOk 4 ⟨52, 53, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev4_15 :
    lm3LoB13bbb_evBoxOk 4 ⟨53, 54, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev4_16 :
    lm3LoB13bbb_evBoxOk 4 ⟨27, 28, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev4_17 :
    lm3LoB13bbb_evBoxOk 4 ⟨28, 29, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev4_18 :
    lm3LoB13bbb_evBoxOk 4 ⟨29, 30, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev4_19 :
    lm3LoB13bbb_evBoxOk 4 ⟨30, 31, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev4_20 :
    lm3LoB13bbb_evBoxOk 4 ⟨31, 32, 4, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev4_21 :
    lm3LoB13bbb_evBoxOk 4 ⟨16, 17, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev4_22 :
    lm3LoB13bbb_evBoxOk 4 ⟨17, 18, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev4_23 :
    lm3LoB13bbb_evBoxOk 4 ⟨18, 19, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev4_24 :
    lm3LoB13bbb_evBoxOk 4 ⟨19, 20, 2, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev4_25 :
    lm3LoB13bbb_evBoxOk 4 ⟨20, 21, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev4_26 :
    lm3LoB13bbb_evBoxOk 4 ⟨21, 22, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev4_27 :
    lm3LoB13bbb_evBoxOk 4 ⟨22, 23, 2, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev4_28 :
    lm3LoB13bbb_evBoxOk 4 ⟨23, 25, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev4_29 :
    lm3LoB13bbb_evBoxOk 4 ⟨25, 27, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev4_30 :
    lm3LoB13bbb_evBoxOk 4 ⟨27, 29, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev4_31 :
    lm3LoB13bbb_evBoxOk 4 ⟨29, 31, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev4_32 :
    lm3LoB13bbb_evBoxOk 4 ⟨31, 33, 2, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev4_33 :
    lm3LoB13bbb_evBoxOk 4 ⟨33, 35, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev4_34 :
    lm3LoB13bbb_evBoxOk 4 ⟨35, 37, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev4_35 :
    lm3LoB13bbb_evBoxOk 4 ⟨37, 39, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev4_36 :
    lm3LoB13bbb_evBoxOk 4 ⟨39, 41, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev4_37 :
    lm3LoB13bbb_evBoxOk 4 ⟨41, 43, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev4_38 :
    lm3LoB13bbb_evBoxOk 4 ⟨43, 47, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev4_39 :
    lm3LoB13bbb_evBoxOk 4 ⟨47, 48, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm3LoB13bbb_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB13bbb_m11 lm3LoB13bbb_m12 lm3LoB13bbb_m22
      lm3LoB13bbb_m11Col lm3LoB13bbb_m12Col lm3LoB13bbb_m22Col
      lm3LoB13bbb_hsI lm3LoB13bbb_hσI lm3LoB13bbb_heI
      4 24 1 5 1 lm3LoB13bbb_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev4_39 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoB13bbb_ev6_0 :
    lm3LoB13bbb_evBoxOk 6 ⟨56, 57, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev6_1 :
    lm3LoB13bbb_evBoxOk 6 ⟨57, 59, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev6_2 :
    lm3LoB13bbb_evBoxOk 6 ⟨59, 61, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev6_3 :
    lm3LoB13bbb_evBoxOk 6 ⟨61, 63, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev6_4 :
    lm3LoB13bbb_evBoxOk 6 ⟨63, 65, 8, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev6_5 :
    lm3LoB13bbb_evBoxOk 6 ⟨65, 69, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev6_6 :
    lm3LoB13bbb_evBoxOk 6 ⟨69, 73, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev6_7 :
    lm3LoB13bbb_evBoxOk 6 ⟨73, 77, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev6_8 :
    lm3LoB13bbb_evBoxOk 6 ⟨77, 81, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev6_9 :
    lm3LoB13bbb_evBoxOk 6 ⟨81, 85, 8, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev6_10 :
    lm3LoB13bbb_evBoxOk 6 ⟨85, 89, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev6_11 :
    lm3LoB13bbb_evBoxOk 6 ⟨89, 93, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev6_12 :
    lm3LoB13bbb_evBoxOk 6 ⟨93, 97, 8, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev6_13 :
    lm3LoB13bbb_evBoxOk 6 ⟨97, 105, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev6_14 :
    lm3LoB13bbb_evBoxOk 6 ⟨105, 113, 8, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev6_15 :
    lm3LoB13bbb_evBoxOk 6 ⟨113, 121, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev6_16 :
    lm3LoB13bbb_evBoxOk 6 ⟨121, 129, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev6_17 :
    lm3LoB13bbb_evBoxOk 6 ⟨129, 137, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev6_18 :
    lm3LoB13bbb_evBoxOk 6 ⟨137, 145, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev6_19 :
    lm3LoB13bbb_evBoxOk 6 ⟨145, 153, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev6_20 :
    lm3LoB13bbb_evBoxOk 6 ⟨153, 161, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev6_21 :
    lm3LoB13bbb_evBoxOk 6 ⟨161, 169, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev6_22 :
    lm3LoB13bbb_evBoxOk 6 ⟨169, 177, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev6_23 :
    lm3LoB13bbb_evBoxOk 6 ⟨177, 192, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm3LoB13bbb_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB13bbb_m11 lm3LoB13bbb_m12 lm3LoB13bbb_m22
      lm3LoB13bbb_m11Col lm3LoB13bbb_m12Col lm3LoB13bbb_m22Col
      lm3LoB13bbb_hsI lm3LoB13bbb_hσI lm3LoB13bbb_heI
      6 24 1 7 1 lm3LoB13bbb_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev6_23 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoB13bbb_ev8_0 :
    lm3LoB13bbb_evBoxOk 8 ⟨36, 37, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev8_1 :
    lm3LoB13bbb_evBoxOk 8 ⟨37, 39, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev8_2 :
    lm3LoB13bbb_evBoxOk 8 ⟨39, 41, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev8_3 :
    lm3LoB13bbb_evBoxOk 8 ⟨41, 43, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev8_4 :
    lm3LoB13bbb_evBoxOk 8 ⟨43, 45, 4, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev8_5 :
    lm3LoB13bbb_evBoxOk 8 ⟨45, 47, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev8_6 :
    lm3LoB13bbb_evBoxOk 8 ⟨47, 49, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev8_7 :
    lm3LoB13bbb_evBoxOk 8 ⟨49, 53, 4, 6, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev8_8 :
    lm3LoB13bbb_evBoxOk 8 ⟨53, 57, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev8_9 :
    lm3LoB13bbb_evBoxOk 8 ⟨57, 61, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev8_10 :
    lm3LoB13bbb_evBoxOk 8 ⟨61, 65, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev8_11 :
    lm3LoB13bbb_evBoxOk 8 ⟨65, 69, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev8_12 :
    lm3LoB13bbb_evBoxOk 8 ⟨69, 73, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev8_13 :
    lm3LoB13bbb_evBoxOk 8 ⟨73, 77, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev8_14 :
    lm3LoB13bbb_evBoxOk 8 ⟨77, 81, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev8_15 :
    lm3LoB13bbb_evBoxOk 8 ⟨81, 85, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev8_16 :
    lm3LoB13bbb_evBoxOk 8 ⟨85, 89, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev8_17 :
    lm3LoB13bbb_evBoxOk 8 ⟨89, 96, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm3LoB13bbb_ev8_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB13bbb_m11 lm3LoB13bbb_m12 lm3LoB13bbb_m22
      lm3LoB13bbb_m11Col lm3LoB13bbb_m12Col lm3LoB13bbb_m22Col
      lm3LoB13bbb_hsI lm3LoB13bbb_hσI lm3LoB13bbb_heI
      8 24 1 9 1 lm3LoB13bbb_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev8_17 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoB13bbb_ev10_0 :
    lm3LoB13bbb_evBoxOk 10 ⟨22, 23, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev10_1 :
    lm3LoB13bbb_evBoxOk 10 ⟨23, 24, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev10_2 :
    lm3LoB13bbb_evBoxOk 10 ⟨24, 25, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev10_3 :
    lm3LoB13bbb_evBoxOk 10 ⟨25, 27, 2, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev10_4 :
    lm3LoB13bbb_evBoxOk 10 ⟨27, 29, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev10_5 :
    lm3LoB13bbb_evBoxOk 10 ⟨29, 31, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev10_6 :
    lm3LoB13bbb_evBoxOk 10 ⟨31, 33, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev10_7 :
    lm3LoB13bbb_evBoxOk 10 ⟨33, 35, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev10_8 :
    lm3LoB13bbb_evBoxOk 10 ⟨35, 37, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev10_9 :
    lm3LoB13bbb_evBoxOk 10 ⟨37, 39, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev10_10 :
    lm3LoB13bbb_evBoxOk 10 ⟨39, 41, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev10_11 :
    lm3LoB13bbb_evBoxOk 10 ⟨41, 43, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev10_12 :
    lm3LoB13bbb_evBoxOk 10 ⟨43, 45, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev10_13 :
    lm3LoB13bbb_evBoxOk 10 ⟨45, 48, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm3LoB13bbb_ev10_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB13bbb_m11 lm3LoB13bbb_m12 lm3LoB13bbb_m22
      lm3LoB13bbb_m11Col lm3LoB13bbb_m12Col lm3LoB13bbb_m22Col
      lm3LoB13bbb_hsI lm3LoB13bbb_hσI lm3LoB13bbb_heI
      10 24 1 11 1 lm3LoB13bbb_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev10_13 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoB13bbb_ev12_0 :
    lm3LoB13bbb_evBoxOk 12 ⟨26, 27, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev12_1 :
    lm3LoB13bbb_evBoxOk 12 ⟨27, 28, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev12_2 :
    lm3LoB13bbb_evBoxOk 12 ⟨14, 15, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev12_3 :
    lm3LoB13bbb_evBoxOk 12 ⟨15, 16, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev12_4 :
    lm3LoB13bbb_evBoxOk 12 ⟨16, 17, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev12_5 :
    lm3LoB13bbb_evBoxOk 12 ⟨17, 18, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev12_6 :
    lm3LoB13bbb_evBoxOk 12 ⟨18, 19, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev12_7 :
    lm3LoB13bbb_evBoxOk 12 ⟨19, 20, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev12_8 :
    lm3LoB13bbb_evBoxOk 12 ⟨20, 21, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev12_9 :
    lm3LoB13bbb_evBoxOk 12 ⟨21, 22, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev12_10 :
    lm3LoB13bbb_evBoxOk 12 ⟨22, 23, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev12_11 :
    lm3LoB13bbb_evBoxOk 12 ⟨23, 24, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm3LoB13bbb_ev12_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB13bbb_m11 lm3LoB13bbb_m12 lm3LoB13bbb_m22
      lm3LoB13bbb_m11Col lm3LoB13bbb_m12Col lm3LoB13bbb_m22Col
      lm3LoB13bbb_hsI lm3LoB13bbb_hσI lm3LoB13bbb_heI
      12 24 1 13 1 lm3LoB13bbb_ev12_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev12_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev12_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev12_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev12_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev12_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev12_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev12_11 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
