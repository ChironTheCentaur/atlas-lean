/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB00bCore

/-!
# Mixed Even Continuum Chunk 2 for `[0.5060, 0.5090] x [1.0562, 1.0875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..6]` for `lm3HiB00b` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiB00b_ev4_0 :
    lm3HiB00b_evBoxOk 4 ⟨80, 81, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_1 :
    lm3HiB00b_evBoxOk 4 ⟨81, 82, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_2 :
    lm3HiB00b_evBoxOk 4 ⟨82, 83, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_3 :
    lm3HiB00b_evBoxOk 4 ⟨83, 84, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_4 :
    lm3HiB00b_evBoxOk 4 ⟨42, 43, 8, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_5 :
    lm3HiB00b_evBoxOk 4 ⟨43, 44, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_6 :
    lm3HiB00b_evBoxOk 4 ⟨44, 45, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_7 :
    lm3HiB00b_evBoxOk 4 ⟨45, 46, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_8 :
    lm3HiB00b_evBoxOk 4 ⟨46, 47, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_9 :
    lm3HiB00b_evBoxOk 4 ⟨47, 48, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_10 :
    lm3HiB00b_evBoxOk 4 ⟨48, 49, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_11 :
    lm3HiB00b_evBoxOk 4 ⟨49, 50, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_12 :
    lm3HiB00b_evBoxOk 4 ⟨50, 51, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_13 :
    lm3HiB00b_evBoxOk 4 ⟨51, 52, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_14 :
    lm3HiB00b_evBoxOk 4 ⟨52, 53, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_15 :
    lm3HiB00b_evBoxOk 4 ⟨53, 54, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_16 :
    lm3HiB00b_evBoxOk 4 ⟨54, 55, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_17 :
    lm3HiB00b_evBoxOk 4 ⟨55, 56, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_18 :
    lm3HiB00b_evBoxOk 4 ⟨56, 57, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_19 :
    lm3HiB00b_evBoxOk 4 ⟨57, 59, 8, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_20 :
    lm3HiB00b_evBoxOk 4 ⟨59, 61, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_21 :
    lm3HiB00b_evBoxOk 4 ⟨61, 63, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_22 :
    lm3HiB00b_evBoxOk 4 ⟨63, 65, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_23 :
    lm3HiB00b_evBoxOk 4 ⟨65, 67, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_24 :
    lm3HiB00b_evBoxOk 4 ⟨67, 69, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_25 :
    lm3HiB00b_evBoxOk 4 ⟨69, 71, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_26 :
    lm3HiB00b_evBoxOk 4 ⟨71, 73, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_27 :
    lm3HiB00b_evBoxOk 4 ⟨73, 77, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_28 :
    lm3HiB00b_evBoxOk 4 ⟨77, 81, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_29 :
    lm3HiB00b_evBoxOk 4 ⟨81, 85, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_30 :
    lm3HiB00b_evBoxOk 4 ⟨85, 89, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_31 :
    lm3HiB00b_evBoxOk 4 ⟨89, 93, 8, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_32 :
    lm3HiB00b_evBoxOk 4 ⟨93, 97, 8, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_33 :
    lm3HiB00b_evBoxOk 4 ⟨97, 101, 8, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_34 :
    lm3HiB00b_evBoxOk 4 ⟨101, 109, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_35 :
    lm3HiB00b_evBoxOk 4 ⟨109, 117, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_36 :
    lm3HiB00b_evBoxOk 4 ⟨117, 125, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_37 :
    lm3HiB00b_evBoxOk 4 ⟨125, 133, 8, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_38 :
    lm3HiB00b_evBoxOk 4 ⟨133, 141, 8, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_39 :
    lm3HiB00b_evBoxOk 4 ⟨141, 149, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_40 :
    lm3HiB00b_evBoxOk 4 ⟨149, 157, 8, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_41 :
    lm3HiB00b_evBoxOk 4 ⟨157, 173, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_42 :
    lm3HiB00b_evBoxOk 4 ⟨173, 189, 8, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_43 :
    lm3HiB00b_evBoxOk 4 ⟨189, 205, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_44 :
    lm3HiB00b_evBoxOk 4 ⟨205, 221, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_45 :
    lm3HiB00b_evBoxOk 4 ⟨221, 237, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev4_46 :
    lm3HiB00b_evBoxOk 4 ⟨237, 256, 8, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm3HiB00b_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB00b_m11 lm3HiB00b_m12 lm3HiB00b_m22
      lm3HiB00b_m11Col lm3HiB00b_m12Col lm3HiB00b_m22Col
      lm3HiB00b_hsI lm3HiB00b_hσI lm3HiB00b_heI
      4 32 1 5 1 lm3HiB00b_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev4_46 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiB00b_ev6_0 :
    lm3HiB00b_evBoxOk 6 ⟨56, 57, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev6_1 :
    lm3HiB00b_evBoxOk 6 ⟨57, 59, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev6_2 :
    lm3HiB00b_evBoxOk 6 ⟨59, 61, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev6_3 :
    lm3HiB00b_evBoxOk 6 ⟨61, 63, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev6_4 :
    lm3HiB00b_evBoxOk 6 ⟨63, 65, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev6_5 :
    lm3HiB00b_evBoxOk 6 ⟨65, 69, 8, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev6_6 :
    lm3HiB00b_evBoxOk 6 ⟨69, 73, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev6_7 :
    lm3HiB00b_evBoxOk 6 ⟨73, 77, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev6_8 :
    lm3HiB00b_evBoxOk 6 ⟨77, 81, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev6_9 :
    lm3HiB00b_evBoxOk 6 ⟨81, 85, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev6_10 :
    lm3HiB00b_evBoxOk 6 ⟨85, 89, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev6_11 :
    lm3HiB00b_evBoxOk 6 ⟨89, 93, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev6_12 :
    lm3HiB00b_evBoxOk 6 ⟨93, 97, 8, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev6_13 :
    lm3HiB00b_evBoxOk 6 ⟨97, 101, 8, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev6_14 :
    lm3HiB00b_evBoxOk 6 ⟨101, 105, 8, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev6_15 :
    lm3HiB00b_evBoxOk 6 ⟨105, 113, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev6_16 :
    lm3HiB00b_evBoxOk 6 ⟨113, 121, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev6_17 :
    lm3HiB00b_evBoxOk 6 ⟨121, 129, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev6_18 :
    lm3HiB00b_evBoxOk 6 ⟨129, 137, 8, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev6_19 :
    lm3HiB00b_evBoxOk 6 ⟨137, 145, 8, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev6_20 :
    lm3HiB00b_evBoxOk 6 ⟨145, 153, 8, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev6_21 :
    lm3HiB00b_evBoxOk 6 ⟨153, 161, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev6_22 :
    lm3HiB00b_evBoxOk 6 ⟨161, 177, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev6_23 :
    lm3HiB00b_evBoxOk 6 ⟨177, 193, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev6_24 :
    lm3HiB00b_evBoxOk 6 ⟨193, 209, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev6_25 :
    lm3HiB00b_evBoxOk 6 ⟨209, 225, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev6_26 :
    lm3HiB00b_evBoxOk 6 ⟨450, 481, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB00b_ev6_27 :
    lm3HiB00b_evBoxOk 6 ⟨481, 512, 16, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm3HiB00b_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB00b_m11 lm3HiB00b_m12 lm3HiB00b_m22
      lm3HiB00b_m11Col lm3HiB00b_m12Col lm3HiB00b_m22Col
      lm3HiB00b_hsI lm3HiB00b_hσI lm3HiB00b_heI
      6 32 1 7 1 lm3HiB00b_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00b_ev6_27 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
