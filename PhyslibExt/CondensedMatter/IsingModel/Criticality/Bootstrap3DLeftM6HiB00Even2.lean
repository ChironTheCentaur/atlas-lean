/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB00Core

/-!
# Mixed Even Continuum Chunk 2 for `[0.5120, 0.5145] x [1.05000, 1.08750]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..6]` for `lm6HiB00` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiB00_ev4_0 :
    lm6HiB00_evBoxOk 4 ⟨80, 81, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_1 :
    lm6HiB00_evBoxOk 4 ⟨81, 82, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_2 :
    lm6HiB00_evBoxOk 4 ⟨41, 42, 8, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_3 :
    lm6HiB00_evBoxOk 4 ⟨42, 43, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_4 :
    lm6HiB00_evBoxOk 4 ⟨43, 44, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_5 :
    lm6HiB00_evBoxOk 4 ⟨44, 45, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_6 :
    lm6HiB00_evBoxOk 4 ⟨45, 46, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_7 :
    lm6HiB00_evBoxOk 4 ⟨46, 47, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_8 :
    lm6HiB00_evBoxOk 4 ⟨47, 48, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_9 :
    lm6HiB00_evBoxOk 4 ⟨48, 49, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_10 :
    lm6HiB00_evBoxOk 4 ⟨49, 50, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_11 :
    lm6HiB00_evBoxOk 4 ⟨50, 51, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_12 :
    lm6HiB00_evBoxOk 4 ⟨51, 53, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_13 :
    lm6HiB00_evBoxOk 4 ⟨53, 55, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_14 :
    lm6HiB00_evBoxOk 4 ⟨55, 57, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_15 :
    lm6HiB00_evBoxOk 4 ⟨57, 59, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_16 :
    lm6HiB00_evBoxOk 4 ⟨59, 61, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_17 :
    lm6HiB00_evBoxOk 4 ⟨61, 63, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_18 :
    lm6HiB00_evBoxOk 4 ⟨63, 65, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_19 :
    lm6HiB00_evBoxOk 4 ⟨65, 67, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_20 :
    lm6HiB00_evBoxOk 4 ⟨67, 69, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_21 :
    lm6HiB00_evBoxOk 4 ⟨69, 71, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_22 :
    lm6HiB00_evBoxOk 4 ⟨71, 73, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_23 :
    lm6HiB00_evBoxOk 4 ⟨73, 77, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_24 :
    lm6HiB00_evBoxOk 4 ⟨77, 81, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_25 :
    lm6HiB00_evBoxOk 4 ⟨81, 85, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_26 :
    lm6HiB00_evBoxOk 4 ⟨85, 89, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_27 :
    lm6HiB00_evBoxOk 4 ⟨89, 93, 8, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_28 :
    lm6HiB00_evBoxOk 4 ⟨93, 97, 8, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_29 :
    lm6HiB00_evBoxOk 4 ⟨97, 101, 8, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_30 :
    lm6HiB00_evBoxOk 4 ⟨101, 109, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_31 :
    lm6HiB00_evBoxOk 4 ⟨109, 117, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_32 :
    lm6HiB00_evBoxOk 4 ⟨117, 125, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_33 :
    lm6HiB00_evBoxOk 4 ⟨125, 133, 8, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_34 :
    lm6HiB00_evBoxOk 4 ⟨133, 141, 8, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_35 :
    lm6HiB00_evBoxOk 4 ⟨141, 149, 8, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_36 :
    lm6HiB00_evBoxOk 4 ⟨149, 157, 8, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_37 :
    lm6HiB00_evBoxOk 4 ⟨157, 165, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_38 :
    lm6HiB00_evBoxOk 4 ⟨165, 181, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_39 :
    lm6HiB00_evBoxOk 4 ⟨181, 197, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_40 :
    lm6HiB00_evBoxOk 4 ⟨197, 213, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_41 :
    lm6HiB00_evBoxOk 4 ⟨213, 229, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_42 :
    lm6HiB00_evBoxOk 4 ⟨229, 245, 8, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_43 :
    lm6HiB00_evBoxOk 4 ⟨245, 261, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_44 :
    lm6HiB00_evBoxOk 4 ⟨261, 277, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_45 :
    lm6HiB00_evBoxOk 4 ⟨277, 293, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev4_46 :
    lm6HiB00_evBoxOk 4 ⟨293, 320, 8, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm6HiB00_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB00_m11 lm6HiB00_m12 lm6HiB00_m22
      lm6HiB00_m11Col lm6HiB00_m12Col lm6HiB00_m22Col
      lm6HiB00_hsI lm6HiB00_hσI lm6HiB00_heI
      4 40 1 5 1 lm6HiB00_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev4_46 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6HiB00_ev6_0 :
    lm6HiB00_evBoxOk 6 ⟨56, 57, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev6_1 :
    lm6HiB00_evBoxOk 6 ⟨57, 59, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev6_2 :
    lm6HiB00_evBoxOk 6 ⟨59, 61, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev6_3 :
    lm6HiB00_evBoxOk 6 ⟨61, 63, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev6_4 :
    lm6HiB00_evBoxOk 6 ⟨63, 65, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev6_5 :
    lm6HiB00_evBoxOk 6 ⟨65, 69, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev6_6 :
    lm6HiB00_evBoxOk 6 ⟨69, 73, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev6_7 :
    lm6HiB00_evBoxOk 6 ⟨73, 77, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev6_8 :
    lm6HiB00_evBoxOk 6 ⟨77, 81, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev6_9 :
    lm6HiB00_evBoxOk 6 ⟨81, 85, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev6_10 :
    lm6HiB00_evBoxOk 6 ⟨85, 89, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev6_11 :
    lm6HiB00_evBoxOk 6 ⟨89, 93, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev6_12 :
    lm6HiB00_evBoxOk 6 ⟨93, 97, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev6_13 :
    lm6HiB00_evBoxOk 6 ⟨97, 101, 8, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev6_14 :
    lm6HiB00_evBoxOk 6 ⟨101, 105, 8, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev6_15 :
    lm6HiB00_evBoxOk 6 ⟨105, 109, 8, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev6_16 :
    lm6HiB00_evBoxOk 6 ⟨109, 117, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev6_17 :
    lm6HiB00_evBoxOk 6 ⟨117, 125, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev6_18 :
    lm6HiB00_evBoxOk 6 ⟨125, 133, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev6_19 :
    lm6HiB00_evBoxOk 6 ⟨133, 141, 8, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev6_20 :
    lm6HiB00_evBoxOk 6 ⟨141, 149, 8, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev6_21 :
    lm6HiB00_evBoxOk 6 ⟨149, 157, 8, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev6_22 :
    lm6HiB00_evBoxOk 6 ⟨157, 165, 8, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev6_23 :
    lm6HiB00_evBoxOk 6 ⟨165, 181, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev6_24 :
    lm6HiB00_evBoxOk 6 ⟨181, 197, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev6_25 :
    lm6HiB00_evBoxOk 6 ⟨197, 213, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev6_26 :
    lm6HiB00_evBoxOk 6 ⟨213, 229, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev6_27 :
    lm6HiB00_evBoxOk 6 ⟨229, 245, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev6_28 :
    lm6HiB00_evBoxOk 6 ⟨245, 261, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev6_29 :
    lm6HiB00_evBoxOk 6 ⟨261, 277, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev6_30 :
    lm6HiB00_evBoxOk 6 ⟨277, 293, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev6_31 :
    lm6HiB00_evBoxOk 6 ⟨293, 320, 8, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm6HiB00_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB00_m11 lm6HiB00_m12 lm6HiB00_m22
      lm6HiB00_m11Col lm6HiB00_m12Col lm6HiB00_m22Col
      lm6HiB00_hsI lm6HiB00_hσI lm6HiB00_heI
      6 40 1 7 1 lm6HiB00_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev6_31 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
