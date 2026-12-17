/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB10aCore

/-!
# Mixed Even Continuum Chunk 2 for `[0.5090, 0.5120] x [1.0250, 1.0562]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..6]` for `lm3HiB10a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiB10a_ev4_0 :
    lm3HiB10a_evBoxOk 4 ⟨160, 161, 32, 14, 5, 2⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_1 :
    lm3HiB10a_evBoxOk 4 ⟨161, 163, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_2 :
    lm3HiB10a_evBoxOk 4 ⟨163, 165, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_3 :
    lm3HiB10a_evBoxOk 4 ⟨165, 169, 32, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_4 :
    lm3HiB10a_evBoxOk 4 ⟨169, 173, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_5 :
    lm3HiB10a_evBoxOk 4 ⟨173, 177, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_6 :
    lm3HiB10a_evBoxOk 4 ⟨177, 181, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_7 :
    lm3HiB10a_evBoxOk 4 ⟨181, 185, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_8 :
    lm3HiB10a_evBoxOk 4 ⟨185, 189, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_9 :
    lm3HiB10a_evBoxOk 4 ⟨189, 193, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_10 :
    lm3HiB10a_evBoxOk 4 ⟨193, 197, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_11 :
    lm3HiB10a_evBoxOk 4 ⟨197, 201, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_12 :
    lm3HiB10a_evBoxOk 4 ⟨201, 205, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_13 :
    lm3HiB10a_evBoxOk 4 ⟨205, 213, 32, 13, 5, 2⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_14 :
    lm3HiB10a_evBoxOk 4 ⟨213, 221, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_15 :
    lm3HiB10a_evBoxOk 4 ⟨221, 229, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_16 :
    lm3HiB10a_evBoxOk 4 ⟨229, 237, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_17 :
    lm3HiB10a_evBoxOk 4 ⟨237, 245, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_18 :
    lm3HiB10a_evBoxOk 4 ⟨245, 253, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_19 :
    lm3HiB10a_evBoxOk 4 ⟨253, 261, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_20 :
    lm3HiB10a_evBoxOk 4 ⟨261, 269, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_21 :
    lm3HiB10a_evBoxOk 4 ⟨269, 277, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_22 :
    lm3HiB10a_evBoxOk 4 ⟨277, 285, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_23 :
    lm3HiB10a_evBoxOk 4 ⟨285, 301, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_24 :
    lm3HiB10a_evBoxOk 4 ⟨301, 317, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_25 :
    lm3HiB10a_evBoxOk 4 ⟨317, 333, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_26 :
    lm3HiB10a_evBoxOk 4 ⟨333, 349, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_27 :
    lm3HiB10a_evBoxOk 4 ⟨349, 365, 32, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_28 :
    lm3HiB10a_evBoxOk 4 ⟨365, 381, 32, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_29 :
    lm3HiB10a_evBoxOk 4 ⟨381, 397, 32, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_30 :
    lm3HiB10a_evBoxOk 4 ⟨397, 429, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_31 :
    lm3HiB10a_evBoxOk 4 ⟨429, 461, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_32 :
    lm3HiB10a_evBoxOk 4 ⟨461, 493, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_33 :
    lm3HiB10a_evBoxOk 4 ⟨493, 525, 32, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_34 :
    lm3HiB10a_evBoxOk 4 ⟨525, 557, 32, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_35 :
    lm3HiB10a_evBoxOk 4 ⟨557, 589, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_36 :
    lm3HiB10a_evBoxOk 4 ⟨589, 621, 32, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_37 :
    lm3HiB10a_evBoxOk 4 ⟨621, 685, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_38 :
    lm3HiB10a_evBoxOk 4 ⟨685, 749, 32, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_39 :
    lm3HiB10a_evBoxOk 4 ⟨749, 813, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_40 :
    lm3HiB10a_evBoxOk 4 ⟨813, 877, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_41 :
    lm3HiB10a_evBoxOk 4 ⟨877, 941, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev4_42 :
    lm3HiB10a_evBoxOk 4 ⟨941, 1024, 32, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm3HiB10a_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB10a_m11 lm3HiB10a_m12 lm3HiB10a_m22
      lm3HiB10a_m11Col lm3HiB10a_m12Col lm3HiB10a_m22Col
      lm3HiB10a_hsI lm3HiB10a_hσI lm3HiB10a_heI
      4 32 1 5 1 lm3HiB10a_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev4_42 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3HiB10a_ev6_0 :
    lm3HiB10a_evBoxOk 6 ⟨56, 57, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev6_1 :
    lm3HiB10a_evBoxOk 6 ⟨57, 59, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev6_2 :
    lm3HiB10a_evBoxOk 6 ⟨59, 61, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev6_3 :
    lm3HiB10a_evBoxOk 6 ⟨61, 63, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev6_4 :
    lm3HiB10a_evBoxOk 6 ⟨63, 65, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev6_5 :
    lm3HiB10a_evBoxOk 6 ⟨65, 69, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev6_6 :
    lm3HiB10a_evBoxOk 6 ⟨69, 73, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev6_7 :
    lm3HiB10a_evBoxOk 6 ⟨73, 77, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev6_8 :
    lm3HiB10a_evBoxOk 6 ⟨77, 81, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev6_9 :
    lm3HiB10a_evBoxOk 6 ⟨81, 85, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev6_10 :
    lm3HiB10a_evBoxOk 6 ⟨85, 89, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev6_11 :
    lm3HiB10a_evBoxOk 6 ⟨89, 93, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev6_12 :
    lm3HiB10a_evBoxOk 6 ⟨93, 97, 8, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev6_13 :
    lm3HiB10a_evBoxOk 6 ⟨97, 101, 8, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev6_14 :
    lm3HiB10a_evBoxOk 6 ⟨101, 105, 8, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev6_15 :
    lm3HiB10a_evBoxOk 6 ⟨105, 113, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev6_16 :
    lm3HiB10a_evBoxOk 6 ⟨113, 121, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev6_17 :
    lm3HiB10a_evBoxOk 6 ⟨121, 129, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev6_18 :
    lm3HiB10a_evBoxOk 6 ⟨129, 137, 8, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev6_19 :
    lm3HiB10a_evBoxOk 6 ⟨137, 145, 8, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev6_20 :
    lm3HiB10a_evBoxOk 6 ⟨145, 153, 8, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev6_21 :
    lm3HiB10a_evBoxOk 6 ⟨153, 161, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev6_22 :
    lm3HiB10a_evBoxOk 6 ⟨161, 177, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev6_23 :
    lm3HiB10a_evBoxOk 6 ⟨177, 193, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev6_24 :
    lm3HiB10a_evBoxOk 6 ⟨193, 209, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev6_25 :
    lm3HiB10a_evBoxOk 6 ⟨209, 225, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev6_26 :
    lm3HiB10a_evBoxOk 6 ⟨450, 481, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_ev6_27 :
    lm3HiB10a_evBoxOk 6 ⟨481, 512, 16, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm3HiB10a_ev6_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB10a_m11 lm3HiB10a_m12 lm3HiB10a_m22
      lm3HiB10a_m11Col lm3HiB10a_m12Col lm3HiB10a_m22Col
      lm3HiB10a_hsI lm3HiB10a_hσI lm3HiB10a_heI
      6 32 1 7 1 lm3HiB10a_ev6_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_ev6_27 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
