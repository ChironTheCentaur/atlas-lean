/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM201Core

/-!
# Mixed Even Continuum Chunk 5 for `[0.5030, 0.5045] x [1.1025, 1.1150]` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `lm201` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm201_ev10_0 :
    lm201_evBoxOk 10 ⟨44, 45, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_1 :
    lm201_evBoxOk 10 ⟨45, 46, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_2 :
    lm201_evBoxOk 10 ⟨46, 47, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_3 :
    lm201_evBoxOk 10 ⟨47, 48, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_4 :
    lm201_evBoxOk 10 ⟨48, 49, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_5 :
    lm201_evBoxOk 10 ⟨49, 50, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_6 :
    lm201_evBoxOk 10 ⟨100, 101, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_7 :
    lm201_evBoxOk 10 ⟨101, 102, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_8 :
    lm201_evBoxOk 10 ⟨102, 103, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_9 :
    lm201_evBoxOk 10 ⟨103, 104, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_10 :
    lm201_evBoxOk 10 ⟨104, 105, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_11 :
    lm201_evBoxOk 10 ⟨105, 106, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_12 :
    lm201_evBoxOk 10 ⟨106, 107, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_13 :
    lm201_evBoxOk 10 ⟨107, 108, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_14 :
    lm201_evBoxOk 10 ⟨108, 109, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_15 :
    lm201_evBoxOk 10 ⟨109, 111, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_16 :
    lm201_evBoxOk 10 ⟨111, 113, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_17 :
    lm201_evBoxOk 10 ⟨113, 115, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_18 :
    lm201_evBoxOk 10 ⟨115, 117, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_19 :
    lm201_evBoxOk 10 ⟨117, 119, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_20 :
    lm201_evBoxOk 10 ⟨119, 121, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_21 :
    lm201_evBoxOk 10 ⟨121, 123, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_22 :
    lm201_evBoxOk 10 ⟨123, 125, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_23 :
    lm201_evBoxOk 10 ⟨125, 127, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_24 :
    lm201_evBoxOk 10 ⟨127, 129, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_25 :
    lm201_evBoxOk 10 ⟨129, 133, 8, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_26 :
    lm201_evBoxOk 10 ⟨133, 137, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_27 :
    lm201_evBoxOk 10 ⟨137, 141, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_28 :
    lm201_evBoxOk 10 ⟨141, 145, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_29 :
    lm201_evBoxOk 10 ⟨145, 149, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_30 :
    lm201_evBoxOk 10 ⟨149, 153, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_31 :
    lm201_evBoxOk 10 ⟨153, 157, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_32 :
    lm201_evBoxOk 10 ⟨157, 161, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_33 :
    lm201_evBoxOk 10 ⟨161, 165, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_34 :
    lm201_evBoxOk 10 ⟨165, 169, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_35 :
    lm201_evBoxOk 10 ⟨169, 173, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_36 :
    lm201_evBoxOk 10 ⟨173, 177, 8, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_37 :
    lm201_evBoxOk 10 ⟨177, 181, 8, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_38 :
    lm201_evBoxOk 10 ⟨181, 185, 8, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_39 :
    lm201_evBoxOk 10 ⟨185, 193, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_40 :
    lm201_evBoxOk 10 ⟨193, 201, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_41 :
    lm201_evBoxOk 10 ⟨201, 209, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_42 :
    lm201_evBoxOk 10 ⟨209, 217, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_43 :
    lm201_evBoxOk 10 ⟨217, 225, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_44 :
    lm201_evBoxOk 10 ⟨225, 233, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev10_45 :
    lm201_evBoxOk 10 ⟨233, 241, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm201_ev10_46 :
    lm201_evBoxOk 10 ⟨241, 249, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm201_ev10_47 :
    lm201_evBoxOk 10 ⟨249, 257, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm201_ev10_48 :
    lm201_evBoxOk 10 ⟨257, 265, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm201_ev10_49 :
    lm201_evBoxOk 10 ⟨265, 273, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm201_ev10_50 :
    lm201_evBoxOk 10 ⟨273, 281, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm201_ev10_51 :
    lm201_evBoxOk 10 ⟨281, 289, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm201_ev10_52 :
    lm201_evBoxOk 10 ⟨289, 297, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm201_ev10_53 :
    lm201_evBoxOk 10 ⟨297, 305, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm201_ev10_54 :
    lm201_evBoxOk 10 ⟨305, 320, 8, 1, 1, 1⟩ = true := by
  decide +kernel
theorem lm201_ev10_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm201_m11 lm201_m12 lm201_m22
      lm201_m11Col lm201_m12Col lm201_m22Col
      lm201_hsI lm201_hσI lm201_heI
      10 40 1 11 1 lm201_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev10_54 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
