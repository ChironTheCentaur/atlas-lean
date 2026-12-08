/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM207baCore

/-!
# Mixed Even Continuum Chunk 5 for `[0.5030, 0.5045] x [1.18375, 1.186875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `lm207ba` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm207ba_ev10_0 :
    lm207ba_evBoxOk 10 ⟨44, 45, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_1 :
    lm207ba_evBoxOk 10 ⟨45, 46, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_2 :
    lm207ba_evBoxOk 10 ⟨46, 47, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_3 :
    lm207ba_evBoxOk 10 ⟨47, 48, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_4 :
    lm207ba_evBoxOk 10 ⟨48, 49, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_5 :
    lm207ba_evBoxOk 10 ⟨49, 50, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_6 :
    lm207ba_evBoxOk 10 ⟨100, 101, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_7 :
    lm207ba_evBoxOk 10 ⟨101, 102, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_8 :
    lm207ba_evBoxOk 10 ⟨102, 103, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_9 :
    lm207ba_evBoxOk 10 ⟨103, 104, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_10 :
    lm207ba_evBoxOk 10 ⟨104, 105, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_11 :
    lm207ba_evBoxOk 10 ⟨105, 106, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_12 :
    lm207ba_evBoxOk 10 ⟨106, 107, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_13 :
    lm207ba_evBoxOk 10 ⟨107, 108, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_14 :
    lm207ba_evBoxOk 10 ⟨108, 109, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_15 :
    lm207ba_evBoxOk 10 ⟨109, 110, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_16 :
    lm207ba_evBoxOk 10 ⟨110, 111, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_17 :
    lm207ba_evBoxOk 10 ⟨111, 112, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_18 :
    lm207ba_evBoxOk 10 ⟨56, 57, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_19 :
    lm207ba_evBoxOk 10 ⟨57, 58, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_20 :
    lm207ba_evBoxOk 10 ⟨58, 59, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_21 :
    lm207ba_evBoxOk 10 ⟨59, 60, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_22 :
    lm207ba_evBoxOk 10 ⟨60, 61, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_23 :
    lm207ba_evBoxOk 10 ⟨61, 62, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_24 :
    lm207ba_evBoxOk 10 ⟨62, 63, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_25 :
    lm207ba_evBoxOk 10 ⟨63, 64, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_26 :
    lm207ba_evBoxOk 10 ⟨64, 65, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_27 :
    lm207ba_evBoxOk 10 ⟨65, 67, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_28 :
    lm207ba_evBoxOk 10 ⟨67, 69, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_29 :
    lm207ba_evBoxOk 10 ⟨69, 71, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_30 :
    lm207ba_evBoxOk 10 ⟨71, 73, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_31 :
    lm207ba_evBoxOk 10 ⟨73, 75, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_32 :
    lm207ba_evBoxOk 10 ⟨75, 77, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_33 :
    lm207ba_evBoxOk 10 ⟨77, 79, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_34 :
    lm207ba_evBoxOk 10 ⟨79, 81, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_35 :
    lm207ba_evBoxOk 10 ⟨81, 83, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_36 :
    lm207ba_evBoxOk 10 ⟨83, 85, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_37 :
    lm207ba_evBoxOk 10 ⟨85, 87, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_38 :
    lm207ba_evBoxOk 10 ⟨87, 89, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_39 :
    lm207ba_evBoxOk 10 ⟨89, 91, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_40 :
    lm207ba_evBoxOk 10 ⟨91, 93, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_41 :
    lm207ba_evBoxOk 10 ⟨93, 97, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_42 :
    lm207ba_evBoxOk 10 ⟨97, 101, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_43 :
    lm207ba_evBoxOk 10 ⟨101, 105, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_44 :
    lm207ba_evBoxOk 10 ⟨105, 109, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_45 :
    lm207ba_evBoxOk 10 ⟨109, 113, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_46 :
    lm207ba_evBoxOk 10 ⟨113, 117, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_47 :
    lm207ba_evBoxOk 10 ⟨117, 121, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_48 :
    lm207ba_evBoxOk 10 ⟨121, 125, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_49 :
    lm207ba_evBoxOk 10 ⟨125, 129, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_50 :
    lm207ba_evBoxOk 10 ⟨129, 133, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_51 :
    lm207ba_evBoxOk 10 ⟨133, 137, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_52 :
    lm207ba_evBoxOk 10 ⟨137, 141, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_53 :
    lm207ba_evBoxOk 10 ⟨141, 145, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_54 :
    lm207ba_evBoxOk 10 ⟨145, 149, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_55 :
    lm207ba_evBoxOk 10 ⟨149, 153, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm207ba_ev10_56 :
    lm207ba_evBoxOk 10 ⟨153, 160, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm207ba_ev10_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207ba_m11 lm207ba_m12 lm207ba_m22
      lm207ba_m11Col lm207ba_m12Col lm207ba_m22Col
      lm207ba_hsI lm207ba_hσI lm207ba_heI
      10 40 1 11 1 lm207ba_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207ba_ev10_56 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
