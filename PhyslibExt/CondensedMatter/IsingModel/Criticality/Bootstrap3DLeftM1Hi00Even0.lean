/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi00Core

/-!
# Mixed Even Continuum Chunk 0 for `[0.5000, 0.5030] x [0.9000, 0.9500]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..0]` for `lm1Hi00` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi00_ev0_0 :
    lm1Hi00_evBoxOk 0 ⟨24, 25, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_1 :
    lm1Hi00_evBoxOk 0 ⟨25, 26, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_2 :
    lm1Hi00_evBoxOk 0 ⟨26, 27, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_3 :
    lm1Hi00_evBoxOk 0 ⟨27, 29, 8, 17, 5, 2⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_4 :
    lm1Hi00_evBoxOk 0 ⟨29, 31, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_5 :
    lm1Hi00_evBoxOk 0 ⟨31, 33, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_6 :
    lm1Hi00_evBoxOk 0 ⟨33, 35, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_7 :
    lm1Hi00_evBoxOk 0 ⟨35, 37, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_8 :
    lm1Hi00_evBoxOk 0 ⟨37, 39, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_9 :
    lm1Hi00_evBoxOk 0 ⟨39, 41, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_10 :
    lm1Hi00_evBoxOk 0 ⟨41, 43, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_11 :
    lm1Hi00_evBoxOk 0 ⟨43, 45, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_12 :
    lm1Hi00_evBoxOk 0 ⟨45, 47, 8, 16, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_13 :
    lm1Hi00_evBoxOk 0 ⟨47, 49, 8, 16, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_14 :
    lm1Hi00_evBoxOk 0 ⟨49, 51, 8, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_15 :
    lm1Hi00_evBoxOk 0 ⟨51, 53, 8, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_16 :
    lm1Hi00_evBoxOk 0 ⟨53, 57, 8, 15, 5, 2⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_17 :
    lm1Hi00_evBoxOk 0 ⟨57, 61, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_18 :
    lm1Hi00_evBoxOk 0 ⟨61, 65, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_19 :
    lm1Hi00_evBoxOk 0 ⟨65, 69, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_20 :
    lm1Hi00_evBoxOk 0 ⟨69, 73, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_21 :
    lm1Hi00_evBoxOk 0 ⟨73, 77, 8, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_22 :
    lm1Hi00_evBoxOk 0 ⟨77, 81, 8, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_23 :
    lm1Hi00_evBoxOk 0 ⟨81, 85, 8, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_24 :
    lm1Hi00_evBoxOk 0 ⟨85, 89, 8, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_25 :
    lm1Hi00_evBoxOk 0 ⟨89, 93, 8, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_26 :
    lm1Hi00_evBoxOk 0 ⟨93, 97, 8, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_27 :
    lm1Hi00_evBoxOk 0 ⟨97, 101, 8, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_28 :
    lm1Hi00_evBoxOk 0 ⟨101, 109, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_29 :
    lm1Hi00_evBoxOk 0 ⟨109, 117, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_30 :
    lm1Hi00_evBoxOk 0 ⟨117, 125, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_31 :
    lm1Hi00_evBoxOk 0 ⟨125, 133, 8, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_32 :
    lm1Hi00_evBoxOk 0 ⟨133, 141, 8, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_33 :
    lm1Hi00_evBoxOk 0 ⟨141, 149, 8, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_34 :
    lm1Hi00_evBoxOk 0 ⟨149, 157, 8, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_35 :
    lm1Hi00_evBoxOk 0 ⟨157, 165, 8, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_36 :
    lm1Hi00_evBoxOk 0 ⟨165, 173, 8, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_37 :
    lm1Hi00_evBoxOk 0 ⟨173, 181, 8, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_38 :
    lm1Hi00_evBoxOk 0 ⟨181, 197, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_39 :
    lm1Hi00_evBoxOk 0 ⟨197, 213, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_40 :
    lm1Hi00_evBoxOk 0 ⟨213, 229, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_41 :
    lm1Hi00_evBoxOk 0 ⟨229, 245, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_42 :
    lm1Hi00_evBoxOk 0 ⟨245, 261, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_43 :
    lm1Hi00_evBoxOk 0 ⟨522, 549, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi00_ev0_44 :
    lm1Hi00_evBoxOk 0 ⟨549, 576, 16, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1Hi00_ev0_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi00_m11 lm1Hi00_m12 lm1Hi00_m22
      lm1Hi00_m11Col lm1Hi00_m12Col lm1Hi00_m22Col
      lm1Hi00_hsI lm1Hi00_hσI lm1Hi00_heI
      0 36 1 3 1 lm1Hi00_ev0_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi00_ev0_44 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
