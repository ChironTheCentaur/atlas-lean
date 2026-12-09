/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM201Core

/-!
# Mixed Even Continuum Chunk 7 for `[0.5030, 0.5045] x [1.1025, 1.1150]` (`P46-C2b-7`)

Even spins `ℓ ∈ [14..14]` for `lm201` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm201_ev14_0 :
    lm201_evBoxOk 14 ⟨30, 31, 2, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev14_1 :
    lm201_evBoxOk 14 ⟨31, 32, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev14_2 :
    lm201_evBoxOk 14 ⟨32, 33, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev14_3 :
    lm201_evBoxOk 14 ⟨66, 67, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev14_4 :
    lm201_evBoxOk 14 ⟨67, 68, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev14_5 :
    lm201_evBoxOk 14 ⟨68, 69, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev14_6 :
    lm201_evBoxOk 14 ⟨69, 70, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev14_7 :
    lm201_evBoxOk 14 ⟨70, 71, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev14_8 :
    lm201_evBoxOk 14 ⟨71, 72, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev14_9 :
    lm201_evBoxOk 14 ⟨72, 73, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev14_10 :
    lm201_evBoxOk 14 ⟨73, 74, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev14_11 :
    lm201_evBoxOk 14 ⟨74, 75, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev14_12 :
    lm201_evBoxOk 14 ⟨75, 76, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev14_13 :
    lm201_evBoxOk 14 ⟨76, 77, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev14_14 :
    lm201_evBoxOk 14 ⟨77, 78, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev14_15 :
    lm201_evBoxOk 14 ⟨39, 40, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev14_16 :
    lm201_evBoxOk 14 ⟨40, 41, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev14_17 :
    lm201_evBoxOk 14 ⟨41, 42, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev14_18 :
    lm201_evBoxOk 14 ⟨42, 43, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev14_19 :
    lm201_evBoxOk 14 ⟨43, 44, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev14_20 :
    lm201_evBoxOk 14 ⟨44, 45, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev14_21 :
    lm201_evBoxOk 14 ⟨45, 46, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev14_22 :
    lm201_evBoxOk 14 ⟨46, 47, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev14_23 :
    lm201_evBoxOk 14 ⟨47, 48, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev14_24 :
    lm201_evBoxOk 14 ⟨48, 49, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev14_25 :
    lm201_evBoxOk 14 ⟨49, 51, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev14_26 :
    lm201_evBoxOk 14 ⟨51, 53, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev14_27 :
    lm201_evBoxOk 14 ⟨53, 55, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev14_28 :
    lm201_evBoxOk 14 ⟨55, 57, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev14_29 :
    lm201_evBoxOk 14 ⟨57, 59, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev14_30 :
    lm201_evBoxOk 14 ⟨59, 61, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm201_ev14_31 :
    lm201_evBoxOk 14 ⟨61, 63, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm201_ev14_32 :
    lm201_evBoxOk 14 ⟨63, 65, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm201_ev14_33 :
    lm201_evBoxOk 14 ⟨65, 67, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm201_ev14_34 :
    lm201_evBoxOk 14 ⟨67, 69, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm201_ev14_35 :
    lm201_evBoxOk 14 ⟨69, 71, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm201_ev14_36 :
    lm201_evBoxOk 14 ⟨71, 73, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm201_ev14_37 :
    lm201_evBoxOk 14 ⟨73, 75, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm201_ev14_38 :
    lm201_evBoxOk 14 ⟨75, 77, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm201_ev14_39 :
    lm201_evBoxOk 14 ⟨77, 80, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm201_ev14_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm201_m11 lm201_m12 lm201_m22
      lm201_m11Col lm201_m12Col lm201_m22Col
      lm201_hsI lm201_hσI lm201_heI
      14 40 1 15 1 lm201_ev14_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev14_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev14_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev14_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev14_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev14_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev14_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev14_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev14_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev14_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev14_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev14_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev14_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev14_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev14_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev14_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev14_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev14_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev14_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev14_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev14_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev14_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev14_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev14_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev14_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev14_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev14_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev14_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev14_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev14_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev14_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev14_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev14_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev14_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev14_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev14_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev14_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev14_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev14_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev14_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm201_ev14_39 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
