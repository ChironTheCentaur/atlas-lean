/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM213Core

/-!
# Mixed Even Continuum Chunk 9 for `[0.5045, 0.5060] x [1.1275, 1.1400]` (`P46-C2b-7`)

Even spins `ℓ ∈ [18..18]` for `lm213` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm213_ev18_0 :
    lm213_evBoxOk 18 ⟨38, 39, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev18_1 :
    lm213_evBoxOk 18 ⟨39, 40, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev18_2 :
    lm213_evBoxOk 18 ⟨40, 41, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev18_3 :
    lm213_evBoxOk 18 ⟨41, 42, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev18_4 :
    lm213_evBoxOk 18 ⟨42, 43, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev18_5 :
    lm213_evBoxOk 18 ⟨43, 44, 2, 10, 5, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev18_6 :
    lm213_evBoxOk 18 ⟨88, 89, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev18_7 :
    lm213_evBoxOk 18 ⟨89, 90, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev18_8 :
    lm213_evBoxOk 18 ⟨90, 91, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev18_9 :
    lm213_evBoxOk 18 ⟨91, 92, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev18_10 :
    lm213_evBoxOk 18 ⟨92, 93, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev18_11 :
    lm213_evBoxOk 18 ⟨93, 94, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev18_12 :
    lm213_evBoxOk 18 ⟨47, 48, 2, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev18_13 :
    lm213_evBoxOk 18 ⟨48, 49, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev18_14 :
    lm213_evBoxOk 18 ⟨49, 50, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev18_15 :
    lm213_evBoxOk 18 ⟨50, 51, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev18_16 :
    lm213_evBoxOk 18 ⟨51, 52, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev18_17 :
    lm213_evBoxOk 18 ⟨52, 53, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev18_18 :
    lm213_evBoxOk 18 ⟨53, 54, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev18_19 :
    lm213_evBoxOk 18 ⟨54, 55, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev18_20 :
    lm213_evBoxOk 18 ⟨55, 57, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev18_21 :
    lm213_evBoxOk 18 ⟨57, 59, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev18_22 :
    lm213_evBoxOk 18 ⟨59, 61, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev18_23 :
    lm213_evBoxOk 18 ⟨61, 63, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev18_24 :
    lm213_evBoxOk 18 ⟨63, 65, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev18_25 :
    lm213_evBoxOk 18 ⟨65, 67, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem lm213_ev18_26 :
    lm213_evBoxOk 18 ⟨67, 69, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm213_ev18_27 :
    lm213_evBoxOk 18 ⟨69, 71, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm213_ev18_28 :
    lm213_evBoxOk 18 ⟨71, 73, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm213_ev18_29 :
    lm213_evBoxOk 18 ⟨73, 75, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm213_ev18_30 :
    lm213_evBoxOk 18 ⟨75, 77, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm213_ev18_31 :
    lm213_evBoxOk 18 ⟨77, 80, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm213_ev18_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm213_m11 lm213_m12 lm213_m22
      lm213_m11Col lm213_m12Col lm213_m22Col
      lm213_hsI lm213_hσI lm213_heI
      18 40 1 19 1 lm213_ev18_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev18_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev18_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev18_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev18_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev18_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev18_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev18_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev18_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev18_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev18_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev18_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev18_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev18_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev18_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev18_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev18_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev18_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev18_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev18_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev18_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev18_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev18_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev18_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev18_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev18_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev18_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev18_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev18_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev18_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev18_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev18_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev18_31 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
