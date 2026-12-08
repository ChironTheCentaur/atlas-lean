/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM213Core

/-!
# Mixed Even Continuum Chunk 11 for `[0.5045, 0.5060] x [1.1275, 1.1400]` (`P46-C2b-7`)

Even spins `ℓ ∈ [24..26]` for `lm213` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm213_ev24_0 :
    lm213_evBoxOk 24 ⟨25, 26, 1, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev24_1 :
    lm213_evBoxOk 24 ⟨26, 27, 1, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev24_2 :
    lm213_evBoxOk 24 ⟨54, 55, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev24_3 :
    lm213_evBoxOk 24 ⟨55, 56, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev24_4 :
    lm213_evBoxOk 24 ⟨56, 57, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev24_5 :
    lm213_evBoxOk 24 ⟨57, 58, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev24_6 :
    lm213_evBoxOk 24 ⟨58, 59, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev24_7 :
    lm213_evBoxOk 24 ⟨59, 60, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev24_8 :
    lm213_evBoxOk 24 ⟨60, 61, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev24_9 :
    lm213_evBoxOk 24 ⟨61, 62, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev24_10 :
    lm213_evBoxOk 24 ⟨62, 63, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev24_11 :
    lm213_evBoxOk 24 ⟨63, 64, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev24_12 :
    lm213_evBoxOk 24 ⟨64, 65, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev24_13 :
    lm213_evBoxOk 24 ⟨65, 66, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev24_14 :
    lm213_evBoxOk 24 ⟨33, 34, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev24_15 :
    lm213_evBoxOk 24 ⟨34, 35, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev24_16 :
    lm213_evBoxOk 24 ⟨35, 36, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev24_17 :
    lm213_evBoxOk 24 ⟨36, 37, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev24_18 :
    lm213_evBoxOk 24 ⟨37, 38, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev24_19 :
    lm213_evBoxOk 24 ⟨38, 39, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev24_20 :
    lm213_evBoxOk 24 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm213_ev24_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm213_m11 lm213_m12 lm213_m22
      lm213_m11Col lm213_m12Col lm213_m22Col
      lm213_hsI lm213_hσI lm213_heI
      24 40 1 25 1 lm213_ev24_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev24_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev24_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev24_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev24_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev24_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev24_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev24_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev24_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev24_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev24_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev24_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev24_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev24_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev24_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev24_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev24_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev24_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev24_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev24_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev24_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev24_20 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm213_ev26_0 :
    lm213_evBoxOk 26 ⟨27, 28, 1, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev26_1 :
    lm213_evBoxOk 26 ⟨28, 29, 1, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev26_2 :
    lm213_evBoxOk 26 ⟨29, 30, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev26_3 :
    lm213_evBoxOk 26 ⟨60, 61, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev26_4 :
    lm213_evBoxOk 26 ⟨61, 62, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev26_5 :
    lm213_evBoxOk 26 ⟨62, 63, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev26_6 :
    lm213_evBoxOk 26 ⟨63, 64, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev26_7 :
    lm213_evBoxOk 26 ⟨64, 65, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev26_8 :
    lm213_evBoxOk 26 ⟨65, 66, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev26_9 :
    lm213_evBoxOk 26 ⟨66, 67, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev26_10 :
    lm213_evBoxOk 26 ⟨67, 68, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev26_11 :
    lm213_evBoxOk 26 ⟨68, 69, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev26_12 :
    lm213_evBoxOk 26 ⟨69, 71, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev26_13 :
    lm213_evBoxOk 26 ⟨71, 73, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev26_14 :
    lm213_evBoxOk 26 ⟨73, 75, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev26_15 :
    lm213_evBoxOk 26 ⟨75, 77, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev26_16 :
    lm213_evBoxOk 26 ⟨154, 157, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm213_ev26_17 :
    lm213_evBoxOk 26 ⟨157, 160, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem lm213_ev26_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm213_m11 lm213_m12 lm213_m22
      lm213_m11Col lm213_m12Col lm213_m22Col
      lm213_hsI lm213_hσI lm213_heI
      26 40 1 27 1 lm213_ev26_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev26_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev26_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev26_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev26_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev26_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev26_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev26_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev26_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev26_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev26_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev26_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev26_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev26_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev26_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev26_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev26_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev26_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm213_ev26_17 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
